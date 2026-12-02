"""
Exact LP + Dual Spread Analyzer for Hypergraphs / Set Families.

Computes:
1. Unweighted (uniform) spread kappa_unif(F)
2. Exact maximum weighted spread kappa*(F) via bisection + HiGHS LP
   over closed subsets (exact reduction for kappa >= 1)
3. Exact optimal primal distribution mu* and dual certificate y* satisfying:
     sum_{empty != S <= A} y*_S >= 1   for all A in F
     sum_S y*_S (kappa*)^{-|S|} = 1
4. Verification of intersecting (r=2) and no-r-disjointness (r=3) properties.
"""

from __future__ import annotations
import math
from collections import defaultdict
from itertools import combinations
from typing import Dict, Iterable, List, Sequence, Set, Tuple, FrozenSet
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def popcount(x: int) -> int:
    return bin(x).count("1")


def normalize_family(sets: Iterable[Iterable[int]]) -> List[FrozenSet[int]]:
    """Deduplicate and convert sets to frozensets (sorted deterministically)."""
    unique = set(frozenset(s) for s in sets if len(s) > 0)
    return sorted(unique, key=lambda s: (len(s), sorted(s)))


def is_intersecting(family: Sequence[FrozenSet[int]]) -> bool:
    """Return True iff no two sets in family are disjoint."""
    # Use bitmasks for speed
    elems = sorted({x for s in family for x in s})
    idx = {x: i for i, x in enumerate(elems)}
    masks = []
    for s in family:
        m = 0
        for x in s:
            m |= 1 << idx[x]
        masks.append(m)
    n = len(masks)
    for i in range(n):
        mi = masks[i]
        for j in range(i + 1, n):
            if (mi & masks[j]) == 0:
                return False
    return True


def has_r_disjoint(family: Sequence[FrozenSet[int]], r: int) -> bool:
    """Return True iff family contains r pairwise disjoint sets."""
    if r <= 1:
        return len(family) >= r
    elems = sorted({x for s in family for x in s})
    idx = {x: i for i, x in enumerate(elems)}
    masks = []
    for s in family:
        m = 0
        for x in s:
            m |= 1 << idx[x]
        masks.append(m)
    # Remove supersets: if A <= B, keeping A only makes finding disjoint sets easier
    masks = sorted(set(masks), key=popcount)
    minimal = []
    for m in masks:
        if not any((prev & m) == prev for prev in minimal):
            minimal.append(m)
    masks = minimal
    n = len(masks)

    if r == 2:
        for i in range(n):
            mi = masks[i]
            for j in range(i + 1, n):
                if (mi & masks[j]) == 0:
                    return True
        return False

    # Backtracking with compatibility bitsets
    adj = [0] * n
    for i in range(n):
        mi = masks[i]
        bits = 0
        for j in range(i + 1, n):
            if (mi & masks[j]) == 0:
                bits |= 1 << j
        adj[i] = bits

    def dfs(candidates: int, needed: int) -> bool:
        if needed == 0:
            return True
        if popcount(candidates) < needed:
            return False
        c = candidates
        while c:
            lsb = c & -c
            v = lsb.bit_length() - 1
            c ^= lsb
            if needed == 1:
                return True
            if dfs(candidates & adj[v], needed - 1):
                return True
        return False

    all_bits = (1 << n) - 1
    return dfs(all_bits, r)


def compute_closed_subsets(family: Sequence[FrozenSet[int]]) -> Tuple[List[FrozenSet[int]], List[List[int]]]:
    """
    Compute all nonempty closed sets C = cl(S) = intersect{A in F : S <= A}
    for nonempty S contained in at least one A in F, together with the list
    of family indices containing each closed set.

    For kappa >= 1, the spread constraint for S is strictly implied by the
    constraint for cl(S), since cl(S) >= S and they appear in the exact same
    members of F.

    Algorithm: compute all nonempty intersections of sets in F via iterative
    closure (Wait: every closed set is an intersection of members of F;
    specifically, every set A in F is closed, and intersecting closed sets
    with members of F generates all closed sets).
    """
    elems = sorted({x for s in family for x in s})
    idx = {x: i for i, x in enumerate(elems)}
    masks = []
    for s in family:
        m = 0
        for x in s:
            m |= 1 << idx[x]
        masks.append(m)

    # Generate all nonempty intersections of sets in family via BFS/closure
    closed_masks: Set[int] = set(masks)
    frontier = list(closed_masks)
    while frontier:
        next_frontier = []
        for cm in frontier:
            for fm in masks:
                inter = cm & fm
                if inter and inter not in closed_masks:
                    closed_masks.add(inter)
                    next_frontier.append(inter)
        frontier = next_frontier

    # Map each closed mask to its frozenset and containing family indices
    closed_list = sorted(closed_masks, key=lambda m: (popcount(m), m))
    closed_sets: List[FrozenSet[int]] = []
    containing: List[List[int]] = []
    for cm in closed_list:
        fs = frozenset(elems[i] for i in range(len(elems)) if (cm >> i) & 1)
        closed_sets.append(fs)
        containing.append([j for j, fm in enumerate(masks) if (cm & fm) == cm])

    return closed_sets, containing


def unweighted_spread(family: Sequence[FrozenSet[int]]) -> Tuple[float, FrozenSet[int]]:
    """
    Exact maximum kappa for the uniform distribution on family.
    Returns (kappa_unif, tightest_closed_set).
    """
    m = len(family)
    if m == 0:
        return 0.0, frozenset()
    closed_sets, containing = compute_closed_subsets(family)
    best_kappa = float("inf")
    tight_S = frozenset()
    for C, idxs in zip(closed_sets, containing):
        prob = len(idxs) / m
        k_val = (1.0 / prob) ** (1.0 / len(C))
        if k_val < best_kappa:
            best_kappa = k_val
            tight_S = C
    return best_kappa, tight_S


def _solve_lp_at_kappa(
    m: int,
    A_ub: csc_matrix,
    sizes: np.ndarray,
    kappa: float,
) -> Tuple[float, np.ndarray, np.ndarray]:
    """
    Solve:
      max  sum_i mu_i
      s.t. A_ub @ mu <= kappa^{-sizes}
           mu >= 0
    Returns (V(kappa), mu, y_dual) where y_dual >= 0 solves the dual:
      min  sum_S y_S * kappa^{-|S|}
      s.t. A_ub^T @ y >= 1
           y >= 0
    """
    c = -np.ones(m, dtype=np.float64)
    b_ub = np.power(kappa, -sizes, dtype=np.float64)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
    if not res.success:
        raise RuntimeError(f"LP failed at kappa={kappa}: {res.message}")
    val = -float(res.fun)
    mu = np.maximum(res.x, 0.0)
    # SciPy HiGHS returns marginals for min c^T x s.t. A x <= b:
    # Dual of min (-1)^T mu s.t. A mu <= b, mu >= 0 is max b^T u s.t. A^T u <= -1, u <= 0.
    # Setting y = -u >= 0 gives min b^T y s.t. A^T y >= 1, y >= 0.
    y = np.maximum(-res.ineqlin.marginals, 0.0)
    return val, mu, y


def weighted_spread_lp(
    family: Sequence[FrozenSet[int]],
    tol: float = 1e-10,
    verify: bool = True,
) -> Dict:
    """
    Compute exact maximum weighted spread kappa*(F) via bisection + HiGHS LP.

    Returns dict with:
      - kappa_star: float
      - kappa_unif: float
      - tight_unif_S: frozenset
      - mu: np.ndarray (optimal probability distribution on family)
      - dual: List[Tuple[FrozenSet[int], float]] (nonzero dual weights y*_S)
      - closed_count: int
      - duality_gap: float
    """
    family = normalize_family(family)
    m = len(family)
    if m == 0:
        raise ValueError("Empty family")
    if m == 1:
        s0 = family[0]
        return {
            "kappa_star": 1.0,
            "kappa_unif": 1.0,
            "tight_unif_S": s0,
            "mu": np.array([1.0]),
            "dual": [(s0, 1.0)],
            "closed_count": 1,
            "duality_gap": 0.0,
        }

    closed_sets, containing = compute_closed_subsets(family)
    num_c = len(closed_sets)

    # Build sparse incidence matrix A_ub (num_c x m)
    rows = []
    cols = []
    for r_idx, idxs in enumerate(containing):
        rows.extend([r_idx] * len(idxs))
        cols.extend(idxs)
    data = np.ones(len(rows), dtype=np.float64)
    A_ub = csc_matrix((data, (rows, cols)), shape=(num_c, m))
    sizes = np.array([len(C) for C in closed_sets], dtype=np.float64)

    # Unweighted spread
    k_unif = float("inf")
    tight_unif = frozenset()
    for C, idxs in zip(closed_sets, containing):
        kv = (m / len(idxs)) ** (1.0 / len(C))
        if kv < k_unif:
            k_unif = kv
            tight_unif = C

    # Upper bound: kappa <= |F|^{1 / min|A|}? Careful for non-uniform:
    # sum mu_i = 1 and mu_i <= kappa^{-|A_i|} => 1 <= sum_i kappa^{-|A_i|},
    # so kappa <= m^{1 / min_size} is always valid (or even tighter: max_w).
    min_w = min(len(a) for a in family)
    max_w = max(len(a) for a in family)
    lo = max(1.0, k_unif)
    hi = max(lo * 1.1, m ** (1.0 / min_w) + 1.0)

    # Ensure V(hi) < 1
    while True:
        v_hi, _, _ = _solve_lp_at_kappa(m, A_ub, sizes, hi)
        if v_hi < 1.0:
            break
        hi *= 2.0

    # Bisection for V(kappa) == 1
    for _ in range(60):
        if hi - lo <= tol * max(1.0, lo):
            break
        mid = 0.5 * (lo + hi)
        v_mid, _, _ = _solve_lp_at_kappa(m, A_ub, sizes, mid)
        if v_mid >= 1.0:
            lo = mid
        else:
            hi = mid

    # Extract primal at lo (feasible: V(lo) >= 1) and dual at hi (strictly certifying < 1)
    v_lo, mu_lo, y_lo = _solve_lp_at_kappa(m, A_ub, sizes, lo)
    v_hi, _, y_hi = _solve_lp_at_kappa(m, A_ub, sizes, hi)
    mu_norm = mu_lo / mu_lo.sum()

    # Exact verification
    duality_gap = abs(v_lo - v_hi)
    if verify:
        # Check primal constraints at lo
        lhs = A_ub @ mu_norm
        rhs = np.power(lo, -sizes)
        max_primal_viol = float(np.max(lhs - rhs))
        if max_primal_viol > 1e-7:
            raise AssertionError(f"Primal violation {max_primal_viol}")
        # Check dual feasibility: A_ub^T @ y_hi >= 1
        dual_cov = A_ub.T @ y_hi
        min_cov = float(np.min(dual_cov))
        if min_cov < 1.0 - 1e-7:
            raise AssertionError(f"Dual cover violation {min_cov}")
        dual_obj = float(np.dot(y_hi, np.power(hi, -sizes)))
        if dual_obj >= 1.0 + 1e-7:
            raise AssertionError(f"Dual objective {dual_obj} not < 1 at hi={hi}")

    dual_support = [
        (closed_sets[i], float(y_hi[i]))
        for i in range(num_c)
        if y_hi[i] > 1e-9
    ]
    dual_support.sort(key=lambda pair: (len(pair[0]), -pair[1], sorted(pair[0])))

    return {
        "kappa_star": lo,
        "kappa_upper": hi,
        "kappa_unif": k_unif,
        "tight_unif_S": tight_unif,
        "mu": mu_norm,
        "dual": dual_support,
        "closed_count": num_c,
        "duality_gap": duality_gap,
        "size_F": m,
        "w_range": (min_w, max_w),
    }


def summarize_dual(dual: Sequence[Tuple[FrozenSet[int], float]], kappa: float) -> Dict[int, Tuple[int, float, float]]:
    """
    Group dual weights by |S|:
    returns { size_s: (count_in_support, sum_y_S, contribution_to_sum_y_kappa^{-s}) }.
    """
    by_size: Dict[int, List[float]] = defaultdict(list)
    for S, y in dual:
        by_size[len(S)].append(y)
    summary = {}
    for s in sorted(by_size):
        ys = by_size[s]
        tot = sum(ys)
        summary[s] = (len(ys), tot, tot * (kappa ** (-s)))
    return summary


if __name__ == "__main__":
    # Quick sanity tests
    # 1. Complete intersecting K(2w-1, w) for w=2,3,4
    for w in [2, 3, 4]:
        F = [frozenset(c) for c in combinations(range(2 * w - 1), w)]
        res = weighted_spread_lp(F)
        print(f"K({2*w-1},{w}): w={w}, |F|={res['size_F']}, "
              f"kappa_unif={res['kappa_unif']:.6f}, kappa*={res['kappa_star']:.6f}, "
              f"dual_by_size={summarize_dual(res['dual'], res['kappa_star'])}")

    # 2. Iterated MAJ_3: K(3,2) o K(3,2) (w=4, n=9, |F|=27)
    def compose(F1, F2):
        elems2 = sorted({x for s in F2 for x in s})
        m2 = len(elems2)
        out = []
        for A in F1:
            choices = [
                [frozenset(i * m2 + x for x in B) for B in F2]
                for i in sorted(A)
            ]
            # cartesian product
            prod = [frozenset()]
            for ch in choices:
                prod = [p | b for p in prod for b in ch]
            out.extend(prod)
        return out

    K32 = [frozenset(c) for c in combinations(range(3), 2)]
    M3_2 = compose(K32, K32)
    assert is_intersecting(M3_2)
    res = weighted_spread_lp(M3_2)
    print(f"MAJ3^2: w=4, |F|={res['size_F']}, "
          f"kappa_unif={res['kappa_unif']:.6f}, kappa*={res['kappa_star']:.6f}, "
          f"dual_by_size={summarize_dual(res['dual'], res['kappa_star'])}")
