"""
Comprehensive Exact LP Exploration of Intersecting (r=2) and No-3-Disjoint (r=3)
Set Families, plus Dual Witness Analysis.
"""

from __future__ import annotations
import math
from itertools import combinations, product
from typing import Dict, List, Sequence, FrozenSet, Tuple
import numpy as np

from spread_lp import (
    weighted_spread_lp,
    is_intersecting,
    has_r_disjoint,
    summarize_dual,
    normalize_family,
)


# ---------------------------------------------------------------------------
# Family Constructors
# ---------------------------------------------------------------------------

def complete_intersecting(w: int) -> List[FrozenSet[int]]:
    """K(2w-1, w): all w-subsets of [2w-1]. Intersecting."""
    return [frozenset(c) for c in combinations(range(2 * w - 1), w)]


def complete_no_r_disjoint(w: int, r: int) -> List[FrozenSet[int]]:
    """K(rw-1, w): all w-subsets of [rw-1]. No r pairwise disjoint sets."""
    return [frozenset(c) for c in combinations(range(r * w - 1), w)]


def projective_plane(q: int) -> List[FrozenSet[int]]:
    """
    Construct PG(2, q) for prime q (w = q+1, n = q^2+q+1, |F| = q^2+q+1).
    Points are 1D subspaces of F_q^3; lines are 2D subspaces (a*x + b*y + c*z = 0).
    """
    pts = []
    for x in range(q):
        for y in range(q):
            for z in range(q):
                if (x, y, z) == (0, 0, 0):
                    continue
                # normalize first nonzero coord to 1
                vec = (x, y, z)
                for v in vec:
                    if v != 0:
                        inv = pow(v, q - 2, q)
                        norm = tuple((c * inv) % q for c in vec)
                        if norm not in pts:
                            pts.append(norm)
                        break
    pt_idx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for a, b, c in pts:
        line = frozenset(
            pt_idx[p]
            for p in pts
            if (a * p[0] + b * p[1] + c * p[2]) % q == 0
        )
        lines.add(line)
    return sorted(lines, key=lambda s: sorted(s))


def pg2_4() -> List[FrozenSet[int]]:
    """Construct PG(2, 4) over GF(4) = F_2[t]/(t^2+t+1). w=5, n=21, |F|=21."""
    # Elements of GF(4): 0, 1, 2 (t), 3 (t+1)
    add = [[i ^ j for j in range(4)] for i in range(4)]
    mul = [
        [0, 0, 0, 0],
        [0, 1, 2, 3],
        [0, 2, 3, 1],
        [0, 3, 1, 2],
    ]
    inv = [0, 1, 3, 2]
    pts = []
    for x in range(4):
        for y in range(4):
            for z in range(4):
                if (x, y, z) == (0, 0, 0):
                    continue
                vec = (x, y, z)
                for v in vec:
                    if v != 0:
                        iv = inv[v]
                        norm = tuple(mul[c][iv] for c in vec)
                        if norm not in pts:
                            pts.append(norm)
                        break
    pt_idx = {p: i for i, p in enumerate(pts)}
    lines = set()
    for a, b, c in pts:
        line = frozenset(
            pt_idx[p]
            for p in pts
            if add[add[mul[a][p[0]]][mul[b][p[1]]]][mul[c][p[2]]] == 0
        )
        lines.add(line)
    return sorted(lines, key=lambda s: sorted(s))


def hilton_milner(n: int, w: int) -> List[FrozenSet[int]]:
    """
    Hilton-Milner family on [n]:
      F_0 = {1, 2, ..., w} (does not contain 0)
      plus all w-subsets containing 0 that intersect F_0.
    """
    F0 = frozenset(range(1, w + 1))
    fam = [F0]
    for c in combinations(range(1, n), w - 1):
        s = frozenset(c)
        if s & F0:
            fam.append(s | {0})
    return fam


def frankl_shifted(n: int, w: int, s_param: int) -> List[FrozenSet[int]]:
    """
    Frankl shift-closed intersecting family:
    All w-subsets of [n] containing at least s_param elements from {0, ..., 2*s_param - 2}.
    Wait: for s_param=1 this is a star; for s_param=2 it's sets with >=2 from {0,1,2};
    for s_param=3 it's >=3 from {0,1,2,3,4}. Always intersecting!
    """
    core = set(range(2 * s_param - 1))
    fam = []
    for c in combinations(range(n), w):
        sc = frozenset(c)
        if len(sc & core) >= s_param:
            fam.append(sc)
    return fam


def compose_families(F1: Sequence[FrozenSet[int]], F2: Sequence[FrozenSet[int]]) -> List[FrozenSet[int]]:
    """
    Tree composition F1 o F2:
    For each A in F1, replace each i in A by an independent copy of a set B_i in F2
    on disjoint ground sets.
    Preserves intersecting! Uniformity w(F1 o F2) = w(F1) * w(F2).
    """
    elems1 = sorted({x for s in F1 for x in s})
    idx1 = {x: i for i, x in enumerate(elems1)}
    elems2 = sorted({x for s in F2 for x in s})
    idx2 = {x: i for i, x in enumerate(elems2)}
    n2 = len(elems2)
    F2_norm = [frozenset(idx2[x] for x in B) for B in F2]

    out = []
    for A in F1:
        shifted_lists = [
            [frozenset(idx1[i] * n2 + x for x in B) for B in F2_norm]
            for i in sorted(A)
        ]
        for combo in product(*shifted_lists):
            u = frozenset().union(*combo)
            out.append(u)
    return out


def tribes_dual_intersection(M: int, s: int) -> List[FrozenSet[int]]:
    """
    Our G_{s, M} construction (f ^ f* for Tribes_{M, s}):
    M blocks B_0, ..., B_{M-1} of size s (n = M*s).
    Sets: B_i union {x_j : j != i, x_j in B_j}.
    Uniformity w = s + M - 1. Always intersecting!
    |F| = M * s^{M-1}.
    """
    blocks = [tuple(range(i * s, (i + 1) * s)) for i in range(M)]
    fam = []
    for i in range(M):
        full = frozenset(blocks[i])
        other_blocks = [blocks[j] for j in range(M) if j != i]
        for picks in product(*other_blocks):
            fam.append(full | frozenset(picks))
    return fam


def skewed_majority(n: int, weights: Sequence[int], threshold: int) -> List[FrozenSet[int]]:
    """
    Minimal subsets A of [n] with sum_{i in A} weights[i] >= threshold.
    If 2 * threshold > sum(weights), this family is intersecting (non-uniform in general).
    """
    # Generate all minimal subsets by simple recursion
    fam = []
    # For small n, iterate all subsets
    for mask in range(1, 1 << n):
        tot = sum(weights[i] for i in range(n) if (mask >> i) & 1)
        if tot >= threshold:
            # check minimality
            is_min = True
            for i in range(n):
                if ((mask >> i) & 1) and (tot - weights[i] >= threshold):
                    is_min = False
                    break
            if is_min:
                fam.append(frozenset(i for i in range(n) if (mask >> i) & 1))
    return fam


def fano_3uniform_variants() -> Dict[str, List[FrozenSet[int]]]:
    """
    Classic small 3-uniform intersecting families (n <= 7):
    - Fano plane PG(2,2) (7 sets)
    - K(5,3) (10 sets)
    - Hilton-Milner HM(n, 3)
    - Fano + extra? Wait: Fano is maximal intersecting on 7 vertices!
    - 3-uniform intersecting families on n=6, 7
    """
    fams = {}
    fams["PG(2,2) [Fano]"] = projective_plane(2)
    fams["K(5,3)"] = complete_intersecting(3)
    fams["HM(6,3)"] = hilton_milner(6, 3)
    fams["HM(7,3)"] = hilton_milner(7, 3)
    fams["HM(8,3)"] = hilton_milner(8, 3)
    fams["Frankl(6,3,s=2)"] = frankl_shifted(6, 3, 2)
    fams["Frankl(7,3,s=2)"] = frankl_shifted(7, 3, 2)
    # Also the 3-uniform intersecting family on 6 vertices with 10 sets (K(5,3) is 10 on 5)
    # Wait: what about 6 vertices with symmetric structure?
    # C_5 + apex, or octahedron-type: take 3 pairs (0,1),(2,3),(4,5) -> 2^3=8 sets? No, disjoint pairs!
    # Take a triangle + 3 pendants: Fano minus 1 vertex = 4 sets? No.
    return fams


def run_benchmark():
    print("=" * 105)
    print(f"{'Family':<30} {'r':>2} {'w':>5} {'n':>3} {'|F|':>5} {'k_unif':>9} {'kappa*':>9}  Dual support by |S| (cnt, sum_y, contrib)")
    print("=" * 105)

    cases: List[Tuple[str, int, List[FrozenSet[int]]]] = []

    # --- r = 2 (Intersecting) ---
    # w = 2
    cases.append(("K(3,2)", 2, complete_intersecting(2)))

    # w = 3
    for name, F in fano_3uniform_variants().items():
        cases.append((name, 2, F))

    # w = 4
    cases.append(("K(7,4)", 2, complete_intersecting(4)))
    cases.append(("PG(2,3) [w=4]", 2, projective_plane(3)))
    cases.append(("HM(8,4)", 2, hilton_milner(8, 4)))
    cases.append(("Frankl(7,4,s=2)", 2, frankl_shifted(7, 4, 2)))
    cases.append(("Frankl(8,4,s=3)", 2, frankl_shifted(8, 4, 3)))
    K32 = complete_intersecting(2)
    cases.append(("MAJ3^2 = K(3,2)oK(3,2)", 2, compose_families(K32, K32)))
    cases.append(("G_{s=2, M=3} [w=4]", 2, tribes_dual_intersection(3, 2)))

    # w = 5
    cases.append(("K(9,5)", 2, complete_intersecting(5)))
    cases.append(("PG(2,4) [w=5]", 2, pg2_4()))
    cases.append(("G_{s=2, M=4} [w=5]", 2, tribes_dual_intersection(4, 2)))
    cases.append(("G_{s=3, M=3} [w=5]", 2, tribes_dual_intersection(3, 3)))

    # w = 6
    cases.append(("PG(2,5) [w=6]", 2, projective_plane(5)))
    K53 = complete_intersecting(3)
    cases.append(("K(3,2) o K(5,3) [w=6]", 2, compose_families(K32, K53)))
    cases.append(("K(5,3) o K(3,2) [w=6]", 2, compose_families(K53, K32)))
    Fano = projective_plane(2)
    cases.append(("K(3,2) o Fano [w=6]", 2, compose_families(K32, Fano)))
    cases.append(("Fano o K(3,2) [w=6]", 2, compose_families(Fano, K32)))
    cases.append(("G_{s=2, M=5} [w=6]", 2, tribes_dual_intersection(5, 2)))
    cases.append(("G_{s=3, M=4} [w=6]", 2, tribes_dual_intersection(4, 3)))

    # w = 7, 8, 9
    cases.append(("G_{s=3, M=5} [w=7]", 2, tribes_dual_intersection(5, 3)))
    cases.append(("G_{s=4, M=4} [w=7]", 2, tribes_dual_intersection(4, 4)))
    cases.append(("PG(2,7) [w=8]", 2, projective_plane(7)))
    cases.append(("MAJ3^3 = K(3,2)^o3 [w=8]", 2, compose_families(compose_families(K32, K32), K32)))
    cases.append(("Fano o Fano [w=9]", 2, compose_families(Fano, Fano)))

    # Non-uniform (w-bounded) intersecting: skewed majority / self-dual
    # Weights (2,1,1,1,1), sum=6, thresh=4 (2*4 > 6 -> intersecting, w<=4)
    cases.append(("SkewMaj(2,1^4;4) [w<=4]", 2, skewed_majority(5, [2, 1, 1, 1, 1], 4)))
    # Weights (3,2,2,1,1,1,1), sum=11, thresh=6 (self-dual!)
    cases.append(("SkewMaj(3,2,2,1^4;6)", 2, skewed_majority(7, [3, 2, 2, 1, 1, 1, 1], 6)))

    # --- r = 3 (No 3 pairwise disjoint) ---
    cases.append(("K(5,2) [no-3-disj]", 3, complete_no_r_disjoint(2, 3)))
    cases.append(("K(8,3) [no-3-disj]", 3, complete_no_r_disjoint(3, 3)))
    # Composition of K(5,2) with K(5,2): wait, is K(5,2) o K(5,2) no-3-disjoint?!
    # Check: if A1, A2, A3 in K(5,2) o K(5,2) have outer sets B1, B2, B3 in K(5,2),
    # at least two of B1, B2, B3 intersect in some i. Inside block i, we only have 2 sets,
    # which CAN be disjoint in K(5,2)! So K(5,2) o K(5,2) HAS 3 disjoint sets!
    # What about K(5,2) o K(3,2)?!
    # Outer: K(5,2) (no 3 disjoint => among any 3 sets, some 2 share a block i).
    # Inner: K(3,2) (INTERSECTING => those 2 sets MUST intersect inside block i!).
    # So K(5,2) o K(3,2) has NO 3 pairwise disjoint sets!
    K52 = complete_no_r_disjoint(2, 3)
    cases.append(("K(5,2) o K(3,2) [r=3,w=4]", 3, compose_families(K52, K32)))
    cases.append(("K(8,3) o K(3,2) [r=3,w=6]", 3, compose_families(complete_no_r_disjoint(3, 3), K32)))
    # Disjoint union of 2 copies of MAJ3^2 (no 3 disjoint!)
    M32 = compose_families(K32, K32)
    M32_2copy = M32 + [frozenset(x + 9 for x in s) for s in M32]
    cases.append(("2 x MAJ3^2 [r=3,w=4]", 3, M32_2copy))
    # K(5,2) o MAJ3^2 [r=3, w=8] -> 10 * 27^2 = 7290 sets (too big for naive LP, skip or do smaller)

    for name, r_target, fam in cases:
        fam = normalize_family(fam)
        if r_target == 2:
            assert is_intersecting(fam), f"{name} is NOT intersecting!"
        else:
            assert not has_r_disjoint(fam, r_target), f"{name} HAS {r_target} disjoint sets!"
        n_verts = len({x for s in fam for x in s})
        ws = sorted({len(s) for s in fam})
        w_str = str(ws[0]) if len(ws) == 1 else f"{ws[0]}..{ws[-1]}"
        res = weighted_spread_lp(fam, tol=1e-9, verify=True)
        dsum = summarize_dual(res["dual"], res["kappa_star"])
        dstr = ", ".join(f"|S|={s}:({cnt}, y={tot:.3f}, c={con:.3f})" for s, (cnt, tot, con) in dsum.items())
        print(f"{name:<30} {r_target:>2} {w_str:>5} {n_verts:>3} {res['size_F']:>5} "
              f"{res['kappa_unif']:>9.5f} {res['kappa_star']:>9.5f}  {dstr}")


if __name__ == "__main__":
    run_benchmark()
