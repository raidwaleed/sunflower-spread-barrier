"""
Extremal Search for Maximum Weighted Spread kappa*(F) of:
  1. Intersecting w-uniform families (r=2) for w = 3, 4, 5
  2. No-3-disjoint w-uniform families (r=3) for w = 2, 3, 4
  3. Structured families:
     - Iterated compositions of PG(2,q), K(2k-1,k), K(rk-1,k), G_{s,M}
     - Random maximal intersecting families (greedy + simulated annealing / hill climbing)
     - Cyclic / difference-set / Paley / Quadratic-residue intersecting families
     - Asymmetric / multi-layer block families
"""

from __future__ import annotations
import math
import random
from itertools import combinations, product
from typing import List, FrozenSet, Sequence, Tuple

from spread_lp import (
    weighted_spread_lp,
    unweighted_spread,
    is_intersecting,
    has_r_disjoint,
    summarize_dual,
    normalize_family,
)
from explore_families import (
    complete_intersecting,
    complete_no_r_disjoint,
    projective_plane,
    compose_families,
    tribes_dual_intersection,
)


def cyclic_family(n: int, base_sets: Sequence[Sequence[int]]) -> List[FrozenSet[int]]:
    """Generate all cyclic shifts mod n of given base sets."""
    fam = set()
    for base in base_sets:
        for shift in range(n):
            fam.add(frozenset((x + shift) % n for x in base))
    return sorted(fam, key=lambda s: sorted(s))


def check_cyclic_intersecting_3uniform():
    """
    Search ALL 1-orbit and 2-orbit cyclic 3-uniform intersecting families on n <= 15,
    plus random maximal intersecting 3-uniform families on n = 6..12!
    Question: Can ANY 3-uniform intersecting family beat Fano's 7^(1/3) = 1.91293 (or 2.0)?
    """
    print("\n=== SEARCH 1: 3-UNIFORM INTERSECTING FAMILIES (Can anything beat Fano 1.91293 or 2.0?) ===")
    best_k = 0.0
    best_desc = ""
    best_fam = None

    # 1. Single-orbit cyclic intersecting 3-uniform on n = 5..15
    for n in range(5, 16):
        # Fix 0 in base set: {0, a, b} with 0 < a < b < n
        valid_bases = []
        for a in range(1, n):
            for b in range(a + 1, n):
                fam = cyclic_family(n, [(0, a, b)])
                if is_intersecting(fam):
                    valid_bases.append((0, a, b))
                    res = weighted_spread_lp(fam, tol=1e-8)
                    if res["kappa_star"] > best_k:
                        best_k = res["kappa_star"]
                        best_desc = f"Cyclic1(n={n}, base={(0,a,b)}, |F|={len(fam)})"
                        best_fam = (fam, res)
        # Try 2-orbit unions of compatible valid_bases
        for i in range(len(valid_bases)):
            f1 = cyclic_family(n, [valid_bases[i]])
            for j in range(i + 1, len(valid_bases)):
                f2 = cyclic_family(n, [valid_bases[j]])
                fam = normalize_family(f1 + f2)
                if is_intersecting(fam):
                    res = weighted_spread_lp(fam, tol=1e-8)
                    if res["kappa_star"] > best_k:
                        best_k = res["kappa_star"]
                        best_desc = f"Cyclic2(n={n}, bases={valid_bases[i]}+{valid_bases[j]}, |F|={len(fam)})"
                        best_fam = (fam, res)

    print(f"  Best cyclic (1-2 orbits, n<=15): {best_desc} -> kappa* = {best_k:.6f}")

    # 2. Random maximal intersecting 3-uniform families on n = 6..10
    rng = random.Random(42)
    best_rand_k = 0.0
    best_rand_info = ""
    for n in [6, 7, 8, 9, 10]:
        all_3 = [frozenset(c) for c in combinations(range(n), 3)]
        all_masks = []
        for s in all_3:
            m = 0
            for x in s:
                m |= 1 << x
            all_masks.append(m)

        for trial in range(120 if n <= 8 else 40):
            # Greedy random maximal intersecting family (try to keep max degree low!)
            order = list(range(len(all_3)))
            rng.shuffle(order)
            chosen_idx = []
            chosen_masks = []
            deg = [0] * n
            # Bias toward low-degree triples on half of trials
            if trial % 2 == 0:
                # pure random maximal
                for idx in order:
                    m = all_masks[idx]
                    if all((m & cm) != 0 for cm in chosen_masks):
                        chosen_idx.append(idx)
                        chosen_masks.append(m)
            else:
                # greedy min-max-degree maximal intersecting
                rem = list(range(len(all_3)))
                rng.shuffle(rem)
                while rem:
                    # sample up to 60 candidates, pick one minimizing max degree
                    sample = rem[:60]
                    best_i = min(
                        sample,
                        key=lambda i: (max(deg[x] for x in all_3[i]), sum(deg[x] for x in all_3[i]))
                    )
                    m = all_masks[best_i]
                    chosen_idx.append(best_i)
                    chosen_masks.append(m)
                    for x in all_3[best_i]:
                        deg[x] += 1
                    rem = [i for i in rem if (all_masks[i] & m) != 0 and i != best_i]

            fam = [all_3[i] for i in chosen_idx]
            # Fast unweighted check first; only run LP if promising or every few trials
            ku, _ = unweighted_spread(fam)
            if ku > 1.5 or trial < 15:
                res = weighted_spread_lp(fam, tol=1e-7)
                if res["kappa_star"] > best_rand_k:
                    best_rand_k = res["kappa_star"]
                    dsum = summarize_dual(res["dual"], res["kappa_star"])
                    best_rand_info = f"RandMax(n={n}, |F|={len(fam)}, ku={ku:.5f}, k*={res['kappa_star']:.6f}, dual={dsum})"

    print(f"  Best random maximal (n=6..10): {best_rand_info}")


def check_4uniform_and_5uniform_intersecting():
    """
    Test cyclic / symmetric / random maximal 4-uniform and 5-uniform intersecting families,
    plus non-uniform compositions!
    """
    print("\n=== SEARCH 2: 4-UNIFORM & 5-UNIFORM INTERSECTING FAMILIES ===")
    # 1. Cyclic 4-uniform on n = 7..15 (single orbit)
    best4 = (0.0, "")
    for n in range(7, 16):
        for comb in combinations(range(1, n), 3):
            base = (0,) + comb
            fam = cyclic_family(n, [base])
            if is_intersecting(fam):
                res = weighted_spread_lp(fam, tol=1e-8)
                if res["kappa_star"] > best4[0]:
                    best4 = (res["kappa_star"], f"Cyclic1(w=4, n={n}, base={base}, |F|={len(fam)})")
    print(f"  Best single-orbit cyclic w=4 (n<=15): {best4[1]} -> kappa* = {best4[0]:.6f}")

    # 2. Check 4-uniform random maximal intersecting on n = 8, 9, 10 (with degree-balanced greedy)
    rng = random.Random(123)
    best4_rand = (0.0, "")
    for n in [8, 9, 10]:
        all_4 = [frozenset(c) for c in combinations(range(n), 4)]
        all_masks = [sum(1 << x for x in s) for s in all_4]
        for trial in range(40):
            rem = list(range(len(all_4)))
            rng.shuffle(rem)
            chosen_idx = []
            deg = [0] * n
            while rem:
                sample = rem[:80]
                best_i = min(
                    sample,
                    key=lambda i: (max(deg[x] for x in all_4[i]), sum(deg[x] for x in all_4[i]))
                )
                m = all_masks[best_i]
                chosen_idx.append(best_i)
                for x in all_4[best_i]:
                    deg[x] += 1
                rem = [i for i in rem if (all_masks[i] & m) != 0 and i != best_i]
            fam = [all_4[i] for i in chosen_idx]
            if len(fam) <= 120:
                res = weighted_spread_lp(fam, tol=1e-7)
                if res["kappa_star"] > best4_rand[0]:
                    dsum = summarize_dual(res["dual"], res["kappa_star"])
                    best4_rand = (res["kappa_star"], f"RandMax(w=4, n={n}, |F|={len(fam)}, k*={res['kappa_star']:.6f}, dual={dsum})")
    print(f"  Best random greedy w=4 (n=8..10): {best4_rand[1]}")

    # 3. Check 4-uniform compositions & non-uniform (w <= 5) families!
    # Wait: what about K(3,2) with ONE vertex replaced by K(3,2) and others by K(5,3)?
    # Even simpler: K(3,2) o_hetero (K(3,2), K(3,2), K(5,3)) -> sizes 4 or 5!
    # Check ALL symmetric/asymmetric 2-level compositions with w <= 6!
    K32 = complete_intersecting(2)
    K53 = complete_intersecting(3)
    Fano = projective_plane(2)
    # Build heterogeneous composition: outer K(3,2) on {0,1,2}; replace vertex 0,1 by F_a, vertex 2 by F_b
    def hetero_compose_K32(Fa, Fb, Fc):
        blocks = [Fa, Fb, Fc]
        ns = [len({x for s in F for x in s}) for F in blocks]
        offsets = [0, ns[0], ns[0] + ns[1]]
        shifted = [
            [frozenset(x + offsets[k] for x in s) for s in blocks[k]]
            for k in range(3)
        ]
        out = []
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            for A in shifted[i]:
                for B in shifted[j]:
                    out.append(A | B)
        return out

    for label, (Fa, Fb, Fc) in [
        ("K32(K32,K32,Fano) [w=4..5]", (K32, K32, Fano)),
        ("K32(K32,Fano,Fano) [w=5..6]", (K32, Fano, Fano)),
        ("K32(K32,K32,K53) [w=4..5]", (K32, K32, K53)),
        ("K32(K32,K53,K53) [w=5..6]", (K32, K53, K53)),
    ]:
        fam = hetero_compose_K32(Fa, Fb, Fc)
        assert is_intersecting(fam)
        res = weighted_spread_lp(fam, tol=1e-8)
        dsum = summarize_dual(res["dual"], res["kappa_star"])
        print(f"  {label:<30}: |F|={len(fam):>3}, ku={res['kappa_unif']:.5f}, k*={res['kappa_star']:.6f}, dual={dsum}")


def check_r3_no_3_disjoint():
    """
    Search for no-3-disjoint (r=3) families beating kappa = 3!
    Note: Can we beat kappa = 3 at small w?
    Let's test:
    - Cyclic 2-uniform and 3-uniform no-3-disjoint families
    - Turan / vertex-disjoint / K(5,2) / K(8,3) / K(11,4) / compositions!
    - Wait: what about 2-uniform (graphs with matching number <= 2, i.e., nu(G) <= 2)?
      By Tutte-Berge / Erdos-Gallai, maximal graphs with nu(G) <= 2 are:
      - K_5 (10 edges -> kappa* = 2.5)
      - K_3 + K_3 (6 edges -> kappa* = sqrt(6) = 2.449)
      - K_2 + K_n (star + edge) -> Wait: K_1 + star has a vertex of degree n!
      - Star of 2 centers (all edges hitting {0, 1}): dual puts y_{0}=1, y_{1}=1 -> kappa <= 2!
      So for w=2, r=3, kappa_disj(2, 3) = 2.5 (EXACT, from K_5)!
    - What about w=3, r=3? Can anything beat K(8,3) (kappa = 8/3 = 2.6667)?
    - What about w=4, r=3? Can anything beat K(11,4) (kappa = 2.75) or 3.0?
    """
    print("\n=== SEARCH 3: NO-3-DISJOINT FAMILIES (r=3, Can we beat 3.0 at small w?) ===")
    # 1. Test K(2r-1, 2) o K(2k-1, k) and Fano o ... and K(3k-1, k) o F
    K32 = complete_intersecting(2)
    K53 = complete_intersecting(3)
    K52 = complete_no_r_disjoint(2, 3)
    Fano = projective_plane(2)
    M32 = compose_families(K32, K32)

    # Also test: 2 disjoint copies of Fano o K(3,2) [w=6, r=3]!
    FK = compose_families(Fano, K32)
    n_FK = 21
    FK_2 = FK + [frozenset(x + n_FK for x in s) for s in FK]
    assert not has_r_disjoint(FK_2, 3)
    res_fk2 = weighted_spread_lp(FK_2, tol=1e-8)
    print(f"  2 x (Fano o K32) [r=3, w=6]   : |F|={len(FK_2):>4}, k*={res_fk2['kappa_star']:.6f}")

    # Test analytic spread of K(5,2) o MAJ3^d [r=3, w=2^{d+1}] and K(8,3) o MAJ3^d [r=3, w=3*2^d]!
    # AND K(3m-1, m) o K(5,3)^d [r=3]!
    def analytic_outer_o_inner_maj(outer_n: int, outer_w: int, inner_k: int, depth: int) -> Tuple[int, float]:
        """Exact spread of K(outer_n, outer_w) o K(2*inner_k-1, inner_k)^{o depth}."""
        comb = math.comb
        # First compute inner log_P[s] for depth
        inner_denom = comb(2 * inner_k - 1, inner_k)
        inner_outer_lp = {t: math.log(comb(2 * inner_k - 1 - t, inner_k - t) / inner_denom) for t in range(1, inner_k + 1)}
        log_P = {1: 0.0}
        w_in = 1
        for _ in range(depth):
            dp = {0: {0: 0.0}}
            for t in range(1, inner_k + 1):
                dp[t] = {}
                for sp, vp in dp[t - 1].items():
                    for sa, va in log_P.items():
                        sn = sp + sa
                        v = vp + va
                        if sn not in dp[t] or v > dp[t][sn]:
                            dp[t][sn] = v
            new_lp = {}
            for t in range(1, inner_k + 1):
                op = inner_outer_lp[t]
                for s, val in dp[t].items():
                    v = op + val
                    if s not in new_lp or v > new_lp[s]:
                        new_lp[s] = v
            log_P = new_lp
            w_in *= inner_k

        # Now apply outer K(outer_n, outer_w)
        out_denom = comb(outer_n, outer_w)
        out_lp = {t: math.log(comb(outer_n - t, outer_w - t) / out_denom) for t in range(1, outer_w + 1)}
        dp = {0: {0: 0.0}}
        for t in range(1, outer_w + 1):
            dp[t] = {}
            for sp, vp in dp[t - 1].items():
                for sa, va in log_P.items():
                    sn = sp + sa
                    v = vp + va
                    if sn not in dp[t] or v > dp[t][sn]:
                        dp[t][sn] = v
        final_lp = {}
        for t in range(1, outer_w + 1):
            op = out_lp[t]
            for s, val in dp[t].items():
                v = op + val
                if s not in final_lp or v > final_lp[s]:
                    final_lp[s] = v
        w_tot = outer_w * w_in
        best_k = min(math.exp(-v / s) for s, v in final_lp.items())
        return w_tot, best_k

    print("\n  Exact analytic spread of K(3m-1, m) o MAJ_{2k-1}^d (ALL are no-3-disjoint, r=3!):")
    for (m, k, d) in [(2, 2, 1), (2, 2, 2), (2, 2, 3), (3, 2, 1), (3, 2, 2), (4, 2, 2), (2, 3, 1), (2, 3, 2), (3, 3, 1), (3, 3, 2), (3, 3, 3)]:
        w_tot, kap = analytic_outer_o_inner_maj(3 * m - 1, m, k, d)
        print(f"    K({3*m-1},{m}) o MAJ_{2*k-1}^{d}: w={w_tot:>4}, kappa* = {kap:.6f}")

    # Random greedy 3-uniform no-3-disjoint on n=9, 10
    rng = random.Random(77)
    best3_r3 = (0.0, "")
    for n in [9, 10]:
        all_3 = [frozenset(c) for c in combinations(range(n), 3)]
        all_masks = [sum(1 << x for x in s) for s in all_3]
        for trial in range(25):
            # Greedy: add sets maintaining no-3-disjoint, preferring low degree
            chosen = []
            chosen_masks = []
            deg = [0] * n
            order = list(range(len(all_3)))
            rng.shuffle(order)
            # Track disjoint pairs among chosen: pair_union_masks = list of (m_i | m_j)
            disj_pairs = []
            for idx in order:
                m = all_masks[idx]
                # Check if m is disjoint from any existing disjoint pair
                if any((m & pu) == 0 for pu in disj_pairs):
                    continue
                # Accept m
                for cm in chosen_masks:
                    if (m & cm) == 0:
                        disj_pairs.append(m | cm)
                chosen.append(all_3[idx])
                chosen_masks.append(m)
            if 10 <= len(chosen) <= 120:
                ku, _ = unweighted_spread(chosen)
                if ku > 2.2 or trial < 5:
                    res = weighted_spread_lp(chosen, tol=1e-7)
                    if res["kappa_star"] > best3_r3[0]:
                        best3_r3 = (res["kappa_star"], f"RandNo3Disj(w=3, n={n}, |F|={len(chosen)}, ku={ku:.5f}, k*={res['kappa_star']:.6f})")
    print(f"  Best random maximal no-3-disjoint w=3 (n=9..10): {best3_r3[1]}")


if __name__ == "__main__":
    check_cyclic_intersecting_3uniform()
    check_4uniform_and_5uniform_intersecting()
    check_r3_no_3_disjoint()
