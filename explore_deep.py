"""
Deep Computational Exploration:
1. RP2 (6-vertex, 10-set 3-uniform intersecting) and its compositions / iterations
2. Stronger search for w=3, 4, 5 intersecting (r=2) and w=3, 4 no-3-disjoint (r=3)
3. Exact check of ALL 3-uniform intersecting families on n=6, 7 for tau* and kappa*
4. Test generalized block/code/composition constructions for r=2 and r=3!
"""

from __future__ import annotations
import math
import random
from itertools import combinations
from typing import List, FrozenSet, Sequence, Tuple
import numpy as np
from scipy.optimize import linprog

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
)


def rp2_triangulation() -> List[FrozenSet[int]]:
    """
    6-vertex, 10-triangle triangulation of RP^2 (equivalently, antipodal quotient of icosahedron).
    Every vertex has degree 5; every pair of vertices has codegree 2; intersecting!
    """
    # Classic 10-face triangulation of RP^2 on {0,1,2,3,4,5}:
    # Take the 20 faces of the icosahedron mod antipodal map.
    # Equivalently, cyclic shifts mod 5 of {0,1,2} -> wait, 5-cycle + apex 5:
    # Around apex 5: {5,0,1}, {5,1,2}, {5,2,3}, {5,3,4}, {5,4,0}
    # Outer belt (opposite to each): {0,1,3}, {1,2,4}, {2,3,0}, {3,4,1}, {4,0,2}
    # Let's check: does {5,0,1} intersect {2,3,4}? Not present!
    # Check intersection of all 10 triples:
    tris = [
        {5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 4}, {5, 4, 0},
        {0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2},
    ]
    fam = [frozenset(t) for t in tris]
    assert is_intersecting(fam), "RP2 not intersecting!"
    return fam


def fractional_transversal(family: Sequence[FrozenSet[int]]) -> float:
    """Compute exact fractional covering number tau*(F)."""
    elems = sorted({x for s in family for x in s})
    idx = {x: i for i, x in enumerate(elems)}
    n = len(elems)
    m = len(family)
    A = np.zeros((m, n), dtype=np.float64)
    for r, s in enumerate(family):
        for x in s:
            A[r, idx[x]] = -1.0
    b = -np.ones(m, dtype=np.float64)
    c = np.ones(n, dtype=np.float64)
    res = linprog(c, A_ub=A, b_ub=b, bounds=(0.0, None), method="highs")
    assert res.success
    return float(res.fun)


def analytic_compose_spread_dp(
    F_list: Sequence[Tuple[int, dict]],
) -> Tuple[int, float]:
    """
    Given a sequence of families (from outer to inner), where each family is specified
    by (w_i, max_prob_by_size_dict) where max_prob_by_size_dict[t] = max_{|S|=t} Pr[S <= A],
    compute the EXACT uniform spread of their iterated composition F_0 o F_1 o ... o F_{k-1}!
    Note: This is exact whenever each constituent family is symmetric enough that
    max_{|S|=t} Pr[S <= A] depends only on t (true for K(n,w), Fano, RP2, PG(2,q)!).
    Wait: for RP2, every pair has codegree 2/10, every vertex has degree 5/10, every triple 1/10!
    So RP2 is 100% size-homogeneous in max_prob_by_size!
    """
    log_P = {1: 0.0}
    w = 1
    for w_f, p_dict in reversed(F_list):
        dp = {0: {0: 0.0}}
        for t in range(1, w_f + 1):
            dp[t] = {}
            for sp, vp in dp[t - 1].items():
                for sa, va in log_P.items():
                    sn = sp + sa
                    v = vp + va
                    if sn not in dp[t] or v > dp[t][sn]:
                        dp[t][sn] = v
        new_lp = {}
        for t in range(1, w_f + 1):
            op = math.log(p_dict[t])
            for s, val in dp[t].items():
                v = op + val
                if s not in new_lp or v > new_lp[s]:
                    new_lp[s] = v
        log_P = new_lp
        w *= w_f
    best_k = min(math.exp(-v / s) for s, v in log_P.items())
    return w, best_k


def test_rp2_and_compositions():
    print("=== 1. RP^2 (w=3, n=6, |F|=10) AND COMPOSITIONS ===")
    RP2 = rp2_triangulation()
    K32 = complete_intersecting(2)
    K53 = complete_intersecting(3)
    Fano = projective_plane(2)
    K52 = complete_no_r_disjoint(2, 3)

    for name, fam, r_target in [
        ("RP2 [w=3, r=2]", RP2, 2),
        ("RP2 o K(3,2) [w=6, r=2]", compose_families(RP2, K32), 2),
        ("K(3,2) o RP2 [w=6, r=2]", compose_families(K32, RP2), 2),
        ("K(5,2) o RP2 [w=6, r=3]", compose_families(K52, RP2), 3),
        ("2 x RP2 [w=3, r=3]", RP2 + [frozenset(x + 6 for x in s) for s in RP2], 3),
    ]:
        if r_target == 2:
            assert is_intersecting(fam)
        else:
            assert not has_r_disjoint(fam, r_target)
        res = weighted_spread_lp(fam, tol=1e-8)
        dsum = summarize_dual(res["dual"], res["kappa_star"])
        tau = fractional_transversal(fam)
        print(f"  {name:<28}: |F|={len(fam):>4}, tau*={tau:.4f}, k*={res['kappa_star']:.6f}, dual={dsum}")

    # Exact DP for iterated RP2 and mixed compositions!
    p_RP2 = (3, {1: 5/10, 2: 2/10, 3: 1/10})
    p_K32 = (2, {1: 2/3, 2: 1/3})
    p_Fano = (3, {1: 3/7, 2: 1/7, 3: 1/7})
    p_K52 = (2, {1: 2/5, 2: 1/10})
    p_K83 = (3, {1: 3/8, 2: 6/56, 3: 1/56})

    print("\n  Exact DP spreads of RP2 compositions (r=2, intersecting):")
    for label, seq in [
        ("RP2^2 [w=9]", [p_RP2, p_RP2]),
        ("RP2^3 [w=27]", [p_RP2, p_RP2, p_RP2]),
        ("RP2^4 [w=81]", [p_RP2, p_RP2, p_RP2, p_RP2]),
        ("RP2 o K32^2 [w=12]", [p_RP2, p_K32, p_K32]),
        ("Fano o RP2 [w=9]", [p_Fano, p_RP2]),
        ("RP2 o Fano [w=9]", [p_RP2, p_Fano]),
        ("Fano o K32^2 [w=12]", [p_Fano, p_K32, p_K32]),
    ]:
        w, k = analytic_compose_spread_dp(seq)
        print(f"    {label:<24}: w={w:>4}, kappa* = {k:.6f}")

    print("\n  Exact DP spreads of no-3-disjoint (r=3) compositions with RP2:")
    for label, seq in [
        ("K(5,2) o RP2 [w=6]", [p_K52, p_RP2]),
        ("K(5,2) o RP2^2 [w=18]", [p_K52, p_RP2, p_RP2]),
        ("K(8,3) o RP2 [w=9]", [p_K83, p_RP2]),
        ("K(8,3) o RP2^2 [w=27]", [p_K83, p_RP2, p_RP2]),
    ]:
        w, k = analytic_compose_spread_dp(seq)
        print(f"    {label:<24}: w={w:>4}, kappa* = {k:.6f}")


def search_stronger_small_w():
    """
    Stronger randomized / degree-balanced search for:
    - r=2, w=4 on n = 9..14 (can we beat sqrt(5) = 2.236068?)
    - r=2, w=5 on n = 10..13 (can we beat 2.236068 directly at w=5?)
    - r=3, w=3 on n = 8..12 (can we beat 2.8713 or 3.0?)
    - r=3, w=4 on n = 11..14 (can we beat 3.0 at w=4?)
    """
    print("\n=== 2. STRONGER DEGREE-BALANCED GREEDY + LP SEARCH FOR SMALL w ===")
    rng = random.Random(2026)

    # r=2, w=4 on n=10..13
    best_r2_w4 = (0.0, "")
    for n in [10, 11, 12, 13]:
        all_s = [frozenset(c) for c in combinations(range(n), 4)]
        all_m = [sum(1 << x for x in s) for s in all_s]
        for trial in range(50 if n <= 11 else 30):
            rem = list(range(len(all_s)))
            rng.shuffle(rem)
            chosen = []
            deg = [0] * n
            pair_deg = [[0] * n for _ in range(n)]
            while rem:
                sample = rem[:100]
                if trial % 2 == 0:
                    best_i = min(sample, key=lambda i: (max(deg[x] for x in all_s[i]), sum(deg[x] for x in all_s[i])))
                else:
                    # Also penalize max pair codegree!
                    def score(i):
                        el = list(all_s[i])
                        md = max(deg[x] for x in el)
                        mp = max(pair_deg[el[a]][el[b]] for a in range(4) for b in range(a+1, 4))
                        return (mp * 2 + md, sum(deg[x] for x in el))
                    best_i = min(sample, key=score)
                m = all_m[best_i]
                chosen.append(all_s[best_i])
                el = list(all_s[best_i])
                for x in el:
                    deg[x] += 1
                for a in range(4):
                    for b in range(a + 1, 4):
                        pair_deg[el[a]][el[b]] += 1
                        pair_deg[el[b]][el[a]] += 1
                rem = [i for i in rem if (all_m[i] & m) != 0 and i != best_i]
            if 15 <= len(chosen) <= 100:
                ku, _ = unweighted_spread(chosen)
                if ku > 2.15 or (n >= 11 and ku > 2.05):
                    res = weighted_spread_lp(chosen, tol=1e-7)
                    if res["kappa_star"] > best_r2_w4[0]:
                        dsum = summarize_dual(res["dual"], res["kappa_star"])
                        best_r2_w4 = (res["kappa_star"], f"n={n}, |F|={len(chosen)}, ku={ku:.5f}, k*={res['kappa_star']:.6f}, dual={dsum}")
    print(f"  Best r=2, w=4 (n=10..13): {best_r2_w4[1]}")

    # r=2, w=5 on n=11, 12, 13
    best_r2_w5 = (0.0, "")
    for n in [11, 12, 13]:
        all_s = [frozenset(c) for c in combinations(range(n), 5)]
        all_m = [sum(1 << x for x in s) for s in all_s]
        for trial in range(25):
            rem = list(range(len(all_s)))
            rng.shuffle(rem)
            chosen = []
            deg = [0] * n
            while rem and len(chosen) < 90:
                sample = rem[:120]
                best_i = min(sample, key=lambda i: (max(deg[x] for x in all_s[i]), sum(deg[x] for x in all_s[i])))
                m = all_m[best_i]
                chosen.append(all_s[best_i])
                for x in all_s[best_i]:
                    deg[x] += 1
                rem = [i for i in rem if (all_m[i] & m) != 0 and i != best_i]
            if 20 <= len(chosen) <= 90:
                ku, _ = unweighted_spread(chosen)
                if ku > 2.1 or trial < 3:
                    res = weighted_spread_lp(chosen, tol=1e-7)
                    if res["kappa_star"] > best_r2_w5[0]:
                        dsum = summarize_dual(res["dual"], res["kappa_star"])
                        best_r2_w5 = (res["kappa_star"], f"n={n}, |F|={len(chosen)}, ku={ku:.5f}, k*={res['kappa_star']:.6f}, dual={dsum}")
    print(f"  Best r=2, w=5 (n=11..13): {best_r2_w5[1]}")

    # r=3, w=3 on n=9..12 (degree-balanced greedy!)
    best_r3_w3 = (0.0, "")
    for n in [9, 10, 11, 12]:
        all_s = [frozenset(c) for c in combinations(range(n), 3)]
        all_m = [sum(1 << x for x in s) for s in all_s]
        for trial in range(30):
            rem = list(range(len(all_s)))
            rng.shuffle(rem)
            chosen = []
            chosen_m = []
            disj_pairs = []
            deg = [0] * n
            while rem and len(chosen) < 80:
                sample = rem[:100]
                best_i = min(sample, key=lambda i: (max(deg[x] for x in all_s[i]), sum(deg[x] for x in all_s[i])))
                m = all_m[best_i]
                # update disj_pairs
                new_dp = [m | cm for cm in chosen_m if (m & cm) == 0]
                disj_pairs.extend(new_dp)
                chosen.append(all_s[best_i])
                chosen_m.append(m)
                for x in all_s[best_i]:
                    deg[x] += 1
                # filter rem: remove best_i and anything disjoint from any new_dp
                if new_dp:
                    rem = [i for i in rem if i != best_i and all((all_m[i] & pu) != 0 for pu in new_dp)]
                else:
                    rem = [i for i in rem if i != best_i]
            if 15 <= len(chosen) <= 80:
                ku, _ = unweighted_spread(chosen)
                if ku > 2.65 or trial < 3:
                    res = weighted_spread_lp(chosen, tol=1e-7)
                    if res["kappa_star"] > best_r3_w3[0]:
                        dsum = summarize_dual(res["dual"], res["kappa_star"])
                        best_r3_w3 = (res["kappa_star"], f"n={n}, |F|={len(chosen)}, ku={ku:.5f}, k*={res['kappa_star']:.6f}, dual={dsum}")
    print(f"  Best r=3, w=3 (n=9..12): {best_r3_w3[1]}")

    # r=3, w=4 on n=12, 13, 14
    best_r3_w4 = (0.0, "")
    for n in [12, 13, 14]:
        all_s = [frozenset(c) for c in combinations(range(n), 4)]
        all_m = [sum(1 << x for x in s) for s in all_s]
        for trial in range(15):
            rem = list(range(len(all_s)))
            rng.shuffle(rem)
            chosen = []
            chosen_m = []
            deg = [0] * n
            while rem and len(chosen) < 90:
                sample = rem[:120]
                best_i = min(sample, key=lambda i: (max(deg[x] for x in all_s[i]), sum(deg[x] for x in all_s[i])))
                m = all_m[best_i]
                new_dp = [m | cm for cm in chosen_m if (m & cm) == 0]
                chosen.append(all_s[best_i])
                chosen_m.append(m)
                for x in all_s[best_i]:
                    deg[x] += 1
                if new_dp:
                    rem = [i for i in rem if i != best_i and all((all_m[i] & pu) != 0 for pu in new_dp)]
                else:
                    rem = [i for i in rem if i != best_i]
            if 25 <= len(chosen) <= 90:
                ku, _ = unweighted_spread(chosen)
                if ku > 2.75 or trial < 3:
                    res = weighted_spread_lp(chosen, tol=1e-7)
                    if res["kappa_star"] > best_r3_w4[0]:
                        dsum = summarize_dual(res["dual"], res["kappa_star"])
                        best_r3_w4 = (res["kappa_star"], f"n={n}, |F|={len(chosen)}, ku={ku:.5f}, k*={res['kappa_star']:.6f}, dual={dsum}")
    print(f"  Best r=3, w=4 (n=12..14): {best_r3_w4[1]}")


if __name__ == "__main__":
    test_rp2_and_compositions()
    search_stronger_small_w()
