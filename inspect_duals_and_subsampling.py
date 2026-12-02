"""
Computational Diagnostic for Directions A & B:
1. Inspect exact LP duals y*_S on mixed/adversarial no-r-disjoint families
   (e.g., K(aw-1, w) + G_{b, h, M}, shifted + non-shifted, RP2 mixtures).
2. Test Strong Spread-Subsampling: for V ~ Bin(n, p), measure E[kappa*(F[V])] / (kappa*p)
   and E[nu(F[V])] on Dual-Tribes, K(n, w), G_{r, h, M}, and adversarial mixtures.
3. Test fractional packing nu*(F[V]) vs integral packing nu(F[V]) vs spread kappa*(F[V]).
"""

from __future__ import annotations
import math
import random
from itertools import combinations, product
from typing import List, FrozenSet, Sequence, Tuple
import numpy as np

from spread_lp import (
    weighted_spread_lp,
    has_r_disjoint,
    summarize_dual,
    normalize_family,
)
from explore_families import complete_no_r_disjoint, compose_families, complete_intersecting
from explore_deep import rp2_triangulation, fractional_transversal
from verify_additive_bounds import generalized_G


def exact_packing_number(family: Sequence[FrozenSet[int]], max_r: int = 10) -> int:
    """Exact maximum number nu(F) of pairwise disjoint sets in family."""
    if not family:
        return 0
    for r in range(2, max_r + 1):
        if not has_r_disjoint(family, r):
            return r - 1
    return max_r


def dual_tribes(w: int, m: int) -> List[FrozenSet[int]]:
    """Complete w-partite hypergraph K_{m,...,m}^{(w)}: w blocks of size m."""
    blocks = [tuple(range(j * m, (j + 1) * m)) for j in range(w)]
    return [frozenset(picks) for picks in product(*blocks)]


def test_mixed_no_r_disjoint_duals():
    print("=== 1. EXACT LP DUALS OF MIXED / ADVERSARIAL NO-r-DISJOINT FAMILIES ===")
    K32 = complete_intersecting(2)
    K52 = complete_no_r_disjoint(2, 3)
    K53 = complete_intersecting(3)
    K83 = complete_no_r_disjoint(3, 3)
    RP2 = rp2_triangulation()
    G323 = generalized_G(3, 2, 3)  # w=4, n=9, nu=2, k*=2.25
    G324 = generalized_G(3, 2, 4)  # w=5, n=12, nu=2, k*=2.40

    def shift_fam(fam, offset):
        return [frozenset(x + offset for x in s) for s in fam]

    # Disjoint unions: nu(F1 + F2) = nu(F1) + nu(F2)
    cases = [
        ("K(5,3) + RP2 [w=3, r=3]", 3, K53 + shift_fam(RP2, 5)),
        ("K(8,3) + RP2 [w=3, r=4]", 4, K83 + shift_fam(RP2, 8)),
        ("K(7,4) + G_{3,2,3} [w=4, r=4]", 4, complete_no_r_disjoint(4, 2) + shift_fam(G323, 7)),
        ("RP2 + RP2 + RP2 [w=3, r=4]", 4, RP2 + shift_fam(RP2, 6) + shift_fam(RP2, 12)),
        # Overlapping union: RP2 on {0..5} + star on {0} hitting {6..9} (nu = 2 -> r=3!)
        ("RP2 + Star(0) [w=3, r=3]", 3, RP2 + [frozenset({0, a, b}) for a, b in combinations(range(6, 10), 2)]),
        # G_{3,2,3} + K(3,2) padded? No, keep uniform: G_{3,2,3} on {0..8} + MAJ3^2 on {9..17} (nu = 2+1 = 3 -> r=4)
        ("G_{3,2,3} + MAJ3^2 [w=4, r=4]", 4, G323 + shift_fam(compose_families(K32, K32), 9)),
    ]

    for name, r_target, fam in cases:
        fam = normalize_family(fam)
        assert not has_r_disjoint(fam, r_target), f"{name} has {r_target} disjoint!"
        assert has_r_disjoint(fam, r_target - 1), f"{name} doesn't have {r_target-1} disjoint!"
        res = weighted_spread_lp(fam, tol=1e-8, verify=True)
        tau = fractional_transversal(fam)
        dsum = summarize_dual(res["dual"], res["kappa_star"])
        dstr = ", ".join(f"|S|={s}:({cnt}, y={tot:.2f}, c={con:.2f})" for s, (cnt, tot, con) in dsum.items())
        print(f"  {name:<32}: |F|={len(fam):>4}, tau*={tau:.3f}, k*={res['kappa_star']:.5f}, "
              f"k*/r={res['kappa_star']/r_target:.4f} | {dstr}")


def test_subsampling_spread():
    print("\n=== 2. STRONG SPREAD-SUBSAMPLING TEST: V ~ Bin(n, p) ===")
    rng = random.Random(2026)

    families = [
        ("DualTribes(w=3, m=5) [k=5]", dual_tribes(3, 5), 5.0),
        ("DualTribes(w=4, m=4) [k=4]", dual_tribes(4, 4), 4.0),
        ("K(11, 3) [k=3.667]", [frozenset(c) for c in combinations(range(11), 3)], 11.0 / 3.0),
        ("G_{r=4, h=2, M=3} [k=3.0]", normalize_family(generalized_G(4, 2, 3)), 3.0),
        ("G_{r=3, h=2, M=4} [k=2.4]", normalize_family(generalized_G(3, 2, 4)), 2.4),
        ("K(5,2) o RP2 [w=6, k=2.924]", normalize_family(compose_families(complete_no_r_disjoint(2, 3), rp2_triangulation())), 2.924018),
    ]

    for name, fam, k0 in families:
        verts = sorted({x for s in fam for x in s})
        n = len(verts)
        for p in [0.5, 0.7]:
            ks = []
            nus = []
            taus = []
            trials = 40
            for _ in range(trials):
                V = {v for v in verts if rng.random() < p}
                sub = [s for s in fam if s <= V]
                if not sub:
                    ks.append(0.0)
                    nus.append(0)
                    taus.append(0.0)
                else:
                    if len(sub) <= 350:
                        res = weighted_spread_lp(sub, tol=1e-6, verify=False)
                        ks.append(res["kappa_star"])
                    else:
                        # fast unweighted lower bound
                        ks.append(float("nan"))
                    nus.append(exact_packing_number(sub, max_r=8))
                    taus.append(fractional_transversal(sub))
            valid_k = [x for x in ks if not math.isnan(x)]
            mean_k = sum(valid_k) / len(valid_k) if valid_k else float("nan")
            med_k = sorted(valid_k)[len(valid_k) // 2] if valid_k else float("nan")
            mean_nu = sum(nus) / len(nus)
            mean_tau = sum(taus) / len(taus)
            hit_rate = sum(1 for x in nus if x > 0) / trials
            print(f"  {name:<30} p={p:.1f} (k*p={k0*p:.2f}): "
                  f"hit={hit_rate:.2f}, E[k*(F[V])]={mean_k:.3f} (med={med_k:.3f}), "
                  f"E[nu]={mean_nu:.2f}, E[tau*]={mean_tau:.2f}")


def test_disjoint_union_spread_algebra():
    """
    Exact check: What is kappa*(F1 disjoint-union F2)?
    Suppose F1 has kappa* = k1 (uniformity w) and F2 has kappa* = k2 (uniformity w).
    Put probability alpha on F1 and (1 - alpha) on F2!
    Then for any S <= V1: Pr[S <= A] <= alpha * k1^{-|S|}.
    For any S <= V2: Pr[S <= A] <= (1 - alpha) * k2^{-|S|}.
    Tightest at |S| = w: kappa <= min( (k1^w / alpha)^{1/w}, (k2^w / (1-alpha))^{1/w} ).
    Maximizing over alpha gives: alpha / k1^w = (1 - alpha) / k2^w =>
      kappa*(F1 + F2) = (k1^w + k2^w)^{1/w} <= max(k1, k2) * 2^{1/w}!!
    Wait: Verify this EXACT L_w-norm formula for disjoint unions!
    """
    print("\n=== 3. DISJOINT UNION L_w-NORM FORMULA CHECK ===")
    RP2 = rp2_triangulation()  # w=3, k*=2.0
    K53 = complete_intersecting(3)  # w=3, k*=5/3
    fam = RP2 + [frozenset(x + 6 for x in s) for s in K53]
    res = weighted_spread_lp(fam, tol=1e-9, verify=True)
    # Wait: for RP2, tightest is |S|=1 (not |S|=3), so alpha/2 <= 1/k => alpha <= 2/k;
    # for K53, tightest is |S|=1: (1-alpha)/(5/3) <= 1/k => 1-alpha <= (5/3)/k!
    # Adding them: 1 <= (2 + 5/3)/k => k <= 11/3 = 3.6667!!
    # WAIT A SECOND! CHECK WHAT LP ACTUALLY GIVES FOR RP2 + K(5,3)!!
    print(f"  RP2 + K(5,3) [w=3, r=3]: LP k* = {res['kappa_star']:.6f} "
          f"(compare (2^3 + (5/3)^3)^(1/3) = {(8 + (5/3)**3)**(1/3):.6f}, "
          f"and sum k1+k2 = {2 + 5/3:.6f}, and |F|^(1/3) = {20**(1/3):.6f})")
    print(f"  Dual: {summarize_dual(res['dual'], res['kappa_star'])}")


if __name__ == "__main__":
    test_mixed_no_r_disjoint_duals()
    test_subsampling_spread()
    test_disjoint_union_spread_algebra()
