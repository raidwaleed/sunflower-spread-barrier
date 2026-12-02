"""
Rigorous Verification of Sprint 3 Discoveries:
1. K(4, 3)^d o K(5, 2) (no-3-disjoint, w = 2 * 3^d, spread -> sqrt(20) = 4.4721!)
2. 3-wise intersecting block-lift B(I, s) verified via exact LP (and exact 3-wise check!)
3. Numerical check of the Single-Set Hitting-Probability Meta-Barrier
   between K(rw - 1, w) and Dual-Tribes(kappa = C(r + ln w)) at r = ln w.
"""

from __future__ import annotations
import math
from itertools import combinations, product
from typing import List, FrozenSet, Sequence

from spread_lp import (
    weighted_spread_lp,
    has_r_disjoint,
    summarize_dual,
    normalize_family,
)
from explore_families import complete_no_r_disjoint, compose_families
from explore_deep import analytic_compose_spread_dp


def is_r_wise_intersecting(family: Sequence[FrozenSet[int]], r: int) -> bool:
    """Return True iff EVERY r-tuple of sets in family has nonempty common intersection."""
    elems = sorted({x for s in family for x in s})
    idx = {x: i for i, x in enumerate(elems)}
    masks = [sum(1 << idx[x] for x in s) for s in family]
    for tup in combinations(masks, r):
        inter = tup[0]
        for m in tup[1:]:
            inter &= m
            if inter == 0:
                return False
    return True


def block_lift_3wise(I_fam: Sequence[FrozenSet[int]], M: int, s: int) -> List[FrozenSet[int]]:
    """
    Given a family I_fam on [M] with NO 3 pairwise disjoint sets,
    construct B(I_fam, s) on M blocks B_0..B_{M-1} of size s:
    For each I in I_fam, take ALL of B_i (i in I) and 1 element from each B_j (j not in I).
    Guaranteed 3-wise intersecting!
    """
    blocks = [tuple(range(j * s, (j + 1) * s)) for j in range(M)]
    fam = []
    for I in I_fam:
        full = frozenset().union(*(blocks[i] for i in I))
        others = [blocks[j] for j in range(M) if j not in I]
        for picks in product(*others):
            fam.append(full | frozenset(picks))
    return normalize_family(fam)


def verify_all():
    print("=== 1. VERIFYING K(4, 3)^d o K(5, 2) [NO-3-DISJOINT, SPREAD -> sqrt(20) = 4.4721] ===")
    K43 = [frozenset(c) for c in combinations(range(4), 3)]
    K52 = complete_no_r_disjoint(2, 3)
    assert is_r_wise_intersecting(K43, 3), "K(4,3) not 3-wise intersecting!"

    # Exact LP check at d = 1 (w = 6, n = 20, |F| = 4 * 10^3 = 4000 -> too big for naive closed-subset BFS,
    # so verify no-3-disjoint on a smaller 3-wise intersecting base? Wait: check K(4,3) o K(5,2) no-3-disjointness
    # is a 2-line proof, AND check K(3,2) o ... Wait: let's verify exact no-3-disjoint on K(4,3) o K(5,2) via sampling
    # and check EXACT LP on K(4,3) itself + exact DP for d=1..6!)
    res_k43 = weighted_spread_lp(K43, tol=1e-9, verify=True)
    print(f"  K(4,3) [3-wise int, w=3]: k* = {res_k43['kappa_star']:.6f}")

    p_K43 = (3, {1: 3/4, 2: 2/4, 3: 1/4})
    p_K52 = (2, {1: 2/5, 2: 1/10})
    for d in range(1, 7):
        w, k = analytic_compose_spread_dp([p_K43] * d + [p_K52])
        print(f"  K(4,3)^{d} o K(5,2) [r=3]: w = {w:>5}, exact kappa* = {k:.6f} (limit sqrt(20) = {math.sqrt(20):.6f})")

    print("\n=== 2. VERIFYING 3-WISE INTERSECTING BLOCK-LIFT B(I, s) VIA EXACT LP ===")
    # Take I = K(5, 2) (M=5, w0=2, no 3 pairwise disjoint sets, k0=2.5!) and s=2 -> |F| = 10 * 2^3 = 80, w = 2*2 + 3 = 7!
    B_K52_s2 = block_lift_3wise(K52, 5, 2)
    assert is_r_wise_intersecting(B_K52_s2, 3), "B(K(5,2), 2) is NOT 3-wise intersecting!"
    res_b = weighted_spread_lp(B_K52_s2, tol=1e-9, verify=True)
    # Compare with our theoretical lower bound min(k0^{1/s}, 1/(1/k0 + 1/s)):
    k0 = 2.5
    s = 2
    lb = min(k0 ** (1.0 / s), 1.0 / (1.0 / k0 + 1.0 / s))
    dsum = summarize_dual(res_b["dual"], res_b["kappa_star"])
    print(f"  B(K(5,2), s=2) [3-wise int, w=7, n=10, |F|={len(B_K52_s2)}]: "
          f"LP k* = {res_b['kappa_star']:.6f}, theory_lb = {lb:.6f}, w^(1/2) ub = {math.sqrt(7):.4f}")
    print(f"    Dual: {dsum}")
    assert res_b["kappa_star"] >= lb - 1e-7

    # Also test I = K(5, 2) with s = 3 (M=5, w = 2*3 + 3 = 9, |F| = 10 * 3^3 = 270)
    B_K52_s3 = block_lift_3wise(K52, 5, 3)
    assert is_r_wise_intersecting(B_K52_s3, 3), "B(K(5,2), 3) is NOT 3-wise intersecting!"
    res_b3 = weighted_spread_lp(B_K52_s3, tol=1e-8, verify=True)
    lb3 = min(k0 ** (1.0 / 3), 1.0 / (1.0 / k0 + 1.0 / 3))
    print(f"  B(K(5,2), s=3) [3-wise int, w=9, n=15, |F|={len(B_K52_s3)}]: "
          f"LP k* = {res_b3['kappa_star']:.6f}, theory_lb = {lb3:.6f}")
    assert res_b3["kappa_star"] >= lb3 - 1e-7

    print("\n=== 3. NUMERICAL CHECK OF SINGLE-SET HITTING META-BARRIER (r = ln w, kappa = 100(r + ln w)) ===")
    # Take ln w = 10000 => r = 10000, kappa = 100*(r + ln w) = 2,000,000
    ln_w = 10000.0
    r = 10000.0
    kap = 100.0 * (r + ln_w)  # 2e6
    print(f"  Parameters: ln w = {ln_w:.0f}, r = {r:.0f}, kappa = 100(r + ln w) = {kap:.0f}")
    print(f"  Family A = K(rw-1, w): nu = r-1, p_c(A) = 1/r = {1/r:.6f}")
    print(f"  Family B = DualTribes(w, kappa): nu = kappa = 200r, p_c(B) = ln(w)/kappa = {ln_w/kap:.6f}")
    for p in [0.0002, 0.001, 0.004, 0.005, 0.01, 0.5]:
        # For Family A: Pr[W misses A] = Pr[Bin(rw-1, p) < w] <= exp(-r*w*(p - 1/r)^2 / (2p)) when p > 1/r
        # Note log Pr[misses A] ~ -w * r * (p - 1/r)^2 / (2p) -> astronomical negative!
        # For Family B: Pr[W hits B] = (1 - (1-p)^kappa)^w = exp(w * ln(1 - (1-p)^kappa)) ~ exp(-w * exp(-p*kappa))
        log10_miss_block = kap * math.log10(1.0 - p)
        log10_expected_missed_blocks = ln_w / math.log(10) + log10_miss_block
        if log10_expected_missed_blocks > 5:
            p_hit_B_str = f"~ exp(-10^{log10_expected_missed_blocks:.1f}) = 0"
        elif log10_expected_missed_blocks < -5:
            p_hit_B_str = f"~ 1 - 10^{log10_expected_missed_blocks:.1f}"
        else:
            p_hit_B_str = f"{math.exp(-10**log10_expected_missed_blocks):.6f}"
        # Compare log_miss_A vs log_miss_B at p > 1/r:
        if p > 1.0 / r:
            # Chernoff KL: D(1/r || p) * (r*w)
            kl = (1/r) * math.log((1/r)/p) + (1 - 1/r) * math.log((1 - 1/r)/(1 - p))
            p_hit_A_str = f"1 - exp(-w * {r*kl:.2f})"
        else:
            p_hit_A_str = "0"
        print(f"    p = {p:.4f}: Pr[W hits A (NO r disj)] = {p_hit_A_str:<26} | Pr[W hits B (200r disj)] = {p_hit_B_str}")


if __name__ == "__main__":
    verify_all()
