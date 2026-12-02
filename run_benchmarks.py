"""
Fast & Complete Exact LP Benchmark for Intersecting (r=2) and No-3-Disjoint (r=3)
Families, plus Analytic Exact Spread for Large Recursive / Block Families.
"""

from __future__ import annotations
import math
from itertools import combinations, product
from typing import Dict, List, Sequence, FrozenSet, Tuple

from spread_lp import (
    weighted_spread_lp,
    is_intersecting,
    has_r_disjoint,
    summarize_dual,
    normalize_family,
)
from explore_families import (
    complete_intersecting,
    complete_no_r_disjoint,
    projective_plane,
    pg2_4,
    hilton_milner,
    frankl_shifted,
    compose_families,
    tribes_dual_intersection,
    skewed_majority,
)


def analytic_tribes_dual_spread(s: int, M: int) -> Tuple[int, int, float, str]:
    """
    Exact uniform spread of G_{s, M} (M blocks of size s, w = M + s - 1, n = M*s).
    Returns (w, n, kappa_exact, tight_regime).
    For S hitting t blocks with a_1 >= a_2 >= ... >= a_t >= 1:
    - If a_2 >= 2: Pr = 0.
    - If a_1 >= 2, a_2 = ... = a_t = 1:
        Pr = (1/M) * s^{-(t-1)}, |S| = a_1 + t - 1 <= s + t - 1.
        Tightest at a_1 = s: (M * s^{t-1})^{1/(s + t - 1)}.
        For t >= 1, min over t in {1..M} is achieved at t=1 (M^{1/s}) or t=M ((M s^{M-1})^{1/(M+s-1)}).
    - If a_1 = ... = a_t = 1 (|S| = t in {1..M}):
        Pr = s^{-t} * (1 + t*(s-1)/M).
        kappa_t = s / (1 + t*(s-1)/M)^{1/t}.
        Note (1 + c*t)^{1/t} is strictly decreasing in t >= 1, so t=1 is ALWAYS tightest!
        At t=1: kappa_1 = s / (1 + (s-1)/M) = M*s / (M + s - 1) = n / w!
    """
    w = M + s - 1
    n = M * s
    # Case 1: t=1, |S|=1 -> n / w
    k_single = n / w
    # Case 2: a_1=s, t=1 -> M^{1/s}
    k_block = M ** (1.0 / s)
    # Case 3: a_1=s, t=M -> (M * s^{M-1})^{1/w}
    k_full = math.exp((math.log(M) + (M - 1) * math.log(s)) / w)
    best = min(k_single, k_block, k_full)
    if best == k_single:
        tag = "|S|=1 (n/w)"
    elif best == k_block:
        tag = f"|S|={s} (M^(1/s))"
    else:
        tag = f"|S|={w} (|F|^(1/w))"
    return w, n, best, tag


def analytic_iterated_maj_spread(k: int, depth: int) -> Tuple[int, float]:
    """
    Exact spread of iterated MAJ_{2k-1} = K(2k-1, k)^{o depth} (uniformity w = k^depth).
    Because K(2k-1, k) is vertex- and set-transitive, the uniform distribution is optimal!
    Wait: let's compute the exact recursion on max_{|S|=s} Pr[S <= A] via DP over depth!
    At depth d, a subset S is characterized by the multiset of sizes of its intersections
    with the (2k-1) child subtrees; since log Pr[S <= A] is additive across independent children
    plus log Pr_outer[t children hit], the worst-case kappa_d satisfies:
      kappa_d = min_{1 <= t <= k} min_{s_1,...,s_t in {1..w_{d-1}}}
                 ( Pr_outer(t)^{-1} * prod_{j=1}^t kappa_{d-1}(s_j)^{s_j} )^{1 / sum s_j}
    Wait: let p(d, s) = max_{|S|=s} Pr[S <= A] for depth d!
    We can compute exact kappa_d = min_{s >= 1} p(d, s)^{-1/s} directly by DP if w is modest,
    or exact lower bound via the recursive formula:
      kappa_d >= min_{1 <= r <= k} (kappa_{d-1} * C(2k-1, k) / C(2k-1-r, k-r))^{1/r}  (Wait: that's F_{d-1} o K(2k-1,k)!)
    Let's compute the EXACT worst-case spread of F_d = F_{d-1} o K(2k-1, k) by tracking
    exact best (i.e. largest) P(d, s) = max_{|S|=s} Pr[S <= A]!
    """
    # Exact DP for F_1 = K(2k-1, k), F_d = K(2k-1, k) o F_{d-1} (same isomorphic family as F_{d-1} o K!)
    # Base: depth 0 is a single point: P[1] = 1.0
    # Wait: for depth up to 5 with k=2, w=32 -> tiny!
    # For general depth, let's compute log_P[s] = max_{|S|=s} log Pr[S <= A]
    comb = math.comb
    outer_log_p = {}
    denom = comb(2 * k - 1, k)
    for t in range(1, k + 1):
        outer_log_p[t] = math.log(comb(2 * k - 1 - t, k - t) / denom)

    # Start depth 0
    log_P = {1: 0.0}
    w = 1
    for _ in range(depth):
        new_w = w * k
        # DP: best_sum[t][s] = max sum_{j=1}^t log_P[s_j] with sum s_j = s, s_j in 1..w
        dp = {0: {0: 0.0}}
        for t in range(1, k + 1):
            dp[t] = {}
            for s_prev, val_prev in dp[t - 1].items():
                for s_add, val_add in log_P.items():
                    s_new = s_prev + s_add
                    v = val_prev + val_add
                    if s_new not in dp[t] or v > dp[t][s_new]:
                        dp[t][s_new] = v
        new_log_P = {}
        for t in range(1, k + 1):
            op = outer_log_p[t]
            for s, val in dp[t].items():
                v = op + val
                if s not in new_log_P or v > new_log_P[s]:
                    new_log_P[s] = v
        log_P = new_log_P
        w = new_w

    # kappa = min_{s >= 1} exp(-log_P[s] / s)
    best_k = min(math.exp(-v / s) for s, v in log_P.items())
    return w, best_k


def run_part2():
    print("\n=== PART 1: REMAINING EXACT LP BENCHMARKS (r=2 non-uniform & r=3 no-3-disjoint) ===")
    print("=" * 105)
    print(f"{'Family':<32} {'r':>2} {'w':>5} {'n':>3} {'|F|':>5} {'k_unif':>9} {'kappa*':>9}  Dual support by |S|")
    print("=" * 105)

    K32 = complete_intersecting(2)
    K52 = complete_no_r_disjoint(2, 3)
    K83 = complete_no_r_disjoint(3, 3)
    M32 = compose_families(K32, K32)
    Fano = projective_plane(2)

    cases = [
        # Non-uniform intersecting
        ("SkewMaj(2,1^4;4) [w<=4]", 2, skewed_majority(5, [2, 1, 1, 1, 1], 4)),
        ("SkewMaj(3,2,2,1^4;6) [w<=5]", 2, skewed_majority(7, [3, 2, 2, 1, 1, 1, 1], 6)),
        # r = 3 (no 3 pairwise disjoint)
        ("K(5,2) [r=3, w=2]", 3, K52),
        ("K(8,3) [r=3, w=3]", 3, K83),
        ("K(11,4) [r=3, w=4]", 3, complete_no_r_disjoint(4, 3)),
        ("K(5,2) o K(3,2) [r=3, w=4]", 3, compose_families(K52, K32)),
        ("2 x K(3,2) [r=3, w=2]", 3, K32 + [frozenset(x + 3 for x in s) for s in K32]),
        ("2 x Fano [r=3, w=3]", 3, Fano + [frozenset(x + 7 for x in s) for s in Fano]),
        ("2 x MAJ3^2 [r=3, w=4]", 3, M32 + [frozenset(x + 9 for x in s) for s in M32]),
        ("K(5,2) o Fano [r=3, w=6]", 3, compose_families(K52, Fano)),
    ]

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
        print(f"{name:<32} {r_target:>2} {w_str:>5} {n_verts:>3} {res['size_F']:>5} "
              f"{res['kappa_unif']:>9.5f} {res['kappa_star']:>9.5f}  {dstr}")

    print("\n=== PART 2: EXACT ANALYTIC SPREAD OF ITERATED MAJORITY (r=2, INTERSECTING) ===")
    for k in [2, 3, 4]:
        print(f"\nIterated MAJ_{2*k-1} = K({2*k-1},{k})^o d:")
        max_d = 6 if k == 2 else (4 if k == 3 else 3)
        for d in range(1, max_d + 1):
            w, kap = analytic_iterated_maj_spread(k, d)
            print(f"  depth={d}: w={w:>6}, kappa* = {kap:.6f}")

    print("\n=== PART 3: EXACT SPREAD OF G_{s, M} (f ^ f* FOR TRIBES, r=2, INTERSECTING) ===")
    print(f"{'s':>3} {'M':>12} {'w = M+s-1':>12} {'kappa_exact':>12} {'ln(w)/ln(ln(w))':>16} {'tight_constraint'}")
    for s in range(2, 11):
        M = s ** s
        w, n, kap, tag = analytic_tribes_dual_spread(s, M)
        asym = math.log(w) / math.log(math.log(w)) if w > 3 else float("nan")
        print(f"{s:>3} {M:>12} {w:>12} {kap:>12.6f} {asym:>16.6f}  {tag}")

    print("\nOptimal G_{s, M} for small w (maximizing kappa over s for fixed w):")
    for w_target in [4, 5, 6, 8, 10, 12, 16, 20, 30, 50, 100, 300, 1000, 10000]:
        best_k = 0.0
        best_s = 1
        for s in range(2, min(w_target, 20)):
            M = w_target - s + 1
            if M < 2:
                continue
            _, _, kap, _ = analytic_tribes_dual_spread(s, M)
            if kap > best_k:
                best_k = kap
                best_s = s
        print(f"  w={w_target:>5}: best s={best_s:>2}, M={w_target-best_s+1:>5}, kappa = {best_k:.6f}")


if __name__ == "__main__":
    run_part2()
