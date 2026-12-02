# Additive vs. Multiplicative Spread Bounds for Families Without $r$ Pairwise Disjoint Sets

[![Lean proof checks](https://github.com/raidwaleed/sunflower-spread-barrier/actions/workflows/lean.yml/badge.svg)](https://github.com/raidwaleed/sunflower-spread-barrier/actions/workflows/lean.yml)

A self-contained mathematical, computational (exact LP + dual witnesses), and machine-checked Lean 4 investigation of the **Disjoint-Sets Spread Problem** $\kappa_{\mathrm{disj}}(w, r)$ — the core bottleneck behind the Erdős–Rado Sunflower Conjecture in the ALWZ / Rao / Tao / Bell–Chueluecha–Warnke (BCW) spread-link framework.

- **Full Research Note (Markdown):** [`PAPER.md`](PAPER.md)
- **Self-Contained LaTeX Manuscript:** [`paper.tex`](paper.tex)
- **Lean 4.36.0 + Mathlib v4.36.0 Library:** [`lean/`](lean/)
- **Verification Entrypoint:** `bash scripts/check.sh`

---

## Core Results Summary

Let $\kappa_{\mathrm{disj}}(w, r)$ denote the supremum of $\kappa$ over all $w$-uniform set families $\mathcal{F}$ admitting a $\kappa$-spread probability distribution while containing no $r$ pairwise disjoint sets ($\nu(\mathcal{F}) \le r - 1$). BCW (2021) gives $\kappa_{\mathrm{disj}}(w, r) = O(r \log w)$; proving an additive bound $\kappa_{\mathrm{disj}}(w, r) = O(r + \log w)$ would resolve the Erdős–Rado Sunflower Conjecture $(Cr)^w$ for all $r \ge \log w$.

| # | Result | Status | Primary Verification Artifact |
|---|---|---|---|
| **Thm 1** | **Generalized Additive Lower Bound ($\mathcal{G}_{r,h,M}$):** explicit $w$-uniform families with $\nu = r-1$ and exact primal = dual spread $\kappa^* = \frac{M(r+h-2)}{M+h-1} = r + (1-o(1))\frac{\ln w}{\ln\ln w}$; for $r=2$, $\kappa^*(\mathcal{G}_{s,s^s}) \to \infty$ (plus nonlinear code in $[s]^w$ vs. linear code barrier $\le 2$) | **Proved & Lean-verified** (code part paper + LP) | [`AdditiveLowerBound.lean`](lean/SunflowerSpread/AdditiveLowerBound.lean), [`verify_additive_bounds.py`](verify_additive_bounds.py), [`verify_constructions.py`](verify_constructions.py) |
| **Thm 2** | **Universal Shifted Upper Bound:** every shifted (left-compressed) $w$-uniform no-$r$-disjoint family satisfies $\kappa^* < 2er$ (zero $\log w$ dependence), and sharply $\kappa^* < 9/2 = 4.5$ for $r = 2$ | **Proved & Lean-verified** | [`ShiftedUpperBound.lean`](lean/SunflowerSpread/ShiftedUpperBound.lean), [`attack_r_dependence.py`](attack_r_dependence.py) |
| **Thm 3** | **Small-$w$ Exact Optima & $r=3$ Records:** $+1$-padding monotonicity (uniform = bounded); $\kappa_{\mathrm{disj}}(3,2) = 2$ ($\mathbb{R}P^2$ triangulation + Füredi 1981); $\kappa_{\mathrm{disj}}(2,3) = 2.5$ ($K_5$ + Tutte–Berge); $K(4,3)^{\circ d}\circ K(5,2)$ hits $10/3$ ($w=6$), $4.041$ ($w=18$), $\to \sqrt{20}$ | **Padding & $\mathbb{R}P^2$ Lean-verified**; remainder paper + LP/DP | [`PaddingAndRP2.lean`](lean/SunflowerSpread/PaddingAndRP2.lean), [`explore_deep.py`](explore_deep.py), [`verify_rwise_and_subsampling.py`](verify_rwise_and_subsampling.py) |
| **Thm 4** | **$r$-Wise Intersecting Spread Dichotomy:** every $r$-wise intersecting $w$-uniform family satisfies $\kappa^{r-1} \le w$ (so $\kappa^* \le e + o(1)$ for $r \ge \ln w$, blocking multiplicative amplification); yet for fixed $r \ge 2$, block-lifting gives $\kappa_{3\text{-wise}}(w) \ge (1-o(1))\frac{\ln\ln w}{\ln\ln\ln w} \to \infty$ | **Upper bound Lean-verified**; lower bound paper + LP | [`RWiseIntersecting.lean`](lean/SunflowerSpread/RWiseIntersecting.lean), [`verify_rwise_and_subsampling.py`](verify_rwise_and_subsampling.py) |
| **Thm 5** | **Single-Set Hitting-Probability Meta-Barrier:** at $r = \ln w$, $K(rw-1, w)$ ($\nu = r-1$) strictly dominates $C(r+\ln w)$-spread Dual-Tribes across all $p \in (1/r, 1)$, ruling out all single-set threshold approaches (ALWZ/Rao/Tao/BCW/Stoeckl/FKNP/Park–Pham) | **Proved + numerically verified** | [`verify_rwise_and_subsampling.py`](verify_rwise_and_subsampling.py) |
| **Thm 6** | **LP-Duality Spread-Subsampling Lemma:** $\kappa p \ge 2 C_{\mathrm{SL}} \kappa' \ln w \implies \Pr_V[\kappa^*(\mathcal{F}[V]) \ge \kappa'] \ge 1/2$, isolating the diagonal case $r = \ln w$ as the core open frontier | **Proved (via Spread Lemma)** | [`PAPER.md`](PAPER.md) §6 |

---

## Lean 4 Formalization (`lean/`)

All Lean 4 proofs compile cleanly under `Lean v4.36.0` + `Mathlib v4.36.0` with `autoImplicit = false`, `warningAsError = true`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, and every theorem audited via `#print axioms` to depend strictly on `[propext, Classical.choice, Quot.sound]`.

| Module | Key Machine-Checked Declarations |
|---|---|
| [`lean/SunflowerSpread/Basic.lean`](lean/SunflowerSpread/Basic.lean) | `IsUniform`, `HasDisjoint`, `NoDisjoint`, `IsIntersecting`, `IsRWiseIntersecting`, `IsSpreadDist`, `IsUniformSpread`, `not_isSpreadDist_of_dual_cover` |
| [`lean/SunflowerSpread/AdditiveLowerBound.lean`](lean/SunflowerSpread/AdditiveLowerBound.lean) | `G_family`, `G_family_uniform`, `G_family_noDisjoint`, `G_family_uniformSpread`, `G_intersecting_spread`, `exists_intersecting_spread_gt` |
| [`lean/SunflowerSpread/ShiftedUpperBound.lean`](lean/SunflowerSpread/ShiftedUpperBound.lean) | `IsShifted`, `shifted_mem_of_le`, `shifted_noDisjoint_witness`, `shifted_noDisjoint_not_spread_2er`, `shifted_intersecting_not_spread_five`, `shifted_intersecting_not_spread_nine_halves` |
| [`lean/SunflowerSpread/RWiseIntersecting.lean`](lean/SunflowerSpread/RWiseIntersecting.lean) | `rWiseIntersecting_spread_pow_le` |
| [`lean/SunflowerSpread/PaddingAndRP2.lean`](lean/SunflowerSpread/PaddingAndRP2.lean) | `rp2Family_uniform`, `rp2Family_intersecting`, `rp2Family_uniformSpread_two`, `padding_step_preserves_spread_and_noDisjoint` |

---

## Python LP & Verification Scripts

Requires Python 3.9+ with `numpy` and `scipy` (HiGHS LP backend):

- [`spread_lp.py`](spread_lp.py) — Exact bisection + HiGHS LP solver over closed intersections (`cl(S)`), extracting both optimal primal $\mu^*$ and dual witness $y^*$ with feasibility & duality-gap assertions ($< 10^{-7}$).
- [`verify_additive_bounds.py`](verify_additive_bounds.py) — Exact LP verification of $\mathcal{G}_{r, h, M}$ and the 1-shot peeling drop ($h$ on deletion 1, then $1$ per step).
- [`verify_constructions.py`](verify_constructions.py) — Verifies $\mathcal{G}_{s, s^s}$, the nonlinear $w$-partite code $\mathcal{C}_{s,s^s,s} \subseteq [s]^w$, and the Padding Lemma.
- [`verify_rwise_and_subsampling.py`](verify_rwise_and_subsampling.py) — Verifies $K(4,3)^{\circ d} \circ K(5,2)$, 3-wise intersecting block-lifts $\mathcal{B}(\mathcal{I}, s)$, and the Theorem 5 Meta-Barrier hitting probabilities.
- [`attack_r_dependence.py`](attack_r_dependence.py) — Shifted family $\mathcal{S}(n,w,r)$ spreads, greedy no-$r$-disjoint search ($r = 2..5$), and $(b, h, \ell)$ partial-block optimization up to $r = 50, w = 10^8$.
- [`inspect_duals_and_subsampling.py`](inspect_duals_and_subsampling.py) — Dual support inspection for mixed/union families and empirical subsampling $\kappa^*(\mathcal{F}[V])$ vs. $\nu(\mathcal{F}[V])$.
- [`explore_families.py`](explore_families.py), [`run_benchmarks.py`](run_benchmarks.py), [`search_extremal.py`](search_extremal.py), [`explore_deep.py`](explore_deep.py) — Small-$w$ benchmarks and extremal searches.

---

## Reproducing All Checks

```bash
# Run full Lean 4 build, zero-sorry/axiom audit, and Python verification checks:
bash scripts/check.sh

# Lean-only check (as run in GitHub Actions CI):
bash scripts/check.sh --lean-only
```

---

## Disclosure

This repository (mathematical exposition, Python LP verification scripts, and Lean 4 formalizations) was developed with AI assistance (Antigravity / Gemini) under human research direction. All computational claims are verified by exact HiGHS LP solves, and all Lean-tagged theorems are machine-checked by Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry`s and standard axioms only.
