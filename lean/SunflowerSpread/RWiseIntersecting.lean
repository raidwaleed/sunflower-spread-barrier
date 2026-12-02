module

public import SunflowerSpread.Basic

@[expose] public section

open scoped BigOperators

namespace SunflowerSpread

variable {α : Type*} [DecidableEq α]

/-- **Theorem 4 (`r`-Wise Intersecting Spread Upper Bound):**
Every `r`-wise intersecting `w`-uniform `κ`-spread family satisfies `κ ^ (r - 1) ≤ w`.
In particular, for `r ≥ log w`, `κ ≤ e + o(1)`. -/
theorem rWiseIntersecting_spread_pow_le
    {F : Finset (Finset α)} {μ : Finset α → ℝ} {w r : ℕ} {κ : ℝ}
    (hr : 2 ≤ r)
    (hunif : IsUniform F w)
    (hint : IsRWiseIntersecting F r)
    (hsp : IsSpreadDist F μ κ) :
    κ ^ (r - 1) ≤ (w : ℝ) := by
  let U : Finset α := F.biUnion id
  let p : α → ℝ := fun x => ∑ A ∈ F.filter (fun A => x ∈ A), μ A
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x =>
    Finset.sum_nonneg fun A hA => hsp.nonneg A (Finset.mem_filter.mp hA).1
  have hp_le : ∀ x, p x ≤ κ⁻¹ := fun x => by
    have h1 := hsp.spread {x} (Finset.singleton_nonempty x)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] at h1
    exact h1
  -- Step 1: ∑_{x ∈ U} p x = w
  have hsum_p : ∑ x ∈ U, p x = (w : ℝ) := by
    have hcomm : ∑ x ∈ U, ∑ A ∈ F.filter (fun A => x ∈ A), μ A =
        ∑ A ∈ F, ∑ x ∈ U.filter (fun x => x ∈ A), μ A := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    change ∑ x ∈ U, ∑ A ∈ F.filter (fun A => x ∈ A), μ A = (w : ℝ)
    rw [hcomm]
    have hinner : ∀ A ∈ F, ∑ x ∈ U.filter (fun x => x ∈ A), μ A = (w : ℝ) * μ A := by
      intro A hA
      have hsub : U.filter (fun x => x ∈ A) = A := by
        ext x
        simp only [Finset.mem_filter, U, Finset.mem_biUnion, id_eq]
        exact ⟨fun h => h.2, fun hx => ⟨⟨A, hA, hx⟩, hx⟩⟩
      rw [hsub, Finset.sum_const, nsmul_eq_mul, hunif A hA]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hsp.sum_eq_one, mul_one]
  -- Step 2: 1 ≤ ∑_{x ∈ U} (p x) ^ r
  have hone_le_sum_pow : (1 : ℝ) ≤ ∑ x ∈ U, (p x) ^ r := by
    let T : Finset (Fin r → Finset α) := Fintype.piFinset (fun _ : Fin r => F)
    have hT_mem : ∀ f : Fin r → Finset α, f ∈ T ↔ ∀ i, f i ∈ F := fun f => by
      simp [T]
    have hsum_T : ∑ f ∈ T, ∏ i : Fin r, μ (f i) = 1 := by
      calc ∑ f ∈ T, ∏ i : Fin r, μ (f i)
          = ∏ _i : Fin r, ∑ A ∈ F, μ A :=
            (Finset.prod_univ_sum (t := fun _ : Fin r => F) (f := fun _ A => μ A)).symm
        _ = ∏ _i : Fin r, (1 : ℝ) := by simp [hsp.sum_eq_one]
        _ = 1 := by simp
    have hsum_x : ∑ x ∈ U, (p x) ^ r =
        ∑ f ∈ T, (∏ i : Fin r, μ (f i)) *
          (∑ x ∈ U, if ∀ i : Fin r, x ∈ f i then (1 : ℝ) else 0) := by
      -- Expand (p x)^r = ∑_{f ∈ T} ∏ i, (if x ∈ f i then μ (f i) else 0)
      have hexp : ∀ x ∈ U, (p x) ^ r =
          ∑ f ∈ T, (∏ i : Fin r, μ (f i)) * (if ∀ i : Fin r, x ∈ f i then (1 : ℝ) else 0) := by
        intro x _
        have hpx : p x = ∑ A ∈ F, if x ∈ A then μ A else 0 := by
          simp [p, Finset.sum_filter]
        rw [hpx]
        calc (∑ A ∈ F, if x ∈ A then μ A else 0) ^ r
            = ∏ _i : Fin r, (∑ A ∈ F, if x ∈ A then μ A else 0) := by
              simp [Finset.prod_const]
          _ = ∑ f ∈ T, ∏ i : Fin r, (if x ∈ f i then μ (f i) else 0) :=
              Finset.prod_univ_sum (t := fun _ : Fin r => F) (f := fun _ A => if x ∈ A then μ A else 0)
          _ = ∑ f ∈ T, (∏ i : Fin r, μ (f i)) * (if ∀ i : Fin r, x ∈ f i then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun f _ => ?_
              by_cases hall : ∀ i : Fin r, x ∈ f i
              · simp [hall]
              · simp only [hall, ↓reduceIte, mul_zero]
                push Not at hall
                obtain ⟨i₀, hi₀⟩ := hall
                exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_sum]
    rw [hsum_x]
    calc (1 : ℝ) = ∑ f ∈ T, ∏ i : Fin r, μ (f i) := hsum_T.symm
      _ ≤ ∑ f ∈ T, (∏ i : Fin r, μ (f i)) *
            (∑ x ∈ U, if ∀ i : Fin r, x ∈ f i then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun f hf => ?_
        have hfF : ∀ i, f i ∈ F := (hT_mem f).mp hf
        have hprod_nn : 0 ≤ ∏ i : Fin r, μ (f i) :=
          Finset.prod_nonneg fun i _ => hsp.nonneg (f i) (hfF i)
        obtain ⟨x₀, hx₀⟩ := hint f hfF
        have hx₀U : x₀ ∈ U := by
          refine Finset.mem_biUnion.mpr ⟨f ⟨0, by omega⟩, hfF _, hx₀ _⟩
        have hge1 : (1 : ℝ) ≤ ∑ x ∈ U, if ∀ i : Fin r, x ∈ f i then (1 : ℝ) else 0 := by
          have hsingle := Finset.single_le_sum
            (f := fun x => if ∀ i : Fin r, x ∈ f i then (1 : ℝ) else 0)
            (fun x _ => by split_ifs <;> norm_num) hx₀U
          simpa [hx₀] using hsingle
        nlinarith
  -- Step 3: ∑_{x ∈ U} (p x)^r ≤ (κ⁻¹)^(r - 1) * ∑_{x ∈ U} p x = (κ⁻¹)^(r - 1) * w
  have hsum_pow_le : ∑ x ∈ U, (p x) ^ r ≤ κ⁻¹ ^ (r - 1) * (w : ℝ) := by
    rw [← hsum_p, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hpow : (p x) ^ r = (p x) ^ (r - 1) * p x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hp_nonneg x) (hp_le x) (r - 1)) (hp_nonneg x)
  -- Step 4: Conclude κ ^ (r - 1) ≤ w
  have hcomb : (1 : ℝ) ≤ κ⁻¹ ^ (r - 1) * (w : ℝ) := hone_le_sum_pow.trans hsum_pow_le
  have hκpow_pos : (0 : ℝ) < κ ^ (r - 1) := pow_pos hsp.kappa_pos (r - 1)
  have hmul : κ ^ (r - 1) * (1 : ℝ) ≤ κ ^ (r - 1) * (κ⁻¹ ^ (r - 1) * (w : ℝ)) :=
    mul_le_mul_of_nonneg_left hcomb hκpow_pos.le
  rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hsp.kappa_pos.ne', one_pow, one_mul] at hmul
  exact hmul

end SunflowerSpread
