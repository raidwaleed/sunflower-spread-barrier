module

public import SunflowerSpread.Basic

@[expose] public section

open scoped BigOperators

namespace SunflowerSpread

/-- A finite family of subsets of `ℕ` is shifted (left-compressed) if replacing any element `j ∈ A`
by a smaller element `i ∉ A` keeps the set in `F`. -/
def IsShifted (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ i j : ℕ, i < j → j ∈ A → i ∉ A → insert i (A.erase j) ∈ F

/-- Helper: if `k₀` is the smallest index where `B[k] < A[k]`, then `B[k₀] ∉ A`,
and replacing `A[k₀]` with `B[k₀]` produces a set `A'` whose sorted elements agree with `A`
except at index `k₀`, where `A'[k₀] = B[k₀]`. -/
lemma orderEmbOfFin_replace_at_first_lt
    {w : ℕ} {A B : Finset ℕ} (hA : A.card = w) (hB : B.card = w)
    (k₀ : Fin w)
    (hfirst : ∀ m : Fin w, m < k₀ → B.orderEmbOfFin hB m = A.orderEmbOfFin hA m)
    (hlt : B.orderEmbOfFin hB k₀ < A.orderEmbOfFin hA k₀) :
    let x := B.orderEmbOfFin hB k₀
    let y := A.orderEmbOfFin hA k₀
    let A' : Finset ℕ := insert x (A.erase y)
    x ∉ A ∧
    (∃ hA' : A'.card = w,
      ∀ k : Fin w, A'.orderEmbOfFin hA' k =
        if k = k₀ then x else A.orderEmbOfFin hA k) := by
  intro x y A'
  have hyA : y ∈ A := Finset.orderEmbOfFin_mem A hA k₀
  have hx_not_A : x ∉ A := by
    intro hxA
    have hmem_range : x ∈ Set.range (A.orderEmbOfFin hA) := by
      rw [Finset.range_orderEmbOfFin A hA]
      exact hxA
    rcases hmem_range with ⟨m, hm⟩
    have hm_lt : m < k₀ := by
      have : A.orderEmbOfFin hA m < A.orderEmbOfFin hA k₀ := by
        simpa [hm, x, y] using hlt
      exact (A.orderEmbOfFin hA).strictMono.lt_iff_lt.mp this
    have heq : B.orderEmbOfFin hB m = A.orderEmbOfFin hA m := hfirst m hm_lt
    have hBm_lt : B.orderEmbOfFin hB m < B.orderEmbOfFin hB k₀ :=
      (B.orderEmbOfFin hB).strictMono hm_lt
    rw [heq, hm] at hBm_lt
    exact lt_irrefl x hBm_lt
  have hx_not_erase : x ∉ A.erase y := fun h => hx_not_A (Finset.mem_of_mem_erase h)
  have hA'_card : A'.card = w := by
    rw [Finset.card_insert_of_notMem hx_not_erase, Finset.card_erase_of_mem hyA, hA]
    have : 0 < w := lt_of_le_of_lt (Nat.zero_le _) k₀.isLt
    omega
  refine ⟨hx_not_A, hA'_card, ?_⟩
  let fFun : Fin w → ℕ := fun k => if k = k₀ then x else A.orderEmbOfFin hA k
  have hf_strict : StrictMono fFun := by
    intro k₁ k₂ hk
    dsimp [fFun]
    by_cases h1 : k₁ = k₀
    · subst h1
      have h2 : k₂ ≠ k₁ := ne_of_gt hk
      simp only [↓reduceIte, h2]
      exact lt_trans hlt ((A.orderEmbOfFin hA).strictMono hk)
    · by_cases h2 : k₂ = k₀
      · subst h2
        simp only [h1, ↓reduceIte]
        rw [← hfirst k₁ hk]
        exact (B.orderEmbOfFin hB).strictMono hk
      · simp only [h1, h2, ↓reduceIte]
        exact (A.orderEmbOfFin hA).strictMono hk
  let fEmb : Fin w ↪o ℕ := OrderEmbedding.ofStrictMono fFun hf_strict
  have hf_mem : ∀ k : Fin w, fEmb k ∈ A' := by
    intro k
    change fFun k ∈ insert x (A.erase y)
    dsimp [fFun]
    by_cases hk : k = k₀
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem A hA k⟩)
      intro heq
      exact hk ((A.orderEmbOfFin hA).injective heq)
  have hEqEmb : (fEmb : Fin w → ℕ) = A'.orderEmbOfFin hA'_card :=
    Finset.orderEmbOfFin_unique hA'_card hf_mem fEmb.strictMono
  intro k
  exact (congrFun hEqEmb k).symm

/-- **Coordinatewise Dominance in Shifted Families:**
If `F` is shifted, `A ∈ F`, `B.card = A.card`, and `B[k] ≤ A[k]` for every sorted index `k`,
then `B ∈ F`. -/
lemma shifted_mem_of_le
    {F : Finset (Finset ℕ)} (hsh : IsShifted F) {w : ℕ} :
    ∀ n : ℕ, ∀ {A B : Finset ℕ}, ∑ z ∈ A, z = n →
      A ∈ F → (hA : A.card = w) → (hB : B.card = w) →
      (∀ k : Fin w, B.orderEmbOfFin hB k ≤ A.orderEmbOfFin hA k) → B ∈ F := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hsum hAF hA hB hle
    by_cases heq : ∀ k : Fin w, B.orderEmbOfFin hB k = A.orderEmbOfFin hA k
    · have hAB : B = A := by
        ext z
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin B hB,
            ← Finset.mem_coe, ← Finset.range_orderEmbOfFin A hA]
        simp only [Set.mem_range]
        constructor <;> rintro ⟨k, rfl⟩
        · exact ⟨k, (heq k).symm⟩
        · exact ⟨k, heq k⟩
      rwa [hAB]
    · push Not at heq
      have hex_nat : ∃ m : ℕ, ∃ hm : m < w,
          B.orderEmbOfFin hB ⟨m, hm⟩ ≠ A.orderEmbOfFin hA ⟨m, hm⟩ := by
        rcases heq with ⟨k, hk⟩
        exact ⟨k.1, k.2, hk⟩
      let m₀ := Nat.find hex_nat
      have hm₀_spec := Nat.find_spec hex_nat
      rcases hm₀_spec with ⟨hm₀_lt, hm₀_ne⟩
      let k₀ : Fin w := ⟨m₀, hm₀_lt⟩
      have hlt : B.orderEmbOfFin hB k₀ < A.orderEmbOfFin hA k₀ :=
        lt_of_le_of_ne (hle k₀) hm₀_ne
      have hfirst : ∀ m : Fin w, m < k₀ → B.orderEmbOfFin hB m = A.orderEmbOfFin hA m := by
        intro m hm
        by_contra hne
        have : m₀ ≤ m.1 := Nat.find_min' hex_nat ⟨m.2, hne⟩
        exact not_lt.mpr this hm
      obtain ⟨hx_not_A, hA'_card, hA'_emb⟩ :=
        orderEmbOfFin_replace_at_first_lt hA hB k₀ hfirst hlt
      let x := B.orderEmbOfFin hB k₀
      let y := A.orderEmbOfFin hA k₀
      let A' : Finset ℕ := insert x (A.erase y)
      have hyA : y ∈ A := Finset.orderEmbOfFin_mem A hA k₀
      have hA'_in_F : A' ∈ F := hsh A hAF x y hlt hyA hx_not_A
      have hsum_lt : ∑ z ∈ A', z < n := by
        have hx_not_erase : x ∉ A.erase y := fun h => hx_not_A (Finset.mem_of_mem_erase h)
        have h1 : ∑ z ∈ A', z = x + ∑ z ∈ A.erase y, z := Finset.sum_insert hx_not_erase
        have h2 : y + ∑ z ∈ A.erase y, z = ∑ z ∈ A, z := Finset.add_sum_erase A id hyA
        omega
      refine ih (∑ z ∈ A', z) hsum_lt rfl hA'_in_F hA'_card hB ?_
      intro k
      rw [hA'_emb k]
      by_cases hk : k = k₀
      · simp [hk]
      · simp [hk, hle k]

/-- Helper: cardinality of `{m : Fin n | m.1 < k}` equals `k` when `k ≤ n`. -/
lemma card_fin_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun m : Fin n => m.1 < k)).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
  · intro m hm; exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  · intro _ _ _ _ h; exact Fin.ext h
  · intro m hm
    have hmlt : m < k := Finset.mem_range.mp hm
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩

/-- **Frankl-type Shifted Witness Lemma:**
In any shifted `w`-uniform family `F` with no `r` pairwise disjoint sets (`2 ≤ r`),
every set `A ∈ F` satisfies `|A ∩ range(r * k - 1)| ≥ k` for some `1 ≤ k ≤ w`. -/
lemma shifted_noDisjoint_witness
    {F : Finset (Finset ℕ)} {w r : ℕ}
    (hsh : IsShifted F) (hunif : IsUniform F w) (hnodisj : NoDisjoint F r) (hr : 2 ≤ r)
    {A : Finset ℕ} (hAF : A ∈ F) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ w ∧ k ≤ (A ∩ Finset.range (r * k - 1)).card := by
  by_contra hno
  push Not at hno
  have hA_card : A.card = w := hunif A hAF
  have hAi_ge : ∀ i : Fin w, r * (i.1 + 1) - 1 ≤ A.orderEmbOfFin hA_card i := by
    intro i
    by_contra hlt
    push Not at hlt
    have hk1 : 1 ≤ i.1 + 1 := by omega
    have hkw : i.1 + 1 ≤ w := i.isLt
    have hcard_lt : (A ∩ Finset.range (r * (i.1 + 1) - 1)).card < i.1 + 1 :=
      hno (i.1 + 1) hk1 hkw
    let sub := (Finset.univ.filter (fun m : Fin w => m.1 < i.1 + 1)).image (A.orderEmbOfFin hA_card)
    have hsub_in : sub ⊆ A ∩ Finset.range (r * (i.1 + 1) - 1) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
      have hm_le : m ≤ i := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hm).2)
      refine Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem A hA_card m, ?_⟩
      rw [Finset.mem_range]
      exact lt_of_le_of_lt ((A.orderEmbOfFin hA_card).monotone hm_le) hlt
    have hsub_card : sub.card = i.1 + 1 := by
      rw [Finset.card_image_of_injective _ (A.orderEmbOfFin hA_card).injective,
          card_fin_filter_lt i.isLt]
    have := Finset.card_le_card hsub_in
    omega
  let N := r * w + w
  let C := Finset.range N \ A
  have hC_card_ge : (r - 1) * w ≤ C.card := by
    have h1 : N ≤ C.card + A.card := by
      have : Finset.range N ⊆ C ∪ A := by
        intro z hz
        by_cases hzA : z ∈ A
        · exact Finset.mem_union_right _ hzA
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzA⟩)
      calc N = (Finset.range N).card := (Finset.card_range N).symm
        _ ≤ (C ∪ A).card := Finset.card_le_card this
        _ ≤ C.card + A.card := Finset.card_union_le C A
    rw [hA_card] at h1
    have : (r - 1) * w + w = r * w := by
      calc (r - 1) * w + w = ((r - 1) + 1) * w := by ring
        _ = r * w := by rw [Nat.sub_add_cancel (by omega)]
    omega
  let cEmb : Fin C.card ↪o ℕ := C.orderEmbOfFin rfl
  have hidx_lt : ∀ (i : Fin w) (j : Fin (r - 1)), i.1 * (r - 1) + j.1 < C.card := by
    intro i j
    have h1 : i.1 * (r - 1) + j.1 < (i.1 + 1) * (r - 1) := by
      have : (i.1 + 1) * (r - 1) = i.1 * (r - 1) + (r - 1) := by ring
      omega
    have h2 : (i.1 + 1) * (r - 1) ≤ w * (r - 1) := Nat.mul_le_mul_right (r - 1) i.isLt
    have h3 : w * (r - 1) = (r - 1) * w := Nat.mul_comm _ _
    omega
  let B : Fin (r - 1) → Finset ℕ := fun j =>
    Finset.univ.image (fun i : Fin w => cEmb ⟨i.1 * (r - 1) + j.1, hidx_lt i j⟩)
  have hB_strict : ∀ j : Fin (r - 1),
      StrictMono (fun i : Fin w => cEmb ⟨i.1 * (r - 1) + j.1, hidx_lt i j⟩) := by
    intro j i₁ i₂ hi
    apply cEmb.strictMono
    show i₁.1 * (r - 1) + j.1 < i₂.1 * (r - 1) + j.1
    have : i₁.1 * (r - 1) < i₂.1 * (r - 1) := Nat.mul_lt_mul_of_pos_right hi (by omega)
    omega
  have hB_card : ∀ j : Fin (r - 1), (B j).card = w := by
    intro j
    rw [Finset.card_image_of_injective _ (hB_strict j).injective, Finset.card_univ, Fintype.card_fin]
  have hB_mem : ∀ j : Fin (r - 1), B j ∈ F := by
    intro j
    let fEmb : Fin w ↪o ℕ := OrderEmbedding.ofStrictMono
      (fun i : Fin w => cEmb ⟨i.1 * (r - 1) + j.1, hidx_lt i j⟩) (hB_strict j)
    have hB_emb : (fEmb : Fin w → ℕ) = (B j).orderEmbOfFin (hB_card j) :=
      Finset.orderEmbOfFin_unique (hB_card j)
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) fEmb.strictMono
    refine shifted_mem_of_le hsh (∑ z ∈ A, z) rfl hAF hA_card (hB_card j) ?_
    intro i
    rw [← congrFun hB_emb i]
    show cEmb ⟨i.1 * (r - 1) + j.1, hidx_lt i j⟩ ≤ A.orderEmbOfFin hA_card i
    by_contra hgt
    push Not at hgt
    let idx := i.1 * (r - 1) + j.1
    let a := A.orderEmbOfFin hA_card i
    let low := Finset.range (min a N) \ A
    have hlow_sub : low ⊆ (Finset.univ.filter (fun m : Fin C.card => m.1 < idx)).image cEmb := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hz_rng, hz_notA⟩
      have hz_lt : z < min a N := Finset.mem_range.mp hz_rng
      have hzC : z ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hz_lt (min_le_right _ _)), hz_notA⟩
      have hmem_range : z ∈ Set.range cEmb := by
        rw [Finset.range_orderEmbOfFin C rfl]; exact hzC
      rcases hmem_range with ⟨m, rfl⟩
      have hm_lt : m < ⟨idx, hidx_lt i j⟩ :=
        cEmb.strictMono.lt_iff_lt.mp (lt_trans (lt_of_lt_of_le hz_lt (min_le_left _ _)) hgt)
      exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
    have hlow_card_le : low.card ≤ idx := by
      calc low.card
          ≤ ((Finset.univ.filter (fun m : Fin C.card => m.1 < idx)).image cEmb).card :=
            Finset.card_le_card hlow_sub
        _ = (Finset.univ.filter (fun m : Fin C.card => m.1 < idx)).card :=
            Finset.card_image_of_injective _ cEmb.injective
        _ = idx := card_fin_filter_lt (le_of_lt (hidx_lt i j))
    have hlow_card_ge : (i.1 + 1) * (r - 1) ≤ low.card := by
      by_cases haN : a ≤ N
      · have hinter_le : (Finset.range a ∩ A).card ≤ i.1 := by
          have hsub_i : Finset.range a ∩ A ⊆
              (Finset.univ.filter (fun m : Fin w => m.1 < i.1)).image (A.orderEmbOfFin hA_card) := by
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hz_rng, hzA⟩
            have hmem_range : z ∈ Set.range (A.orderEmbOfFin hA_card) := by
              rw [Finset.range_orderEmbOfFin A hA_card]; exact hzA
            rcases hmem_range with ⟨m, rfl⟩
            have hm_lt : m < i := (A.orderEmbOfFin hA_card).strictMono.lt_iff_lt.mp (Finset.mem_range.mp hz_rng)
            exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
          calc (Finset.range a ∩ A).card
              ≤ ((Finset.univ.filter (fun m : Fin w => m.1 < i.1)).image (A.orderEmbOfFin hA_card)).card :=
                Finset.card_le_card hsub_i
            _ = (Finset.univ.filter (fun m : Fin w => m.1 < i.1)).card :=
                Finset.card_image_of_injective _ (A.orderEmbOfFin hA_card).injective
            _ = i.1 := card_fin_filter_lt (le_of_lt i.isLt)
        have hpart : (Finset.range a \ A).card + (Finset.range a ∩ A).card = a := by
          rw [Finset.card_sdiff_add_card_inter, Finset.card_range]
        have ha_ge : r * (i.1 + 1) - 1 ≤ a := hAi_ge i
        have hmul_eq : (i.1 + 1) * (r - 1) + (i.1 + 1) = r * (i.1 + 1) := by
          calc (i.1 + 1) * (r - 1) + (i.1 + 1) = (i.1 + 1) * ((r - 1) + 1) := by ring
            _ = (i.1 + 1) * r := by rw [Nat.sub_add_cancel (by omega)]
            _ = r * (i.1 + 1) := Nat.mul_comm _ _
        change (i.1 + 1) * (r - 1) ≤ (Finset.range (min a N) \ A).card
        rw [min_eq_left haN]
        omega
      · have hNa : N ≤ a := le_of_not_ge haN
        change (i.1 + 1) * (r - 1) ≤ (Finset.range (min a N) \ A).card
        rw [min_eq_right hNa]
        have h1 : (i.1 + 1) * (r - 1) ≤ (r - 1) * w := by
          rw [Nat.mul_comm (r - 1) w]
          exact Nat.mul_le_mul_right (r - 1) i.isLt
        exact h1.trans hC_card_ge
    have hidx_lt_bound : idx < (i.1 + 1) * (r - 1) := by
      have : (i.1 + 1) * (r - 1) = i.1 * (r - 1) + (r - 1) := by ring
      omega
    omega
  apply hnodisj
  let g : Fin r → Finset ℕ := fun k => if hk : k.1 = 0 then A else B ⟨k.1 - 1, by omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro k
    dsimp [g]
    split_ifs with hk
    · exact hAF
    · exact hB_mem _
  · intro k₁ k₂ hne
    dsimp [g]
    split_ifs with h1 h2
    · exact (hne (Fin.ext (by omega))).elim
    · rw [Finset.disjoint_left]
      intro z hzA hzB
      rcases Finset.mem_image.mp hzB with ⟨i, _, rfl⟩
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem C rfl _)).2 hzA
    · rw [Finset.disjoint_left]
      intro z hzB hzA
      rcases Finset.mem_image.mp hzB with ⟨i, _, rfl⟩
      exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem C rfl _)).2 hzA
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨i₂, _, hEq⟩
      have hidxEq : i₂.1 * (r - 1) + (k₂.1 - 1) = i₁.1 * (r - 1) + (k₁.1 - 1) :=
        Fin.mk.inj (cEmb.injective hEq)
      have hmod1 : (i₁.1 * (r - 1) + (k₁.1 - 1)) % (r - 1) = k₁.1 - 1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (i₂.1 * (r - 1) + (k₂.1 - 1)) % (r - 1) = k₂.1 - 1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hkeq : k₂.1 - 1 = k₁.1 - 1 := by rw [← hmod2, hidxEq, hmod1]
      exact hne (Fin.ext (by omega))

/-- Binomial bound: `((r * k - 1).choose k : ℝ) ≤ (Real.exp 1 * r) ^ k`. -/
lemma choose_rk_sub_one_le (r k : ℕ) :
    (((r * k - 1).choose k : ℕ) : ℝ) ≤ (Real.exp 1 * (r : ℝ)) ^ k := by
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnat : (r * k - 1).choose k * k.factorial ≤ (r * k) ^ k := by
    calc (r * k - 1).choose k * k.factorial
        = (r * k - 1).descFactorial k := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (r * k - 1) ^ k := Nat.descFactorial_le_pow (r * k - 1) k
      _ ≤ (r * k) ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) k
  have hexp_bound : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
      Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rwa [h2] at h1
  have hcast : (((r * k - 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) ≤ ((r : ℝ) * (k : ℝ)) ^ k := by
    exact_mod_cast hnat
  have hdiv : (((r * k - 1).choose k : ℕ) : ℝ) ≤ ((r : ℝ) * (k : ℝ)) ^ k / (k.factorial : ℝ) := by
    rwa [le_div_iff₀ hfact_pos]
  calc (((r * k - 1).choose k : ℕ) : ℝ)
      ≤ ((r : ℝ) * (k : ℝ)) ^ k / (k.factorial : ℝ) := hdiv
    _ = (r : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
    _ ≤ (r : ℝ) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left hexp_bound (pow_nonneg (Nat.cast_nonneg r) k)
    _ = (Real.exp 1 * (r : ℝ)) ^ k := by rw [mul_pow, mul_comm]

/-- Helper: `∑ k ∈ Finset.Icc 1 w, (2 : ℝ)⁻¹ ^ k < 1` for every `w : ℕ`. -/
lemma sum_inv_two_pow_lt_one (w : ℕ) :
    ∑ k ∈ Finset.Icc 1 w, ((2 : ℝ)⁻¹) ^ k < 1 := by
  have hexact : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((2 : ℝ)⁻¹) ^ k = 1 - ((2 : ℝ)⁻¹) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ d ihd =>
      have hI : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ihd, pow_succ]
      ring
  rw [hexact w]
  have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ w := by positivity
  linarith

/-- **Theorem 2 (Universal Shifted Upper Bound):**
Every shifted (left-compressed) `w`-uniform family `F` with no `r` pairwise disjoint sets (`r ≥ 2`)
fails to be `κ`-spread for all `κ ≥ 2 * e * r` (purely `O(r)`, independent of `w`). -/
theorem shifted_noDisjoint_not_spread_2er
    {F : Finset (Finset ℕ)} {μ : Finset ℕ → ℝ} {w r : ℕ} {κ : ℝ}
    (hr : 2 ≤ r)
    (hsh : IsShifted F) (hunif : IsUniform F w) (hnodisj : NoDisjoint F r)
    (hκ : 2 * Real.exp 1 * (r : ℝ) ≤ κ) :
    ¬ IsSpreadDist F μ κ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  let C : Finset (Finset ℕ) :=
    (Finset.Icc 1 w).biUnion (fun k => (Finset.range (r * k - 1)).powersetCard k)
  refine not_isSpreadDist_of_dual_cover (C := C) (y := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨k, hk, hSk⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
    exact Finset.card_pos.mp (by omega)
  · intro _ _; norm_num
  · intro A hAF
    obtain ⟨k, hk1, hkw, hcard⟩ := shifted_noDisjoint_witness hsh hunif hnodisj hr hAF
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
    have hS_in_C : S ∈ C := by
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkw⟩, ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨hS_sub.trans Finset.inter_subset_right, hS_card⟩
    have hS_filt : S ∈ C.filter (fun S => S ⊆ A) :=
      Finset.mem_filter.mpr ⟨hS_in_C, hS_sub.trans Finset.inter_subset_left⟩
    have h1 := Finset.single_le_sum (f := fun _ : Finset ℕ => (1 : ℝ)) (fun _ _ => by norm_num) hS_filt
    simpa using h1
  · simp only [one_mul]
    calc ∑ S ∈ C, κ⁻¹ ^ S.card
        ≤ ∑ k ∈ Finset.Icc 1 w, ∑ S ∈ (Finset.range (r * k - 1)).powersetCard k, κ⁻¹ ^ S.card :=
          sum_biUnion_le_sum _ _ (fun S : Finset ℕ => κ⁻¹ ^ S.card)
            (fun S => pow_nonneg (inv_nonneg.mpr hκ_pos.le) S.card)
      _ = ∑ k ∈ Finset.Icc 1 w, (((r * k - 1).choose k : ℕ) : ℝ) * κ⁻¹ ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcongr : ∀ S ∈ (Finset.range (r * k - 1)).powersetCard k, κ⁻¹ ^ S.card = κ⁻¹ ^ k := by
            intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 w, ((2 : ℝ)⁻¹) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hch := choose_rk_sub_one_le r k
          have hratio : Real.exp 1 * (r : ℝ) * κ⁻¹ ≤ (2 : ℝ)⁻¹ := by
            rw [mul_inv_le_iff₀ hκ_pos]
            linarith
          calc (((r * k - 1).choose k : ℕ) : ℝ) * κ⁻¹ ^ k
              ≤ (Real.exp 1 * (r : ℝ)) ^ k * κ⁻¹ ^ k :=
                mul_le_mul_of_nonneg_right hch (pow_nonneg (inv_nonneg.mpr hκ_pos.le) k)
            _ = (Real.exp 1 * (r : ℝ) * κ⁻¹) ^ k := (mul_pow _ _ k).symm
            _ ≤ ((2 : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hratio k
      _ < 1 := sum_inv_two_pow_lt_one w

/-- **Theorem 2 (Sharp `r = 2` Specialization):**
Every shifted `w`-uniform intersecting family fails to be `κ`-spread for all `κ ≥ 5`. -/
theorem shifted_intersecting_not_spread_five
    {F : Finset (Finset ℕ)} {μ : Finset ℕ → ℝ} {w : ℕ} {κ : ℝ}
    (hsh : IsShifted F) (hunif : IsUniform F w) (hint : IsIntersecting F)
    (hκ : (5 : ℝ) ≤ κ) :
    ¬ IsSpreadDist F μ κ := by
  have hnodisj : NoDisjoint F 2 := (isIntersecting_iff_noDisjoint_two F).mp hint
  have hκ_pos : 0 < κ := by linarith
  let C : Finset (Finset ℕ) :=
    (Finset.Icc 1 w).biUnion (fun k => (Finset.range (2 * k - 1)).powersetCard k)
  refine not_isSpreadDist_of_dual_cover (C := C) (y := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨k, hk, hSk⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
    exact Finset.card_pos.mp (by omega)
  · intro _ _; norm_num
  · intro A hAF
    obtain ⟨k, hk1, hkw, hcard⟩ := shifted_noDisjoint_witness hsh hunif hnodisj le_rfl hAF
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
    have hS_in_C : S ∈ C := by
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkw⟩, ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨hS_sub.trans Finset.inter_subset_right, hS_card⟩
    have hS_filt : S ∈ C.filter (fun S => S ⊆ A) :=
      Finset.mem_filter.mpr ⟨hS_in_C, hS_sub.trans Finset.inter_subset_left⟩
    have h1 := Finset.single_le_sum (f := fun _ : Finset ℕ => (1 : ℝ)) (fun _ _ => by norm_num) hS_filt
    simpa using h1
  · simp only [one_mul]
    have hch2 : ∀ k : ℕ, 2 ≤ k → (2 * k - 1).choose k ≤ 4 ^ (k - 1) := by
      intro k hk
      have hsym : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
        have := Nat.choose_symm (n := 2 * k - 1) (k := k) (by omega)
        have hsub : 2 * k - 1 - k = k - 1 := by omega
        rwa [hsub] at this
      have hpair : (2 * k - 1).choose (k - 1) + (2 * k - 1).choose k ≤ 2 ^ (2 * k - 1) := by
        rw [← Nat.sum_range_choose (2 * k - 1)]
        have hne : k - 1 ≠ k := by omega
        have hsub : ({k - 1, k} : Finset ℕ) ⊆ Finset.range (2 * k - 1 + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        calc (2 * k - 1).choose (k - 1) + (2 * k - 1).choose k
            = ∑ i ∈ ({k - 1, k} : Finset ℕ), (2 * k - 1).choose i := by
              rw [Finset.sum_pair hne]
          _ ≤ ∑ i ∈ Finset.range (2 * k - 1 + 1), (2 * k - 1).choose i :=
              Finset.sum_le_sum_of_subset hsub
      have hpow : 2 ^ (2 * k - 1) = 2 * 4 ^ (k - 1) := by
        have h1 : 2 * k - 1 = 1 + 2 * (k - 1) := by omega
        rw [h1, pow_add, pow_one, pow_mul]
        norm_num
      omega
    have hinv5 : κ⁻¹ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hκ
    have hsum_le : ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * κ⁻¹ ^ k ≤
        ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * ((5 : ℝ)⁻¹) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hκ_pos.le) hinv5 k) (Nat.cast_nonneg _)
    have hgeom : ∀ n : ℕ,
        ∑ k ∈ Finset.Icc 1 n, (((2 * k - 1).choose k : ℕ) : ℝ) * ((5 : ℝ)⁻¹) ^ k < 1 := by
      intro n
      cases n with
      | zero => simp
      | succ m =>
        have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have htail : ∑ k ∈ Finset.Icc 2 (m + 1), (((2 * k - 1).choose k : ℕ) : ℝ) * ((5 : ℝ)⁻¹) ^ k ≤
            ∑ k ∈ Finset.Icc 2 (m + 1), (4 : ℝ) ^ (k - 1) * ((5 : ℝ)⁻¹) ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch2 k hk2) (by positivity)
        have htail_exact : ∀ d : ℕ,
            ∑ k ∈ Finset.Icc 2 (d + 1), (4 : ℝ) ^ (k - 1) * ((5 : ℝ)⁻¹) ^ k =
              (4 : ℝ) / 5 - (4 : ℝ) ^ d / (5 : ℝ) ^ d * ((4 : ℝ) / 5) := by
          intro d
          induction d with
          | zero => simp
          | succ j ihj =>
            have hI : Finset.Icc 2 (j + 2) = insert (j + 2) (Finset.Icc 2 (j + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ihj]
            have hsub : j + 2 - 1 = j + 1 := by omega
            rw [hsub, pow_succ, pow_succ, pow_succ, inv_pow]
            ring
        have h1 : (((2 * 1 - 1).choose 1 : ℕ) : ℝ) * ((5 : ℝ)⁻¹) ^ 1 = (1 : ℝ) / 5 := by norm_num
        rw [h1]
        have hpos : (0 : ℝ) < (4 : ℝ) ^ m / (5 : ℝ) ^ m * ((4 : ℝ) / 5) := by positivity
        linarith [htail, htail_exact m]
    calc ∑ S ∈ C, κ⁻¹ ^ S.card
        ≤ ∑ k ∈ Finset.Icc 1 w, ∑ S ∈ (Finset.range (2 * k - 1)).powersetCard k, κ⁻¹ ^ S.card :=
          sum_biUnion_le_sum _ _ (fun S : Finset ℕ => κ⁻¹ ^ S.card)
            (fun S => pow_nonneg (inv_nonneg.mpr hκ_pos.le) S.card)
      _ = ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * κ⁻¹ ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcongr : ∀ S ∈ (Finset.range (2 * k - 1)).powersetCard k, κ⁻¹ ^ S.card = κ⁻¹ ^ k := by
            intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * ((5 : ℝ)⁻¹) ^ k := hsum_le
      _ < 1 := hgeom w

/-! ### Sharp `9/2 = 4.5` Upper Bound for Shifted Intersecting Families -/

/-- Falling factorial on `ℝ`, used for the Chu–Vandermonde convolution of central binomials. -/
def fallR (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => fallR x k * (x - (k : ℝ))

lemma fallR_add (x y : ℝ) : ∀ n : ℕ,
    fallR (x + y) n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * fallR x k * fallR y (n - k) := by
  intro n
  induction n with
  | zero => simp [fallR]
  | succ n ih =>
    rw [fallR, ih, Finset.sum_mul]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * fallR x k * fallR y (n - k) * (x + y - (n : ℝ)) =
        (n.choose k : ℝ) * fallR x (k + 1) * fallR y (n - k) +
        (n.choose k : ℝ) * fallR x k * fallR y (n + 1 - k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, fallR, fallR]
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    -- Reindex the first sum by `k ↦ k + 1` and combine with the second sum via Pascal's rule
    have h1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * fallR x (k + 1) * fallR y (n - k) =
        ∑ j ∈ Finset.Icc 1 (n + 1), (n.choose (j - 1) : ℝ) * fallR x j * fallR y (n + 1 - j) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc]
        have := Finset.mem_range.mp hk
        omega
      · intro _ _ _ _ h; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; simp
    have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * fallR x k * fallR y (n + 1 - k) =
        fallR y (n + 1) +
        ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * fallR x j * fallR y (n + 1 - j) := by
      rw [Finset.range_eq_Ico]
      have hI : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hI, Finset.sum_insert (by simp)]
      simp [fallR]
    have h1_split :
        ∑ j ∈ Finset.Icc 1 (n + 1), (n.choose (j - 1) : ℝ) * fallR x j * fallR y (n + 1 - j) =
        (∑ j ∈ Finset.Icc 1 n, (n.choose (j - 1) : ℝ) * fallR x j * fallR y (n + 1 - j)) +
        fallR x (n + 1) := by
      have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      simp [fallR, add_comm]
    have hrhs_split :
        ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) * fallR x k * fallR y (n + 1 - k) =
        fallR y (n + 1) +
        (∑ j ∈ Finset.Icc 1 n, ((n + 1).choose j : ℝ) * fallR x j * fallR y (n + 1 - j)) +
        fallR x (n + 1) := by
      have hI1 : Finset.range (n + 2) = insert (n + 1) (Finset.range (n + 1)) := by
        rw [Finset.range_add_one]
      have hI2 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp)]
      simp [fallR]
      ring
    rw [h1, h1_split, h2, hrhs_split]
    have hmid :
        (∑ j ∈ Finset.Icc 1 n, (n.choose (j - 1) : ℝ) * fallR x j * fallR y (n + 1 - j)) +
        (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * fallR x j * fallR y (n + 1 - j)) =
        ∑ j ∈ Finset.Icc 1 n, ((n + 1).choose j : ℝ) * fallR x j * fallR y (n + 1 - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
      ring
    linarith

lemma fallR_neg_one (k : ℕ) : fallR (-1 : ℝ) k = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp [fallR]
  | succ k ih =>
    rw [fallR, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma succ_mul_central_choose (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at this
    exact this.symm
  have h2 : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose (k + 1) := by
    have hp : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
      Nat.choose_succ_succ (2 * k + 1) k
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k, hp, hsym]
    omega
  have hmul : (2 * k + 1) * (2 * k).choose k = (2 * k + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) k
  rw [h2]
  linarith

lemma fallR_neg_half (k : ℕ) :
    fallR (-(1 : ℝ) / 2) k =
      (-1 : ℝ) ^ k * (((2 * k).choose k : ℕ) : ℝ) * (k.factorial : ℝ) / (4 : ℝ) ^ k := by
  induction k with
  | zero => simp [fallR]
  | succ k ih =>
    rw [fallR, ih]
    have hrec : ((k + 1 : ℕ) : ℝ) * (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (((2 * k).choose k : ℕ) : ℝ) := by
      exact_mod_cast succ_mul_central_choose k
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
    have h4ne : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h4ne]
    nlinarith [hrec]

/-- Discrete arcsine convolution identity: `∑_{k=0}^n C(2k, k) C(2(n-k), n-k) = 4^n`. -/
lemma sum_central_choose_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ) = (4 : ℝ) ^ n := by
  have h := fallR_add (-(1 : ℝ) / 2) (-(1 : ℝ) / 2) n
  have hsum_half : -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = (-1 : ℝ) := by norm_num
  rw [hsum_half, fallR_neg_one] at h
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * fallR (-(1 : ℝ) / 2) k * fallR (-(1 : ℝ) / 2) (n - k) =
      ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (4 : ℝ) ^ n) *
        ((((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [fallR_neg_half, fallR_neg_half]
    have hpow_neg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hpow_4 : (4 : ℝ) ^ k * (4 : ℝ) ^ (n - k) = (4 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hfact : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have h4nk : (4 : ℝ) ^ (n - k) ≠ 0 := by positivity
    have h4n : (4 : ℝ) ^ n ≠ 0 := by positivity
    calc (n.choose k : ℝ) *
          ((-1 : ℝ) ^ k * (((2 * k).choose k : ℕ) : ℝ) * (k.factorial : ℝ) / (4 : ℝ) ^ k) *
          ((-1 : ℝ) ^ (n - k) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ) * ((n - k).factorial : ℝ) / (4 : ℝ) ^ (n - k))
        = (((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k)) *
            ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) /
            ((4 : ℝ) ^ k * (4 : ℝ) ^ (n - k))) *
            ((((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ)) := by
          field_simp [h4k, h4nk]
      _ = ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (4 : ℝ) ^ n) *
            ((((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ)) := by
          rw [hpow_neg, hfact, hpow_4]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h
  have hc_ne : (-1 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero n (by norm_num)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4n_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hmul : ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * (4 : ℝ) ^ n =
      ((-1 : ℝ) ^ n * (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ) := by
    calc ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * (4 : ℝ) ^ n
        = (((-1 : ℝ) ^ n * (n.factorial : ℝ) / (4 : ℝ) ^ n) *
            ∑ k ∈ Finset.range (n + 1),
              (((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ)) * (4 : ℝ) ^ n := by
          rw [← h]
      _ = ((-1 : ℝ) ^ n * (n.factorial : ℝ)) *
            ∑ k ∈ Finset.range (n + 1),
              (((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ) := by
          field_simp [h4n_ne]
  exact (mul_left_cancel₀ hc_ne hmul).symm

/-- **Theorem 2 (Sharp `r = 2` Dual-Series Threshold):**
No shifted `w`-uniform intersecting family can be `(9 / 2)`-spread (`4.5`-spread).
Here `9 / 2` is the exact root of the infinite shifted dual series
`∑_{k ≥ 1} C(2k - 1, k) κ^{-k} = (1/2) * (1 / √(1 - 4/κ) - 1) = 1`. -/
theorem shifted_intersecting_not_spread_nine_halves
    {F : Finset (Finset ℕ)} {μ : Finset ℕ → ℝ} {w : ℕ} {κ : ℝ}
    (hsh : IsShifted F) (hunif : IsUniform F w) (hint : IsIntersecting F)
    (hκ : (9 : ℝ) / 2 ≤ κ) :
    ¬ IsSpreadDist F μ κ := by
  have hκ_pos : 0 < κ := by linarith
  have hnodisj : NoDisjoint F 2 := (isIntersecting_iff_noDisjoint_two F).mp hint
  let C : Finset (Finset ℕ) :=
    (Finset.Icc 1 w).biUnion fun k => (Finset.range (2 * k - 1)).powersetCard k
  refine not_isSpreadDist_of_dual_cover (C := C) (y := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨k, hk, hSk⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
    exact Finset.card_pos.mp (by omega)
  · intro _ _; norm_num
  · intro A hAF
    obtain ⟨k, hk1, hkw, hcard⟩ := shifted_noDisjoint_witness hsh hunif hnodisj le_rfl hAF
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
    have hS_in_C : S ∈ C := by
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkw⟩, ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨hS_sub.trans Finset.inter_subset_right, hS_card⟩
    have hS_filt : S ∈ C.filter (fun S => S ⊆ A) :=
      Finset.mem_filter.mpr ⟨hS_in_C, hS_sub.trans Finset.inter_subset_left⟩
    have h1 := Finset.single_le_sum (f := fun _ : Finset ℕ => (1 : ℝ)) (fun _ _ => by norm_num) hS_filt
    simpa using h1
  · simp only [one_mul]
    have hinv : κ⁻¹ ≤ (2 : ℝ) / 9 := by
      have : ((9 : ℝ) / 2)⁻¹ = (2 : ℝ) / 9 := by norm_num
      rw [← this]
      exact inv_anti₀ (by norm_num) hκ
    have hsum_le : ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * κ⁻¹ ^ k ≤
        ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * ((2 : ℝ) / 9) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hκ_pos.le) hinv k) (Nat.cast_nonneg _)
    -- Bound S = ∑_{k=0}^w C(2k, k) (2/9)^k < 3 via S^2 < ∑_{n=0}^{2w} (8/9)^n < 9
    let f : ℕ → ℝ := fun k => (((2 * k).choose k : ℕ) : ℝ) * ((2 : ℝ) / 9) ^ k
    have hf_nonneg : ∀ k, 0 ≤ f k := fun k => by positivity
    let S : ℝ := ∑ k ∈ Finset.range (w + 1), f k
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ => hf_nonneg k
    have hS_sq_le : S * S ≤ ∑ n ∈ Finset.range (2 * w + 1), ((8 : ℝ) / 9) ^ n := by
      have hprod : S * S =
          ∑ p ∈ (Finset.range (w + 1)) ×ˢ (Finset.range (w + 1)), f p.1 * f p.2 := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      let T : Finset (ℕ × ℕ) :=
        (Finset.range (2 * w + 1)).biUnion fun n =>
          (Finset.range (n + 1)).image fun k => (k, n - k)
      have hsub_T : (Finset.range (w + 1)) ×ˢ (Finset.range (w + 1)) ⊆ T := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_range] at h1 h2
        rw [Finset.mem_biUnion]
        refine ⟨p.1 + p.2, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩⟩
        ext <;> simp
      have hsum_T : ∑ p ∈ T, f p.1 * f p.2 = ∑ n ∈ Finset.range (2 * w + 1), ((8 : ℝ) / 9) ^ n := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_image]
          · have hterm : ∀ k ∈ Finset.range (n + 1),
                f k * f (n - k) =
                ((((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ)) *
                  ((2 : ℝ) / 9) ^ n := by
              intro k hk
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              dsimp [f]
              have hpow : ((2 : ℝ) / 9) ^ k * ((2 : ℝ) / 9) ^ (n - k) = ((2 : ℝ) / 9) ^ n := by
                rw [← pow_add, Nat.add_sub_cancel' hkn]
              calc (((2 * k).choose k : ℕ) : ℝ) * ((2 : ℝ) / 9) ^ k *
                    ((((2 * (n - k)).choose (n - k) : ℕ) : ℝ) * ((2 : ℝ) / 9) ^ (n - k))
                  = ((((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ)) *
                      (((2 : ℝ) / 9) ^ k * ((2 : ℝ) / 9) ^ (n - k)) := by ring
                _ = ((((2 * k).choose k : ℕ) : ℝ) * (((2 * (n - k)).choose (n - k) : ℕ) : ℝ)) *
                      ((2 : ℝ) / 9) ^ n := by rw [hpow]
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_central_choose_mul, ← mul_pow]
            norm_num
          · intro a _ b _ h; exact (Prod.mk.inj h).1
        · intro n₁ _ n₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨k₁, hk₁, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨k₂, hk₂, hEq⟩
          have h1 : k₁ ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
          have h2 : k₂ ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
          have hfst := (Prod.mk.inj hEq).1
          have hsnd := (Prod.mk.inj hEq).2
          omega
      rw [hprod, ← hsum_T]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_T fun p _ _ => mul_nonneg (hf_nonneg p.1) (hf_nonneg p.2)
    have hgeom9 : ∀ m : ℕ, ∑ n ∈ Finset.range m, ((8 : ℝ) / 9) ^ n = 9 * (1 - ((8 : ℝ) / 9) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, pow_succ]
        ring
    have hS_sq_lt : S * S < 9 := by
      have hpos : (0 : ℝ) < ((8 : ℝ) / 9) ^ (2 * w + 1) := by positivity
      linarith [hS_sq_le, hgeom9 (2 * w + 1)]
    have hS_lt_3 : S < 3 := by nlinarith
    have hS_split : S = 1 + 2 * ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * ((2 : ℝ) / 9) ^ k := by
      have hI : Finset.range (w + 1) = insert 0 (Finset.Icc 1 w) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      change ∑ k ∈ Finset.range (w + 1), f k = _
      rw [hI, Finset.sum_insert (by simp)]
      have hf0 : f 0 = 1 := by simp [f]
      rw [hf0, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have h2ch : (2 * k).choose k = 2 * (2 * k - 1).choose k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
          have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
          have hsub : 2 * m + 1 - m = m + 1 := by omega
          rw [hsub] at this
          exact this.symm
        have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
        have h2 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ (2 * m + 1) m, hsym]
        change (2 * m + 1).choose (m + 1) + (2 * m + 1).choose (m + 1) = 2 * (2 * m + 1).choose (m + 1)
        ring
      dsimp [f]
      rw [h2ch, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hlt1 : ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * ((2 : ℝ) / 9) ^ k < 1 := by
      linarith
    calc ∑ S ∈ C, κ⁻¹ ^ S.card
        ≤ ∑ k ∈ Finset.Icc 1 w, ∑ S ∈ (Finset.range (2 * k - 1)).powersetCard k, κ⁻¹ ^ S.card :=
          sum_biUnion_le_sum _ _ (fun S : Finset ℕ => κ⁻¹ ^ S.card)
            (fun S => pow_nonneg (inv_nonneg.mpr hκ_pos.le) S.card)
      _ = ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * κ⁻¹ ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcongr : ∀ S ∈ (Finset.range (2 * k - 1)).powersetCard k, κ⁻¹ ^ S.card = κ⁻¹ ^ k := by
            intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 w, (((2 * k - 1).choose k : ℕ) : ℝ) * ((2 : ℝ) / 9) ^ k := hsum_le
      _ < 1 := hlt1

end SunflowerSpread
