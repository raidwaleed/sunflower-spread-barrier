module

public import SunflowerSpread.Basic

@[expose] public section

open scoped BigOperators

namespace SunflowerSpread

/-- **Bonus 1: Exact `w = 3, r = 2` Lower Bound (`κ_disj(3, 2) ≥ 2` via `RP^2` Triangulation):**
The 6-vertex, 10-triangle triangulation of `RP^2` (antipodal icosahedron quotient) is
3-uniform, strictly intersecting, and uniformly 2-spread. -/
def rp2Family : Finset (Finset (Fin 6)) :=
  { {5, 0, 1}, {5, 1, 2}, {5, 2, 3}, {5, 3, 4}, {5, 4, 0},
    {0, 1, 3}, {1, 2, 4}, {2, 3, 0}, {3, 4, 1}, {4, 0, 2} }

theorem rp2Family_uniform : IsUniform rp2Family 3 := by
  unfold IsUniform
  decide

theorem rp2Family_intersecting : IsIntersecting rp2Family := by
  unfold IsIntersecting
  decide

theorem rp2Family_card : rp2Family.card = 10 := by
  decide

theorem rp2Family_uniformSpread_two : IsUniformSpread rp2Family 2 := by
  refine ⟨by decide, by norm_num, ?_⟩
  intro S hS
  have hnat : ∀ T : Finset (Fin 6), T.Nonempty →
      2 ^ T.card * (rp2Family.filter (fun A => T ⊆ A)).card ≤ rp2Family.card := by
    decide
  have h1 : ((2 ^ S.card * (rp2Family.filter (fun A => S ⊆ A)).card : ℕ) : ℝ) ≤ (rp2Family.card : ℝ) := by
    exact_mod_cast hnat S hS
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ S.card)]
  push_cast at h1
  linarith

/-- **Bonus 2: Monotonicity / `+1`-Padding Lemma:**
Adding one element from a disjoint pool of size `N ≥ κ` to every set in a `w`-uniform
no-`r`-disjoint `κ`-spread family produces a `(w + 1)`-uniform no-`r`-disjoint `κ`-spread family. -/
theorem padding_step_preserves_spread_and_noDisjoint
    {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {μ : Finset α → ℝ} {w r N : ℕ} {κ : ℝ}
    (hunif : IsUniform F w)
    (hnodisj : NoDisjoint F r)
    (hsp : IsSpreadDist F μ κ)
    (hN : κ ≤ (N : ℝ)) :
    let F' : Finset (Finset (α ⊕ Fin N)) :=
      (F ×ˢ (Finset.univ : Finset (Fin N))).image
        (fun p => p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr p.2})
    ∃ μ' : Finset (α ⊕ Fin N) → ℝ,
      IsUniform F' (w + 1) ∧ NoDisjoint F' r ∧ IsSpreadDist F' μ' κ := by
  intro F'
  let embL : α ↪ α ⊕ Fin N := ⟨Sum.inl, Sum.inl_injective⟩
  let embR : Fin N ↪ α ⊕ Fin N := ⟨Sum.inr, Sum.inr_injective⟩
  let mkSet : Finset α × Fin N → Finset (α ⊕ Fin N) := fun p => p.1.map embL ∪ {Sum.inr p.2}
  have hmk_inj : Function.Injective mkSet := by
    rintro ⟨A₁, u₁⟩ ⟨A₂, u₂⟩ hEq
    have hu : u₁ = u₂ := by
      have hmem : Sum.inr u₁ ∈ mkSet (A₂, u₂) := by
        rw [← hEq]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_map.mp h1 with ⟨_, _, hcontra⟩
        exact (Sum.inl_ne_inr hcontra).elim
      · exact Sum.inr.inj (Finset.mem_singleton.mp h2)
    subst hu
    have hA : A₁ = A₂ := by
      ext x
      constructor
      · intro hx
        have hmem : Sum.inl x ∈ mkSet (A₂, u₁) := by
          rw [← hEq]; exact Finset.mem_union_left _ (Finset.mem_map_of_mem embL hx)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨y, hy, hyx⟩
          exact Sum.inl.inj hyx ▸ hy
        · exact (Sum.inl_ne_inr (Finset.mem_singleton.mp h2)).elim
      · intro hx
        have hmem : Sum.inl x ∈ mkSet (A₁, u₁) := by
          rw [hEq]; exact Finset.mem_union_left _ (Finset.mem_map_of_mem embL hx)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨y, hy, hyx⟩
          exact Sum.inl.inj hyx ▸ hy
        · exact (Sum.inl_ne_inr (Finset.mem_singleton.mp h2)).elim
    exact Prod.ext hA rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hsp.kappa_pos hN
  -- Define leftProj and rightProj via Finset.toLeft / Finset.filterMap without external lemma names
  let leftProj : Finset (α ⊕ Fin N) → Finset α :=
    fun B => (B.filterMap (fun s => match s with | Sum.inl x => some x | Sum.inr _ => none))
      (by intro a b c ha hb; cases a <;> cases b <;> simp_all)
  let rightProj : Finset (α ⊕ Fin N) → Finset (Fin N) :=
    fun B => (B.filterMap (fun s => match s with | Sum.inl _ => none | Sum.inr u => some u))
      (by intro a b c ha hb; cases a <;> cases b <;> simp_all)
  have mem_leftProj : ∀ (B : Finset (α ⊕ Fin N)) (x : α), x ∈ leftProj B ↔ Sum.inl x ∈ B := by
    intro B x
    simp only [leftProj, Finset.mem_filterMap]
    constructor
    · rintro ⟨s, hsB, hsx⟩
      cases s with
      | inl y => simp at hsx; rwa [← hsx]
      | inr _ => simp at hsx
    · intro hx
      exact ⟨Sum.inl x, hx, rfl⟩
  have mem_rightProj : ∀ (B : Finset (α ⊕ Fin N)) (u : Fin N), u ∈ rightProj B ↔ Sum.inr u ∈ B := by
    intro B u
    simp only [rightProj, Finset.mem_filterMap]
    constructor
    · rintro ⟨s, hsB, hsu⟩
      cases s with
      | inl _ => simp at hsu
      | inr v => simp at hsu; rwa [← hsu]
    · intro hu
      exact ⟨Sum.inr u, hu, rfl⟩
  have hleft_mk : ∀ (A : Finset α) (u : Fin N), leftProj (mkSet (A, u)) = A := by
    intro A u
    ext x
    rw [mem_leftProj]
    simp [mkSet, embL]
  let μ' : Finset (α ⊕ Fin N) → ℝ := fun B => μ (leftProj B) / (N : ℝ)
  refine ⟨μ', ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨⟨A, u⟩, hAu, rfl⟩
    have hAF : A ∈ F := (Finset.mem_product.mp hAu).1
    have hdisj : Disjoint (A.map embL) ({Sum.inr u} : Finset (α ⊕ Fin N)) := by
      rw [Finset.disjoint_singleton_right]
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨_, _, hcontra⟩
      exact Sum.inl_ne_inr hcontra
    change (A.map embL ∪ {Sum.inr u}).card = w + 1
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton, hunif A hAF]
  · intro ⟨f, hf, hdisj⟩
    apply hnodisj
    refine ⟨fun i => leftProj (f i), ?_, ?_⟩
    · intro i
      rcases Finset.mem_image.mp (hf i) with ⟨⟨A, u⟩, hAu, hEq⟩
      change leftProj (f i) ∈ F
      rw [← hEq]
      have hlm := hleft_mk A u
      change leftProj (mkSet (A, u)) = A at hlm
      rw [hlm]
      exact (Finset.mem_product.mp hAu).1
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [mem_leftProj] at hxi hxj
      exact Finset.disjoint_left.mp (hdisj hij) hxi hxj
  · refine ⟨hsp.kappa_pos, ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨⟨A, u⟩, hAu, rfl⟩
      dsimp [μ']
      change 0 ≤ μ (leftProj (mkSet (A, u))) / (N : ℝ)
      rw [hleft_mk]
      exact div_nonneg (hsp.nonneg A (Finset.mem_product.mp hAu).1) hN_pos.le
    · rw [Finset.sum_image (fun a _ b _ h => hmk_inj h), Finset.sum_product]
      have hterm : ∀ A ∈ F, ∑ u : Fin N, μ' (mkSet (A, u)) = μ A := by
        intro A _
        simp_rw [μ', hleft_mk]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hN_pos.ne']
      rw [Finset.sum_congr rfl hterm, hsp.sum_eq_one]
    · intro S hS
      let S_L : Finset α := leftProj S
      let S_R : Finset (Fin N) := rightProj S
      have hS_card : S.card = S_L.card + S_R.card := by
        have hpart : S = S_L.map embL ∪ S_R.map embR := by
          ext s
          cases s with
          | inl x => simp [S_L, S_R, mem_leftProj, embL, embR]
          | inr u => simp [S_L, S_R, mem_rightProj, embL, embR]
        have hdisj : Disjoint (S_L.map embL) (S_R.map embR) := by
          rw [Finset.disjoint_left]
          intro s h1 h2
          rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, hc⟩
          exact Sum.inl_ne_inr hc.symm
        conv_lhs => rw [hpart]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      have hsub_iff : ∀ (A : Finset α) (u : Fin N),
          S ⊆ mkSet (A, u) ↔ S_L ⊆ A ∧ S_R ⊆ {u} := by
        intro A u
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · intro x hx
            have hxS : Sum.inl x ∈ S := (mem_leftProj S x).mp hx
            have hmem := h hxS
            simp only [mkSet, Finset.mem_union, Finset.mem_map, Finset.mem_singleton, embL] at hmem
            rcases hmem with ⟨y, hy, hyx⟩ | hc
            · exact Sum.inl.inj hyx ▸ hy
            · exact (Sum.inl_ne_inr hc).elim
          · intro v hv
            have hvS : Sum.inr v ∈ S := (mem_rightProj S v).mp hv
            have hmem := h hvS
            simp only [mkSet, Finset.mem_union, Finset.mem_map, Finset.mem_singleton, embL] at hmem
            rcases hmem with ⟨_, _, hc⟩ | hvu
            · exact (Sum.inl_ne_inr hc).elim
            · exact Finset.mem_singleton.mpr (Sum.inr.inj hvu)
        · rintro ⟨hL, hR⟩ s hsS
          cases s with
          | inl x =>
            have hxL : x ∈ S_L := (mem_leftProj S x).mpr hsS
            exact Finset.mem_union_left _ (Finset.mem_map_of_mem embL (hL hxL))
          | inr v =>
            have hvR : v ∈ S_R := (mem_rightProj S v).mpr hsS
            have hvu : v = u := Finset.mem_singleton.mp (hR hvR)
            rw [hvu]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have hsum_eq :
          ∑ B ∈ F'.filter (fun B => S ⊆ B), μ' B =
          (∑ A ∈ F.filter (fun A => S_L ⊆ A), μ A) *
            (((Finset.univ.filter (fun u : Fin N => S_R ⊆ {u})).card : ℝ) / (N : ℝ)) := by
        change ∑ B ∈ ((F ×ˢ (Finset.univ : Finset (Fin N))).image mkSet).filter (fun B => S ⊆ B), μ' B = _
        rw [Finset.filter_image, Finset.sum_image (fun a _ b _ h => hmk_inj h)]
        have hfilt_prod :
            (F ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p => S ⊆ mkSet p) =
              (F.filter (fun A => S_L ⊆ A)) ×ˢ (Finset.univ.filter (fun u : Fin N => S_R ⊆ {u})) := by
          ext ⟨A, u⟩
          simp [hsub_iff, and_assoc]
        rw [hfilt_prod, Finset.sum_product]
        have hinner : ∀ A ∈ F.filter (fun A => S_L ⊆ A),
            ∑ u ∈ Finset.univ.filter (fun u : Fin N => S_R ⊆ {u}), μ' (mkSet (A, u)) =
              μ A * (((Finset.univ.filter (fun u : Fin N => S_R ⊆ {u})).card : ℝ) / (N : ℝ)) := by
          intro A _
          simp_rw [μ', hleft_mk]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
      rw [hsum_eq, hS_card, pow_add]
      by_cases hR0 : S_R.card = 0
      · have hSR_emp : S_R = ∅ := Finset.card_eq_zero.mp hR0
        have hSL_ne : S_L.Nonempty := by
          rw [← Finset.card_pos]
          have := hS.card_pos
          omega
        have hucard : (Finset.univ.filter (fun u : Fin N => S_R ⊆ {u})).card = N := by
          simp [hSR_emp]
        rw [hucard, div_self hN_pos.ne', mul_one, hR0, pow_zero, mul_one]
        exact hsp.spread S_L hSL_ne
      · by_cases hR1 : S_R.card = 1
        · rcases Finset.card_eq_one.mp hR1 with ⟨u₀, hu₀⟩
          have hucard : (Finset.univ.filter (fun u : Fin N => S_R ⊆ {u})).card = 1 := by
            have : Finset.univ.filter (fun u : Fin N => S_R ⊆ {u}) = {u₀} := by
              ext u; simp [hu₀, eq_comm]
            rw [this, Finset.card_singleton]
          rw [hucard, Nat.cast_one, hR1, pow_one, one_div]
          have hL_le : ∑ A ∈ F.filter (fun A => S_L ⊆ A), μ A ≤ κ⁻¹ ^ S_L.card := by
            by_cases hSL_ne : S_L.Nonempty
            · exact hsp.spread S_L hSL_ne
            · rw [Finset.not_nonempty_iff_eq_empty] at hSL_ne
              simp [hSL_ne, hsp.sum_eq_one]
          have hL_nn : 0 ≤ ∑ A ∈ F.filter (fun A => S_L ⊆ A), μ A :=
            Finset.sum_nonneg fun A hA => hsp.nonneg A (Finset.mem_filter.mp hA).1
          have hNinv : (N : ℝ)⁻¹ ≤ κ⁻¹ := inv_anti₀ hsp.kappa_pos hN
          exact mul_le_mul hL_le hNinv (inv_nonneg.mpr hN_pos.le) (pow_nonneg (inv_nonneg.mpr hsp.kappa_pos.le) _)
        · have hucard : (Finset.univ.filter (fun u : Fin N => S_R ⊆ {u})).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _ hsub
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this
            omega
          rw [hucard, Nat.cast_zero, zero_div, mul_zero]
          exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hsp.kappa_pos.le) _)
            (pow_nonneg (inv_nonneg.mpr hsp.kappa_pos.le) _)

end SunflowerSpread
