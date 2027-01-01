/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.PeriodicReturns

/-!
# Exceptions to Littlewood's conjecture: typical pairs with the same returns

Let `i, j, k` be distinct and let `U_{ik}` and `U_{kj}` be trivial for a diagonal-invariant
probability measure carried by a compact diagonal-invariant `K₀ ⊆ K δ`, `δ > 0`. There are compact
sets `F ⊆ K₀` whose complements have arbitrarily small measure, with the following property. For
each entry bound `C` and `ε > 0` there is `τ > 0` such that if `y, f y ∈ F` have the same
`U_{ij}`-returns to `K₀`, every entry of `f` has absolute value at most `C`, and
`NearCentral i j k τ f` holds, then the entries of `f` at `(i, j)`, `(i, k)` and `(k, j)` have
absolute value `< ε` (`exists_isCompact_typical_pairs`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix

/-- Matrices of determinant one with bounded entries form a compact set. -/
private theorem isCompact_entry_le (C : ℝ) :
    IsCompact {g : G | ∀ l m, |(g : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ C} := by
  simp only [abs_le]
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3)
    (R := ℝ)).isCompact_preimage (isCompact_Icc (a := -C) (b := C)).matrix

/-- A property of pairs of indices holds for all pairs if it holds for those formed with three
distinct indices. -/
theorem forall_pair_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    {P : Fin 3 → Fin 3 → Prop} (h1 : P i i) (h2 : P i k) (h3 : P i j) (h4 : P k i) (h5 : P k k)
    (h6 : P k j) (h7 : P j i) (h8 : P j k) (h9 : P j j) (l m : Fin 3) : P l m := by
  rcases fin3_cases hik hkj hij l with rfl | rfl | rfl <;>
    rcases fin3_cases hik hkj hij m with rfl | rfl | rfl <;> assumption

/-- Every entry of `f - 1` outside `(i, j)`, `(i, k)` and `(k, j)` has absolute value at most `τ`.
-/
def NearCentral (i j k : Fin 3) (τ : ℝ) (f : G) : Prop :=
  ∀ l m, (l, m) ≠ (i, j) → (l, m) ≠ (i, k) → (l, m) ≠ (k, j) →
    |(f : Matrix (Fin 3) (Fin 3) ℝ) l m - (1 : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ τ

/-- Let `i, j, k` be distinct and let `U_{ik}` and `U_{kj}` be trivial for a diagonal-invariant
probability measure. Two points of a suitable conull set that differ by a matrix
`1 + p E_{ij} + q E_{ik} + w E_{kj}` have `q = w = 0`. -/
private theorem exists_conull_unipotent (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (h1 : IsTrivialRoot μ hik)
    (h2 : IsTrivialRoot μ hkj) :
    ∃ Z : Set X, μ Zᶜ = 0 ∧ ∀ x ∈ Z, ∀ f : G, f • x ∈ Z → NearCentral i j k 0 f →
      (f : Matrix (Fin 3) (Fin 3) ℝ) i k = 0 ∧ (f : Matrix (Fin 3) (Fin 3) ℝ) k j = 0 := by
  obtain ⟨s₁, t₁, hi₁, hk₁, hj₁⟩ := exists_ex_eq hik hkj hij
    (show (-1 : ℝ) + -1 + 2 = 0 by norm_num)
  obtain ⟨s₂, t₂, hi₂, hk₂, hj₂⟩ := exists_ex_eq hik hkj hij
    (show (-2 : ℝ) + 1 + 1 = 0 by norm_num)
  obtain ⟨Z₁, hZ₁, hL₁⟩ := h1.exists_conull_limit hinv s₁ t₁
  obtain ⟨Z₂, hZ₂, hL₂⟩ := h2.exists_conull_limit hinv s₂ t₂
  refine ⟨Z₁ ∩ Z₂, ?_, fun x hx f hy hf ↦ ?_⟩
  · rw [Set.compl_inter]
    exact measure_union_null hZ₁ hZ₂
  have hentry : ∀ l m, (l, m) ≠ (i, j) → (l, m) ≠ (i, k) → (l, m) ≠ (k, j) →
      (f : Matrix (Fin 3) (Fin 3) ℝ) l m = (1 : Matrix (Fin 3) (Fin 3) ℝ) l m := by
    intro l m h1 h2 h3
    linarith [abs_nonpos_iff.1 (hf l m h1 h2 h3)]
  have hii : (f : Matrix (Fin 3) (Fin 3) ℝ) i i = 1 := by
    rw [hentry i i (by simp [hij]) (by simp [hik]) (by simp [hik]), Matrix.one_apply_eq]
  have hkk : (f : Matrix (Fin 3) (Fin 3) ℝ) k k = 1 := by
    rw [hentry k k (by simp [hik.symm]) (by simp [hik.symm]) (by simp [hkj]), Matrix.one_apply_eq]
  have hjj : (f : Matrix (Fin 3) (Fin 3) ℝ) j j = 1 := by
    rw [hentry j j (by simp [hij.symm]) (by simp [hij.symm]) (by simp [hkj.symm]),
      Matrix.one_apply_eq]
  have hki : (f : Matrix (Fin 3) (Fin 3) ℝ) k i = 0 := by
    rw [hentry k i (by simp [hik.symm]) (by simp [hik.symm]) (by simp [hij]),
      Matrix.one_apply_ne hik.symm]
  have hji : (f : Matrix (Fin 3) (Fin 3) ℝ) j i = 0 := by
    rw [hentry j i (by simp [hij.symm]) (by simp [hij.symm]) (by simp [hkj.symm]),
      Matrix.one_apply_ne hij.symm]
  have hjk : (f : Matrix (Fin 3) (Fin 3) ℝ) j k = 0 := by
    rw [hentry j k (by simp [hij.symm]) (by simp [hij.symm]) (by simp [hkj.symm]),
      Matrix.one_apply_ne hkj.symm]
  have hroot : ∀ {a b : Fin 3} (hab : a ≠ b) (r : ℝ) (l m : Fin 3),
      ((aG 0 0 * rootG hab r : G) : Matrix (Fin 3) (Fin 3) ℝ) l m =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) l m + if a = l ∧ b = m then r else 0 := by
    intro a b hab r l m
    rw [aG_zero_zero, one_mul]
    change (Matrix.transvection a b r : Matrix (Fin 3) (Fin 3) ℝ) l m = _
    rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  constructor
  · refine hL₁ x hx.1 f hy.1 0 0 _ (tendsto_conj_aG_pow ?_ ?_)
    · refine forall_pair_of_ne hij hik hkj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro h; simp only [hi₁, hk₁, hj₁] at h) <;>
        first | exact hji | exact hjk | exact absurd h (by norm_num)
    · refine forall_pair_of_ne hij hik hkj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hroot] <;>
        norm_num [hi₁, hk₁, hj₁, Matrix.one_apply, hij, hij.symm, hik, hik.symm, hkj, hkj.symm,
          hii, hkk, hjj, hki, hji, hjk]
  · refine hL₂ x hx.2 f hy.2 0 0 _ (tendsto_conj_aG_pow ?_ ?_)
    · refine forall_pair_of_ne hij hik hkj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (intro h; simp only [hi₂, hk₂, hj₂] at h) <;>
        first | exact hji | exact hki | exact absurd h (by norm_num)
    · refine forall_pair_of_ne hij hik hkj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hroot] <;>
        norm_num [hi₂, hk₂, hj₂, Matrix.one_apply, hij, hij.symm, hik, hik.symm, hkj, hkj.symm,
          hii, hkk, hjj, hki, hji, hjk]

/-- **Typical pairs.** Let `i, j, k` be distinct and let `U_{ik}` and `U_{kj}` be trivial for a
diagonal-invariant probability measure carried by a compact diagonal-invariant set `K₀` of lattices
without nonzero vectors shorter than some `δ > 0`. For every `η > 0` there is a compact set `F ⊆ K₀`
whose complement has measure less than `η`, with the following property. For all `C` and `ε > 0`
there is `τ > 0` such that, if `y` and `f • y` lie in `F` and have the same return times to `K₀`
along `U_{ij}`, if the entries of `f` are at most `C` in absolute value and if
`NearCentral i j k τ f` holds, then the entries of `f` at `(i, j)`, `(i, k)` and `(k, j)` are less
than `ε` in absolute value. -/
theorem exists_isCompact_typical_pairs {δ : ℝ} (hδ : 0 < δ) (μ : Measure X)
    [IsProbabilityMeasure μ] (hinv : AInv μ) {K₀ : Set X} (hK₀ : IsCompact K₀) (hKδ : K₀ ⊆ K δ)
    (hμK : μ K₀ = 1) (hmaps : ∀ s t, ∀ x ∈ K₀, aG s t • x ∈ K₀) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hkj : k ≠ j) (h1 : IsTrivialRoot μ hik) (h2 : IsTrivialRoot μ hkj)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ F ⊆ K₀, IsCompact F ∧ μ Fᶜ < η ∧ ∀ C ε : ℝ, 0 < ε → ∃ τ > 0, ∀ y ∈ F, ∀ f : G, f • y ∈ F →
      (∀ r, rootG hij r • y ∈ K₀ ↔ rootG hij r • f • y ∈ K₀) →
      (∀ l m, |(f : Matrix (Fin 3) (Fin 3) ℝ) l m| ≤ C) → NearCentral i j k τ f →
      |(f : Matrix (Fin 3) (Fin 3) ℝ) i j| < ε ∧ |(f : Matrix (Fin 3) (Fin 3) ℝ) i k| < ε ∧
        |(f : Matrix (Fin 3) (Fin 3) ℝ) k j| < ε := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨Z, hZ0, hZ⟩ := exists_conull_unipotent μ hinv hij hik hkj h1 h2
  -- a compact set of typical points on which the return sets are relatively clopen
  set R : ℚ × ℚ → Set X := fun q ↦ returnSet hij K₀ q.1 q.2 with hR
  have hRc : ∀ q, IsClosed (R q) := fun q ↦ isClosed_returnSet hij hK₀ _ _
  obtain ⟨η', hη'pos, hη'sum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hη).ne'
    (ℚ × ℚ)
  choose D hDR hDc hDμ using fun q ↦ (hRc q).isOpen_compl.measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (hη'pos q).ne'
  set B : Set X := toMeasurable μ (K₀ᶜ ∪ Zᶜ) with hB
  have hB0 : μ B = 0 := by
    rw [hB, measure_toMeasurable]
    exact measure_union_null
      ((prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK) hZ0
  obtain ⟨F₀, hF₀B, hF₀c, hF₀μ⟩ := (measurableSet_toMeasurable μ (K₀ᶜ ∪ Zᶜ)).compl
    |>.exists_isCompact_sdiff_lt (measure_ne_top μ _) (ENNReal.half_pos hη).ne'
  have hF₀sub : ∀ x ∈ F₀, x ∈ K₀ ∧ x ∈ Z := by
    intro x hx
    have hx' : x ∉ K₀ᶜ ∪ Zᶜ := fun h ↦ hF₀B hx (subset_toMeasurable μ _ h)
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx'
    exact hx'
  set F : Set X := F₀ ∩ ⋂ q, (R q ∪ D q) with hF
  have hFc : IsCompact F :=
    hF₀c.inter_right (isClosed_iInter fun q ↦ (hRc q).union (hDc q).isClosed)
  have hFμ : μ Fᶜ < η := by
    have hsub : Fᶜ ⊆ B ∪ ((B)ᶜ \ F₀ ∪ ⋃ q, (R q)ᶜ \ D q) := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      refine Or.inr ?_
      by_cases hxF : x ∈ F₀
      · refine Or.inr (Set.mem_iUnion.2 ?_)
        by_contra! hno
        refine hx ⟨hxF, Set.mem_iInter.2 fun q ↦ ?_⟩
        by_contra hq
        rw [Set.mem_union, not_or] at hq
        exact hno q ⟨hq.1, hq.2⟩
      · exact Or.inl ⟨hxB, hxF⟩
    calc μ Fᶜ ≤ μ B + (μ (Bᶜ \ F₀) + μ (⋃ q, (R q)ᶜ \ D q)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_union_le _ _)))
      _ = μ (Bᶜ \ F₀) + μ (⋃ q, (R q)ᶜ \ D q) := by rw [hB0, zero_add]
      _ < η / 2 + η / 2 := by
          refine ENNReal.add_lt_add hF₀μ (lt_of_le_of_lt ?_ hη'sum)
          exact (measure_iUnion_le _).trans (tsum_le_tsum fun q ↦ (hDμ q).le)
      _ = η := ENNReal.add_halves η
  refine ⟨F, fun x hx ↦ (hF₀sub x hx.1).1, hFc, hFμ, fun C ε hε ↦ ?_⟩
  by_contra! hno
  choose y hy f hfy hret hbd hnear hbig using fun n : ℕ ↦
    hno (1 / (n + 1)) (by positivity)
  obtain ⟨⟨y₀, f₀⟩, ⟨hy₀, -⟩, φ, hφ, hlim⟩ :=
    (hFc.prod (isCompact_entry_le C)).tendsto_subseq (x := fun n ↦ (y n, f n))
      fun n ↦ ⟨hy n, hbd n⟩
  have hyl : Tendsto (y ∘ φ) atTop (𝓝 y₀) := (continuous_fst.tendsto (y₀, f₀)).comp hlim
  have hfl : Tendsto (f ∘ φ) atTop (𝓝 f₀) := (continuous_snd.tendsto (y₀, f₀)).comp hlim
  have hfyl : Tendsto (fun n ↦ f (φ n) • y (φ n)) atTop (𝓝 (f₀ • y₀)) := hfl.smul hyl
  have hfy₀ : f₀ • y₀ ∈ F := hFc.isClosed.mem_of_tendsto hfyl (Eventually.of_forall fun n ↦ hfy _)
  have hent : ∀ l m, Tendsto (fun n ↦ (f (φ n) : Matrix (Fin 3) (Fin 3) ℝ) l m) atTop
      (𝓝 ((f₀ : Matrix (Fin 3) (Fin 3) ℝ) l m)) := fun l m ↦
    ((continuous_entry l m).tendsto f₀).comp hfl
  -- the limit element is exactly unipotent in the centralizer
  have hnear₀ : NearCentral i j k 0 f₀ := by
    intro l m h1 h2 h3
    have hl : Tendsto (fun n ↦ |(f (φ n) : Matrix (Fin 3) (Fin 3) ℝ) l m -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) l m|) atTop
        (𝓝 |(f₀ : Matrix (Fin 3) (Fin 3) ℝ) l m - (1 : Matrix (Fin 3) (Fin 3) ℝ) l m|) :=
      ((hent l m).sub_const _).abs
    refine le_of_tendsto_of_tendsto hl
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n ↦ hnear (φ n) l m h1 h2 h3)
  obtain ⟨hq, hw⟩ := hZ y₀ (hF₀sub _ hy₀.1).2 f₀ (hF₀sub _ hfy₀.1).2 hnear₀
  -- the limit points have the same return times
  have hclop : ∀ {z : ℕ → X} {z₀ : X}, (∀ n, z n ∈ F) → Tendsto z atTop (𝓝 z₀) → z₀ ∈ F →
      ∀ q, (z₀ ∈ R q ↔ ∀ᶠ n in atTop, z n ∈ R q) := by
    intro z z₀ hz hzl hz₀ q
    constructor
    · intro hq
      have hnD : z₀ ∉ D q := fun h ↦ hDR q h hq
      filter_upwards [hzl.eventually ((hDc q).isClosed.isOpen_compl.mem_nhds hnD)] with n hn
      exact (Set.mem_iInter.1 (hz n).2 q).resolve_right hn
    · intro hev
      exact (hRc q).mem_of_tendsto hzl hev
  have hsame : ∀ q, y₀ ∈ R q ↔ f₀ • y₀ ∈ R q := by
    intro q
    rw [hclop (fun n ↦ hy (φ n)) hyl hy₀ q, hclop (fun n ↦ hfy (φ n)) hfyl hfy₀ q]
    refine eventually_congr (Eventually.of_forall fun n ↦ ?_)
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, (hret (φ n) r).1 h⟩
    · rintro ⟨r, hr, h⟩
      exact ⟨r, hr, (hret (φ n) r).2 h⟩
  -- hence `f₀ = u_{ij}(p)` and `p` is a period of the return times
  set p := (f₀ : Matrix (Fin 3) (Fin 3) ℝ) i j with hp
  have hf₀ : f₀ = rootG hij p := by
    apply Subtype.ext
    ext l m
    change _ = (Matrix.transvection i j p : Matrix (Fin 3) (Fin 3) ℝ) l m
    rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases e1 : (l, m) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      simp [Matrix.one_apply_ne hij, hp]
    · have hne : ¬ (i = l ∧ j = m) := fun h ↦ e1 (by rw [h.1, h.2])
      simp only [hne, ↓reduceIte, add_zero]
      by_cases e2 : (l, m) = (i, k)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
        rw [Matrix.one_apply_ne hik]
        exact hq
      by_cases e3 : (l, m) = (k, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
        rw [Matrix.one_apply_ne hkj]
        exact hw
      have := abs_nonpos_iff.1 (hnear₀ l m e1 e2 e3)
      linarith
  have hS : ∀ r, rootG hij r • y₀ ∈ K₀ ↔ rootG hij (r + p) • y₀ ∈ K₀ := by
    intro r
    have hshift : rootG hij r • f₀ • y₀ = rootG hij (r + p) • y₀ := by
      rw [hf₀, smul_smul, ← Matrix.SpecialLinearGroup.transvection_add]
    rw [← hshift]
    constructor
    · intro h
      exact mem_of_forall_returnSet hij hK₀ fun q hq1 hq2 ↦
        (hsame q).1 ⟨r, ⟨hq1.le, hq2.le⟩, h⟩
    · intro h
      exact mem_of_forall_returnSet hij hK₀ fun q hq1 hq2 ↦
        (hsame q).2 ⟨r, ⟨hq1.le, hq2.le⟩, h⟩
  have hp0 : p = 0 := by
    by_contra hpne
    refine false_of_periodic_returns hδ hK₀ hKδ hmaps hij (x := y₀) hpne fun n ↦ ?_
    have h0 : rootG hij (((0 : ℤ) : ℝ) * p) • y₀ ∈ K₀ := by
      simpa using (hF₀sub _ hy₀.1).1
    induction n using Int.induction_on with
    | zero => exact h0
    | succ n ih =>
      have := (hS _).1 ih
      push_cast at this ⊢
      rwa [add_mul, one_mul]
    | pred n ih =>
      refine (hS _).2 ?_
      push_cast at ih ⊢
      rwa [sub_mul, one_mul, sub_add_cancel]
  -- so the elements `f n` are not bounded away from the identity
  have hev : ∀ {l m : Fin 3}, (f₀ : Matrix (Fin 3) (Fin 3) ℝ) l m = 0 →
      ∀ᶠ n in atTop, |(f (φ n) : Matrix (Fin 3) (Fin 3) ℝ) l m| < ε := by
    intro l m h0
    have := (hent l m).abs
    rw [h0, abs_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨n, h3, h4, h5⟩ := ((hev hp0).and ((hev hq).and (hev hw))).exists
  exact absurd h5 (not_lt.2 (hbig (φ n) h3 h4))

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
