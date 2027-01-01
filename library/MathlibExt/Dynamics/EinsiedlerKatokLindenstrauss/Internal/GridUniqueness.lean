/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridConcentration

/-!
# Point masses among the conditional measures on orbits

Let `φ` be a measurable flow on a standard Borel probability space and let a measure-preserving map
with a measurable left inverse double its time. If with positive product probability all the point's
own scale-zero cylinders have conditional mass one, there are a measurable set `X₁` of positive
`μ`-measure and a `μ`-conull set `Z` such that no nonzero time carries a point of `X₁ ∩ Z` into `Z`
(`exists_alone_on_orbit`). The proof compares the conditional measures seen from `x` and from
`φ s x` at a large scale `k`: the position in the piece of orbit of length `2 ^ k` is uniformly
distributed, so its law is almost invariant under translation by `s`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridKernels

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open DyadicDigits FiberKernel

/-- If a measurable set is null for the joint law of the position and the high digits at the scale
`k`, shifting the position by `s` gives it probability at most `2 |s| / 2 ^ k`. -/
private theorem digitMeasure_shift_le (k : ℤ) (s : ℝ) {B : Set (ℝ × (ℤ → Bool))}
    (hB : MeasurableSet B) (h0 : digitMeasure {d | (pos k d, trunc k d) ∈ B} = 0) :
    digitMeasure {d | (pos k d + s, trunc k d) ∈ B} ≤ 2 * ENNReal.ofReal (|s| / (2 : ℝ) ^ k) := by
  set I : Set ℝ := Icc 0 1 with hI
  set e : ℝ := s / (2 : ℝ) ^ k with he
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hF : Measurable fun d : ℤ → Bool ↦ (pos k d, trunc k d) :=
    (measurable_pos k).prodMk (measurable_trunc k)
  have hG : Measurable fun z : (ℤ → Bool) × ℝ ↦ ((2 : ℝ) ^ k * z.2, trunc k z.1) :=
    (measurable_snd.const_mul _).prodMk ((measurable_trunc k).comp measurable_fst)
  have hlaw : ∀ {C : Set (ℝ × (ℤ → Bool))}, MeasurableSet C →
      digitMeasure {d | (pos k d, trunc k d) ∈ C} =
        (digitMeasure.prod (volume.restrict I)) {z | ((2 : ℝ) ^ k * z.2, trunc k z.1) ∈ C} := by
    intro C hC
    have := congrArg (fun m : Measure (ℝ × (ℤ → Bool)) ↦ m C) (map_pos_trunc k)
    rw [Measure.map_apply hF hC, Measure.map_apply hG hC] at this
    exact this
  have hBs : MeasurableSet {q : ℝ × (ℤ → Bool) | (q.1 + s, q.2) ∈ B} :=
    ((measurable_fst.add_const s).prodMk measurable_snd) hB
  have h1 := hlaw hBs
  simp only [mem_ofPred_eq] at h1
  have hG1 : MeasurableSet {z : (ℤ → Bool) × ℝ | ((2 : ℝ) ^ k * z.2 + s, trunc k z.1) ∈ B} :=
    hG hBs
  have hG2 : MeasurableSet {z : (ℤ → Bool) × ℝ | ((2 : ℝ) ^ k * z.2, trunc k z.1) ∈ B} := hG hB
  rw [h1, Measure.prod_apply hG1]
  rw [hlaw hB, Measure.measure_prod_null hG2] at h0
  calc ∫⁻ d, (volume.restrict I) (Prod.mk d ⁻¹' {z : (ℤ → Bool) × ℝ |
        ((2 : ℝ) ^ k * z.2 + s, trunc k z.1) ∈ B}) ∂digitMeasure
      ≤ ∫⁻ _d, 2 * ENNReal.ofReal (|s| / (2 : ℝ) ^ k) ∂digitMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [h0] with d hd
        have hd' : volume ({u : ℝ | ((2 : ℝ) ^ k * u, trunc k d) ∈ B} ∩ I) = 0 := by
          have hm0 : MeasurableSet {u : ℝ | ((2 : ℝ) ^ k * u, trunc k d) ∈ B} :=
            ((measurable_id.const_mul _).prodMk measurable_const) hB
          rw [← Measure.restrict_apply hm0]
          exact hd
        have hm : MeasurableSet {u : ℝ | ((2 : ℝ) ^ k * u + s, trunc k d) ∈ B} :=
          (((measurable_id.const_mul _).add_const s).prodMk measurable_const) hB
        change (volume.restrict I) {u : ℝ | ((2 : ℝ) ^ k * u + s, trunc k d) ∈ B} ≤ _
        rw [Measure.restrict_apply hm]
        have hsub : {u : ℝ | ((2 : ℝ) ^ k * u + s, trunc k d) ∈ B} ∩ I ⊆
            (fun u ↦ u + e) ⁻¹' ({u : ℝ | ((2 : ℝ) ^ k * u, trunc k d) ∈ B} ∩ I) ∪
              (Icc 0 |e| ∪ Icc (1 - |e|) 1) := by
          rintro u ⟨hu, hu0, hu1⟩
          by_cases h : u + e ∈ I
          · refine Or.inl ⟨?_, h⟩
            have : (2 : ℝ) ^ k * (u + e) = (2 : ℝ) ^ k * u + s := by
              rw [he, mul_add, mul_div_cancel₀ _ h2k.ne']
            change ((2 : ℝ) ^ k * (u + e), trunc k d) ∈ B
            rw [this]
            exact hu
          · refine Or.inr ?_
            rw [hI, mem_Icc, not_and_or, not_le, not_le] at h
            rcases h with h | h
            · exact Or.inl ⟨hu0, by linarith [neg_abs_le e]⟩
            · exact Or.inr ⟨by linarith [le_abs_self e], hu1⟩
        have habs : |e| = |s| / (2 : ℝ) ^ k := by rw [he, abs_div, abs_of_pos h2k]
        calc _ ≤ volume ((fun u ↦ u + e) ⁻¹' ({u : ℝ | ((2 : ℝ) ^ k * u, trunc k d) ∈ B} ∩ I)) +
              (volume (Icc 0 |e|) + volume (Icc (1 - |e|) 1)) :=
              (measure_mono hsub).trans ((measure_union_le _ _).trans
                (add_le_add le_rfl (measure_union_le _ _)))
          _ = 2 * ENNReal.ofReal (|s| / (2 : ℝ) ^ k) := by
              rw [measure_preimage_add_right, hd', zero_add, Real.volume_Icc, Real.volume_Icc,
                sub_zero, sub_sub_cancel, habs, two_mul]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] {φ : ℝ → α → α}
  {μ : Measure α} [IsProbabilityMeasure μ]

/-- The mean position at the scale `k` for the conditional measure at an end point. -/
private noncomputable def mean (μ : Measure α) [IsProbabilityMeasure μ] (φ : ℝ → α → α) (k : ℤ)
    (t : α × (ℤ → Bool)) : ℝ := ∫ ω', pos k ω'.2 ∂gridKernel μ φ k t

omit [StandardBorelSpace α] [Nonempty α] in
private theorem measurable_pos_snd (k : ℤ) : Measurable fun ω' : α × (ℤ → Bool) ↦ pos k ω'.2 :=
  (measurable_pos k).comp measurable_snd

private theorem measurable_mean (k : ℤ) : Measurable (mean μ φ k) :=
  ((measurable_pos_snd k).stronglyMeasurable.integral_kernel (κ := gridKernel μ φ k)).measurable

/-- The end points at which the position is almost surely constant. -/
private def conc (μ : Measure α) [IsProbabilityMeasure μ] (φ : ℝ → α → α) (k : ℤ) :
    Set (α × (ℤ → Bool)) :=
  {t | gridKernel μ φ k t {ω' | pos k ω'.2 ≠ mean μ φ k t} = 0}

private theorem measurableSet_joint (k : ℤ) :
    MeasurableSet {p : (α × (ℤ → Bool)) × (α × (ℤ → Bool)) | pos k p.2.2 ≠ mean μ φ k p.1} :=
  (measurableSet_eq_fun ((measurable_pos_snd k).comp measurable_snd)
    ((measurable_mean k).comp measurable_fst)).compl

private theorem measurableSet_conc (k : ℤ) : MeasurableSet (conc μ φ k) :=
  (Kernel.measurable_kernel_prodMk_left (κ := gridKernel μ φ k) (measurableSet_joint k))
    (measurableSet_singleton 0)

/-- For jointly measurable `φ` on a standard Borel probability space and fixed scale `k`, for
`μ.prod digitMeasure`-almost every `ω`, if the conditional position given `gridMap φ k ω` is almost
surely constant, the observed position equals its conditional mean. -/
private theorem ae_pos_eq_mean (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) (k : ℤ) :
    ∀ᵐ ω ∂μ.prod digitMeasure, gridMap φ k ω ∈ conc μ φ k →
      pos k ω.2 = mean μ φ k (gridMap φ k ω) := by
  have hS : MeasurableSet {p : (α × (ℤ → Bool)) × (α × (ℤ → Bool)) | p.1 ∈ conc μ φ k ∧
      pos k p.2.2 ≠ mean μ φ k p.1} :=
    (measurable_fst (measurableSet_conc k)).inter (measurableSet_joint k)
  have h := ae_notMem_of_fiberKernel (P := μ.prod digitMeasure) (measurable_gridMap hφ k) hS
    fun t ↦ ?_
  · filter_upwards [h] with ω hω hc
    by_contra hne
    exact hω ⟨hc, hne⟩
  · by_cases ht : t ∈ conc μ φ k
    · exact measure_mono_null (fun ω' hω' ↦ hω'.2) ht
    · have : Prod.mk t ⁻¹' {p : (α × (ℤ → Bool)) × (α × (ℤ → Bool)) | p.1 ∈ conc μ φ k ∧
          pos k p.2.2 ≠ mean μ φ k p.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω' hω' ↦ ht hω'.1
      rw [this, measure_empty]

/-- For a measurable flow and a measure-preserving time-doubling map with a measurable left inverse,
almost surely the conditional position is constant at the scale `k` if and only if it is constant at
the image at the scale `k + 1`. -/
private theorem ae_conc_act (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1) {b c : α → α}
    (hb : MeasurePreserving b μ μ) (hc : Measurable c) (hcb : ∀ x, c (b x) = x)
    (hbφ : ∀ r x, b (φ r x) = φ ((2 : ℝ) ^ (1 : ℤ) * r) (b x)) (k : ℤ) :
    ∀ᵐ ω ∂μ.prod digitMeasure, gridMap φ (k + 1) (gridAct b 1 ω) ∈ conc μ φ (k + 1) ↔
      gridMap φ k ω ∈ conc μ φ k := by
  have hact := (measurePreserving_gridAct hb 1).measurable
  filter_upwards [ae_gridKernel_act hφ hb hc hcb hbφ k] with ω hω
  have hp : ∀ ω' : α × (ℤ → Bool), pos (k + 1) (gridAct b 1 ω').2 = 2 * pos k ω'.2 := by
    intro ω'
    simp only [gridAct, pos_shiftBy, zpow_one]
  have hmean : mean μ φ (k + 1) (gridMap φ (k + 1) (gridAct b 1 ω)) =
      2 * mean μ φ k (gridMap φ k ω) := by
    rw [mean, hω, integral_map hact.aemeasurable
      (measurable_pos_snd (k + 1)).aestronglyMeasurable]
    simp only [hp]
    exact integral_const_mul _ _
  simp only [conc, mem_ofPred_eq, hmean, hω]
  have hm : MeasurableSet {ω' : α × (ℤ → Bool) |
      pos (k + 1) ω'.2 ≠ 2 * mean μ φ k (gridMap φ k ω)} :=
    (measurableSet_eq_fun (measurable_pos_snd (k + 1)) measurable_const).compl
  rw [Measure.map_apply hact hm]
  have hset : gridAct b 1 ⁻¹' {ω' : α × (ℤ → Bool) |
      pos (k + 1) ω'.2 ≠ 2 * mean μ φ k (gridMap φ k ω)} =
      {ω' | pos k ω'.2 ≠ mean μ φ k (gridMap φ k ω)} := by
    ext ω'
    simp only [mem_preimage, mem_ofPred_eq, hp, ne_eq, mul_eq_mul_left_iff, two_ne_zero, or_false]
  rw [hset]

/-- The points whose small intervals have full conditional mass have constant position. -/
private theorem mem_conc_of_own {ω : α × (ℤ → Bool)} (h : ∀ j, own μ φ 0 j ω = 1) :
    gridMap φ 0 ω ∈ conc μ φ 0 := by
  have h1 : gridKernel μ φ 0 (gridMap φ 0 ω) {ω' | pos 0 ω'.2 ≠ pos 0 ω.2} = 0 := by
    have h2 : gridKernel μ φ 0 (gridMap φ 0 ω) (⋃ j, (cylinder 0 j (word 0 ω))ᶜ) = 0 :=
      measure_iUnion_null fun j ↦ (prob_compl_eq_zero_iff (measurableSet_cylinder _ _ _)).2 (h j)
    refine measure_mono_null (fun ω' hω' ↦ ?_) h2
    by_contra hno
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hno
    refine hω' ?_
    rw [pos, pos]
    refine tsum_congr fun n ↦ ?_
    have := hno (n + 1) n (Nat.lt_succ_self n)
    rw [this, word]
  have hmean : mean μ φ 0 (gridMap φ 0 ω) = pos 0 ω.2 := by
    rw [mean, integral_congr_ae (g := fun _ ↦ pos 0 ω.2) (ae_iff.2 h1), integral_const]
    simp
  rw [conc, mem_ofPred_eq, hmean]
  exact h1

/-- **Points alone on their orbits.** Let `φ` be a measurable flow on a standard Borel probability
space, and let `b` be a measure-preserving map with a measurable left inverse that multiplies the
time of the flow by two. Suppose that, for `μ.prod digitMeasure`, the points whose own digit
cylinders of every depth all have conditional mass one, at the scale `0`, form a set of positive
measure. Then for some conull set `Z` and some measurable set `X₁` of positive measure, no nonzero
time of the flow carries a point of `X₁ ∩ Z` into `Z`. -/
theorem exists_alone_on_orbit (hφ : Measurable fun p : α × ℝ ↦ φ p.2 p.1)
    (hadd : ∀ r r' x, φ r (φ r' x) = φ (r + r') x) {b c : α → α}
    (hb : MeasurePreserving b μ μ) (hc : Measurable c) (hcb : ∀ x, c (b x) = x)
    (hbφ : ∀ r x, b (φ r x) = φ ((2 : ℝ) ^ (1 : ℤ) * r) (b x))
    (hA : (μ.prod digitMeasure) {ω | ∀ j, own μ φ 0 j ω = 1} ≠ 0) :
    ∃ X₁ Z : Set α, MeasurableSet X₁ ∧ μ X₁ ≠ 0 ∧ μ Zᶜ = 0 ∧
      ∀ x ∈ X₁, x ∈ Z → ∀ s, φ s x ∈ Z → s = 0 := by
  set P := μ.prod digitMeasure with hP
  set E : ℕ → Set (α × (ℤ → Bool)) := fun k ↦ gridMap φ k ⁻¹' conc μ φ k with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurable_gridMap hφ k) (measurableSet_conc k)
  have hEP : ∀ k, P (E k) = P (E 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, ← (measurePreserving_gridAct hb 1).measure_preimage (hEm _).nullMeasurableSet]
      refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [ae_conc_act hφ hb hc hcb hbφ k] with ω hω
      simp only [hE, mem_preimage]
      push_cast
      exact hω
  set θ := P (E 0) with hθ
  have hθ0 : θ ≠ 0 := fun h ↦ hA (measure_mono_null (fun ω hω ↦ mem_conc_of_own hω) h)
  have hθ' : θ / 2 ≠ 0 := (ENNReal.half_pos hθ0).ne'
  have hθt : θ / 2 ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) two_ne_zero
  set f : ℕ → α → ℝ≥0∞ := fun k x ↦ digitMeasure (Prod.mk x ⁻¹' E k) with hf
  have hfm : ∀ k, Measurable (f k) := fun k ↦ measurable_measure_prodMk_left (hEm k)
  have hfint : ∀ k, ∫⁻ x, f k x ∂μ = θ := fun k ↦ by
    rw [← hEP k, hP, Measure.prod_apply (hEm k)]
  set S : ℕ → Set α := fun k ↦ {x | θ / 2 ≤ f k x} with hS
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦ measurableSet_le measurable_const (hfm k)
  have hSμ : ∀ k, θ / 2 ≤ μ (S k) := by
    intro k
    have h1 : θ ≤ μ (S k) + θ / 2 := by
      calc θ = ∫⁻ x, f k x ∂μ := (hfint k).symm
        _ ≤ ∫⁻ x, ((S k).indicator 1 x + θ / 2) ∂μ := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ S k
            · rw [Set.indicator_of_mem hx]
              exact prob_le_one.trans le_self_add
            · rw [Set.indicator_of_notMem hx, zero_add]
              exact (not_le.1 hx).le
        _ = μ (S k) + θ / 2 := by
            rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (hSm k),
              lintegral_const, measure_univ, mul_one]
    have h2 : θ / 2 + θ / 2 ≤ μ (S k) + θ / 2 := by rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_right hθt).1 h2
  set V : ℕ → Set α := fun K ↦ ⋃ m : ℕ, S (K + m) with hV
  have hVm : ∀ K, MeasurableSet (V K) := fun K ↦ MeasurableSet.iUnion fun m ↦ hSm _
  have hVanti : Antitone V := antitone_nat_of_succ_le fun K x hx ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨m + 1, by rw [show K + (m + 1) = K + 1 + m by ring]; exact hm⟩
  set Z : Set α := {x | ∀ k : ℕ, ∀ᵐ d ∂digitMeasure, gridMap φ k (x, d) ∈ conc μ φ k →
    pos k d = mean μ φ k (gridMap φ k (x, d))} with hZ
  refine ⟨⋂ K, V K, Z, MeasurableSet.iInter hVm, ?_, ?_, fun x hx hxZ s hs ↦ ?_⟩
  · have hlim : Tendsto (fun K ↦ μ (V K)) atTop (𝓝 (μ (⋂ K, V K))) :=
      tendsto_measure_iInter_atTop (fun K ↦ (hVm K).nullMeasurableSet) hVanti
        ⟨0, measure_ne_top _ _⟩
    have : θ / 2 ≤ μ (⋂ K, V K) := ge_of_tendsto' hlim fun K ↦
      (hSμ K).trans (measure_mono fun x hx ↦ mem_iUnion.2 ⟨0, hx⟩)
    exact fun h ↦ hθ' (le_antisymm (this.trans h.le) zero_le)
  · refine ae_iff.1 (ae_all_iff.2 fun k ↦ ?_)
    exact Measure.ae_ae_of_ae_prod (ae_pos_eq_mean hφ k)
  · by_contra hs0
    -- choose a large scale at which `x` sees many point masses
    have hlim : Tendsto (fun k : ℕ ↦ 2 * ENNReal.ofReal (|s| / (2 : ℝ) ^ (k : ℤ))) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ |s| / (2 : ℝ) ^ (k : ℤ)) atTop (𝓝 0) := by
        simp only [zpow_natCast]
        exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have h2 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_ofReal h1)
        (Or.inr ENNReal.ofNat_ne_top)
      simpa using h2
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
      (pos_iff_ne_zero.2 hθ')))
    obtain ⟨m, hm⟩ := mem_iUnion.1 (mem_iInter.1 hx K)
    set k := K + m with hk
    have hkb := hK k (Nat.le_add_right _ _)
    -- the end points seen from `φ s x`
    set B : Set (ℝ × (ℤ → Bool)) := {q | (φ (-q.1) (φ s x), q.2) ∈ conc μ φ k ∧
      q.1 ≠ mean μ φ k (φ (-q.1) (φ s x), q.2)} with hB
    have hgm : Measurable fun q : ℝ × (ℤ → Bool) ↦ (φ (-q.1) (φ s x), q.2) :=
      (hφ.comp (measurable_const.prodMk measurable_fst.neg)).prodMk measurable_snd
    have hBm : MeasurableSet B := (hgm (measurableSet_conc k)).inter
      (measurableSet_eq_fun measurable_fst ((measurable_mean k).comp hgm)).compl
    have hB0 : digitMeasure {d | (pos k d, trunc k d) ∈ B} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hs k] with d hd hdB
      exact hdB.2 (hd hdB.1)
    have h1 := digitMeasure_shift_le k s hBm hB0
    have h2 : f k x ≤ digitMeasure {d | (pos k d + s, trunc k d) ∈ B} := by
      refine measure_mono_ae ?_
      filter_upwards [hxZ k] with d hd hdE
      have hdE' : gridMap φ k (x, d) ∈ conc μ φ k := hdE
      have he : (φ (-(pos k d + s)) (φ s x), trunc k d) = gridMap φ k (x, d) := by
        rw [hadd, gridMap]
        congr 2
        ring
      refine ⟨by simp only [he]; exact hdE', ?_⟩
      simp only [he, ← hd hdE']
      intro h
      exact hs0 (by linarith)
    exact absurd (hm.trans (h2.trans h1)) (not_le.2 hkb)

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.GridKernels
