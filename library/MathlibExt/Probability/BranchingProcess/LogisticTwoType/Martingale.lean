/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Filtration
import MathlibExt.Probability.SDE.TimeIntegrals

/-!
# Martingale characterization of the frequency limits

On a probability space, for a continuous process in the unit interval with measurable
evaluations, the expectation equations give the Gillespie–Wright–Fisher martingales in the
natural filtration. Adaptedness of the integrated generator follows from
`IsProgressive.adapted_timeIntegral`. Conversely any solution, even in a larger filtration,
satisfies the same equations. Together with the subsequence construction this gives
existence with the prescribed initial law.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Regime

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {R : Regime} {φ : ℝ → ℝ}

/-- The compensated test in the Gillespie–Wright–Fisher martingale problem. -/
def compensated (R : Regime) (W : ℝ≥0 → Ω → ℝ) (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  φ (W t ω) - φ (W 0 ω) - ∫ u in (0 : ℝ)..(t : ℝ), R.generator φ (W u.toNNReal ω)

private lemma adapted_compensated (R : Regime) (ha : StronglyAdapted ℱ W)
    (hc : ∀ ω, Continuous fun t => W t ω) (hf : ContDiff ℝ 2 φ) :
    StronglyAdapted ℱ (R.compensated W φ) := by
  have hg := R.continuous_generator hf
  have h : StronglyAdapted ℱ (fun t ω => R.generator φ (W t ω)) :=
    fun t => hg.comp_stronglyMeasurable (ha t)
  have hp := (h.isStronglyProgressive_of_continuous (fun ω => hg.comp (hc ω))).isProgressive
  intro t
  exact ((hf.continuous.comp_stronglyMeasurable (ha t)).sub
    (hf.continuous.comp_stronglyMeasurable (ha.stronglyMeasurable_le zero_le))).sub
      ((IsProgressive.adapted_timeIntegral hp).stronglyAdapted t)

private lemma integrable_compensated (R : Regime) (ha : StronglyAdapted ℱ W)
    (hc : ∀ ω, Continuous fun t => W t ω) (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1)
    (hf : ContDiff ℝ 2 φ) (t : ℝ≥0) : Integrable (R.compensated W φ t) P := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨B, _, hb, _⟩ := R.active_bound hf
  refine Integrable.of_bound
    (R.adapted_compensated ha hc hf).stronglyMeasurable.aestronglyMeasurable
    (C + C + B * volume.real (Set.Ioc (0 : ℝ) t)) (.of_forall fun ω => ?_)
  rw [compensated, intervalIntegral.integral_of_le t.coe_nonneg]
  refine (norm_sub_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add (hC _ (hw ..)) (hC _ (hw ..)))) ?_)
  simpa only [Measure.real, Measure.restrict_apply_univ] using
    (norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc (0 : ℝ) t))
      (f := fun u => R.generator φ (W u.toNNReal ω)) (C := B)
      (.of_forall fun _ => hb _ (hw ..)))

private lemma compensated_sub (R : Regime) (hc : ∀ ω, Continuous fun t => W t ω)
    (hf : ContDiff ℝ 2 φ) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    R.compensated W φ t ω - R.compensated W φ s ω =
      φ (W t ω) - φ (W s ω) -
        ∫ u in Set.Ioc (s : ℝ) t, R.generator φ (W u.toNNReal ω) := by
  have hi : Continuous (fun u : ℝ => R.generator φ (W u.toNNReal ω)) :=
    (R.continuous_generator hf).comp ((hc ω).comp (by fun_prop))
  rw [compensated, compensated, ← intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hi.intervalIntegrable (0 : ℝ) s) (hi.intervalIntegrable s t)
  rw [← he]
  ring

private lemma weighted_iff (R : Regime) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1)
    (hf : ContDiff ℝ 2 φ) {s t : ℝ≥0} (hst : s ≤ t)
    {H : Ω → ℝ} (hH : Measurable H) {A : ℝ} (ha : ∀ ω, ‖H ω‖ ≤ A) :
    ((∫ ω, H ω * (R.compensated W φ t ω - R.compensated W φ s ω) ∂P) = 0) ↔
      (∫ ω, H ω * (φ (W t ω) - φ (W s ω)) ∂P) =
        ∫ u in Set.Ioc (s : ℝ) t, ∫ ω, H ω * R.generator φ (W u.toNNReal ω) ∂P := by
  let Y (u : ℝ) (ω : Ω) := R.generator φ (W u.toNNReal ω)
  have hy : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω =>
      (R.continuous_generator hf).comp ((hc ω).comp (by fun_prop)))
      (fun _ => (R.continuous_generator hf).measurable.comp (hm _))
  obtain ⟨B, _, hb, _⟩ := R.active_bound hf
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hA : 0 ≤ A := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (norm_nonneg _).trans (ha ω)
  have hi : Integrable (Function.uncurry fun ω u => H ω * Y u ω)
      (P.prod (volume.restrict (Set.Ioc (s : ℝ) t))) := by
    refine Integrable.of_bound ((hH.comp measurable_fst).mul
      (hy.comp measurable_swap)).aestronglyMeasurable (A * B) (.of_forall fun p => ?_)
    rw [Function.uncurry_apply_pair, norm_mul]
    exact mul_le_mul (ha _) (hb _ (hw ..)) (norm_nonneg _) hA
  have hi' : Integrable (fun ω => ∫ u in Set.Ioc (s : ℝ) t, H ω * Y u ω) P :=
    hi.integral_prod_left
  have he (u) : Integrable (fun ω => φ (W u ω)) P :=
    Integrable.of_bound (hf.continuous.measurable.comp (hm u)).aestronglyMeasurable C
      (.of_forall fun ω => hC _ (hw ..))
  have he' : Integrable (fun ω => H ω * (φ (W t ω) - φ (W s ω))) P :=
    ((he t).sub (he s)).bdd_mul hH.aestronglyMeasurable (.of_forall ha)
  rw [← integral_integral_swap hi, ← sub_eq_zero
    (a := ∫ ω, H ω * (φ (W t ω) - φ (W s ω)) ∂P), ← integral_sub he' hi']
  simp only [compensated_sub R hc hf hst, mul_sub, Y, integral_const_mul]

/-- For a probability law and a process with measurable evaluations and continuous
paths in the unit interval, the limiting expectation equations imply the prescribed
martingale problem in the natural filtration. -/
theorem Equations.solution (he : R.Equations P W) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) (hw : ∀ t ω, W t ω ∈ Set.Icc (0 : ℝ) 1) :
    IsGillespieWrightFisherSolution R.m R.sp R.sm R.vp R.vm R.θp R.θm
      (Filtration.natural W (fun t => (hm t).stronglyMeasurable)) P W := by
  have ha := Filtration.stronglyAdapted_natural (u := W) (fun t => (hm t).stronglyMeasurable)
  refine ⟨hw, hc, ha, fun φ hf => martingale_of_observations _
    (R.adapted_compensated ha hc hf) (R.integrable_compensated ha hc hw hf) ?_⟩
  intro s t hst ι _ r G hr hg
  obtain ⟨A, hA⟩ := continuous_cube_bound hg
  exact (R.weighted_iff hm hc hw hf hst
    (H := fun ω => G (fun i => W (r i) ω))
    (hg.measurable.comp (measurable_pi_iff.mpr fun _ => hm _))
    (fun ω => hA _ fun _ => hw ..)).mpr (he hr hg hst hf)

/-- Any solution of the martingale problem on a probability space satisfies the
limiting expectation equations, regardless of the choice of filtration. -/
theorem equations_of_solution (h :
    IsGillespieWrightFisherSolution R.m R.sp R.sm R.vp R.vm R.θp R.θm ℱ P W) :
    R.Equations P W := by
  obtain ⟨hw, hc, ha, hm⟩ := h
  intro ι _ r G s t φ hr hg hst hf
  let H (ω : Ω) := G (fun i => W (r i) ω)
  have hH : Measurable[ℱ s] H := by
    let : MeasurableSpace Ω := ℱ s
    exact hg.measurable.comp (measurable_pi_iff.mpr fun i => ha.adapted.measurable_le (hr i))
  obtain ⟨A, hA⟩ := continuous_cube_bound hg
  have hb : ∀ ω, ‖H ω‖ ≤ A := fun ω => hA _ fun _ => hw ..
  apply (R.weighted_iff (fun _ => ha.adapted.measurable) hc hw hf hst
    (hH.mono (ℱ.le _) le_rfl) hb).mp
  have h : Martingale (R.compensated W φ) ℱ P := hm φ hf
  have hi (u) := (h.integrable u).bdd_mul (hH.mono (ℱ.le _) le_rfl).aestronglyMeasurable
    (.of_forall hb)
  have he := condExp_mul_of_stronglyMeasurable_left hH.stronglyMeasurable
    (show Integrable (H * R.compensated W φ t) P from hi t) (h.integrable t)
  simp only [mul_sub]
  rw [integral_sub (hi t) (hi s), sub_eq_zero]
  change (∫ ω, (H * R.compensated W φ t) ω ∂P) = _
  rw [← integral_condExp (ℱ.le s), integral_congr_ae he]
  apply integral_congr_ae
  filter_upwards [h.condExp_ae_eq hst] with ω hω
  rw [Pi.mul_apply, hω]

/-- For any regime `R` and sequence of capacities tending to infinity, there exist a strictly
increasing subsequence of indices, a probability space in the lowest universe, a filtration,
and a process solving the Gillespie–Wright–Fisher martingale problem for that filtration
with initial law `R.ρ`. Along the subsequence, all localized finite observations converge in
distribution to those of this process. -/
theorem subsequence_solution (R : Regime) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ (l : ℕ → ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 ‹_›) (W : ℝ≥0 → Ω → ℝ), StrictMono l ∧
      IsGillespieWrightFisherSolution R.m R.sp R.sm R.vp R.vm R.θp R.θm ℱ P W ∧
      P.map (W 0) = R.ρ ∧ R.FiniteConvergence (k ∘ l) P W := by
  obtain ⟨l, Ω, m, P, hp, W, hl, hm, hc, hw, h⟩ := R.subsequence_continuous hk
  have ht := hk.comp hl.tendsto_atTop
  exact ⟨l, Ω, m, P, hp, _, W, hl, Equations.solution (h.equations ht hw) hm hc hw, h.initial ht, h⟩

end

end MathlibExt.Probability.LogisticBranching.Regime
