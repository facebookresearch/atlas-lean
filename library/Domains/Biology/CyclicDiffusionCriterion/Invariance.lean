/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Lags
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Invariance of occupation limits

On a compact family of candidate limits one can choose countably many pairs of a time and
a continuous payoff detecting failure of invariance. Indeed, each such failure gives an open
neighborhood by the Feller property. We can therefore impose the lag estimates simultaneously.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {t : ℝ≥0}

/-- At positive time, integrating a measurable real function against the occupation law
is the normalized time integral, with the Bochner integral convention on both sides. -/
public theorem occupation_integral (ω : Trajectory) (ht : 0 < t) {f : State → ℝ}
    (hf : Measurable f) : (∫ x, f x ∂(occupationMeasure ω t : Measure State)) =
      (∫ r in (0 : ℝ)..(t : ℝ), f (ω r.toNNReal)) / (t : ℝ) := by
  let m : FiniteMeasure State := ⟨Measure.map (fun s : ℝ => ω s.toNNReal)
    (volume.restrict (Ioc (0 : ℝ) (t : ℝ))), by infer_instance⟩
  have hm : Measurable (fun s : ℝ => ω s.toNNReal) :=
    (ω.continuous.comp continuous_real_toNNReal).measurable
  have em : (m : Measure State) univ = ENNReal.ofReal (t : ℝ) := by
    change Measure.map _ _ univ = _
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero]
  have h₀ : m ≠ 0 := by
    intro h
    rw [h, FiniteMeasure.toMeasure_zero, FunLike.coe_zero, Pi.zero_apply] at em
    exact (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr ht)).ne' em.symm
  change (∫ x, f x ∂(m.normalize : Measure State)) = _
  rw [← m.average_eq_integral_normalize h₀, MeasureTheory.average_eq, measureReal_def, em,
    ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul, intervalIntegral.integral_of_le t.coe_nonneg]
  change _ * (∫ y, f y ∂Measure.map _ _) = _
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable, div_eq_inv_mul]

/-- Continuous real functions are integrable against the occupation law at positive time. -/
public theorem occupation_integrable (ω : Trajectory) (ht : 0 < t) {f : State → ℝ}
    (hf : Continuous f) : Integrable f (occupationMeasure ω t : Measure State) := by
  let m : FiniteMeasure State := ⟨Measure.map (fun s : ℝ => ω s.toNNReal)
    (volume.restrict (Ioc (0 : ℝ) (t : ℝ))), by infer_instance⟩
  have h : Continuous (fun s : ℝ => ω s.toNNReal) := ω.continuous.comp continuous_real_toNNReal
  have h₀ : m ≠ 0 := by
    intro he
    have e : (m : Measure State) univ = ENNReal.ofReal (t : ℝ) := by
      change Measure.map _ _ univ = _
      rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [he, FiniteMeasure.toMeasure_zero, FunLike.coe_zero, Pi.zero_apply] at e
    exact (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr ht)).ne' e.symm
  change Integrable f (m.normalize : Measure State)
  rw [m.toMeasure_normalize_eq_of_ne_zero h₀]
  apply Integrable.smul_measure_nnreal
  exact (integrable_map_measure hf.aestronglyMeasurable h.measurable.aemeasurable).mpr
    ((hf.comp h).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

/-- Integrate a bounded continuous test against the image of a probability measure under a
Markov transition, by `Kernel.integral_comp`. -/
public theorem forecast_integral [IsMarkovKernel P] (s : ℝ≥0) (ν : ProbabilityMeasure State)
    (f : BoundedContinuousFunction State ℝ) :
    (∫ z, f z ∂(transition P s ∘ₘ (ν : Measure State))) =
      ∫ x, forecast P s f x ∂(ν : Measure State) := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp (f.integrable _),
    Kernel.const_apply]
  rfl

private theorem shift (hp : IsKolmogorovDiffusion d P) (s : ℝ≥0)
    (f : BoundedContinuousFunction State ℝ) (ω : Trajectory) (ht : 0 < t) :
    let ν := (occupationMeasure ω t : Measure State)
    |(∫ y, f y ∂ν) - ∫ y, forecast P s f y ∂ν| ≤
      (2 * ‖f‖ * s + |lagError P s f ω t|) / (t : ℝ) := by
  intro ν
  let F := fun r : ℝ => f (ω r.toNNReal)
  let G := fun r : ℝ => forecast P s f (ω r.toNNReal)
  let H := fun r : ℝ => f (ω (r.toNNReal + s))
  have cF : Continuous F := f.continuous.comp (ω.continuous.comp continuous_real_toNNReal)
  have cG : Continuous G := (hp.feller s f).comp (ω.continuous.comp continuous_real_toNNReal)
  have cH : Continuous H := f.continuous.comp (ω.continuous.comp
    (continuous_real_toNNReal.add continuous_const))
  have hH : (∫ r in (0 : ℝ)..(t : ℝ), H r) = ∫ r in (s : ℝ)..(t : ℝ) + s, F r := by
    have hshift := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (t : ℝ))
      (f := F) (s : ℝ)
    rw [zero_add] at hshift
    rw [← hshift]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    have e : (r + (s : ℝ)).toNNReal = r.toNNReal + s := by
      exact NNReal.coe_injective (by simp [Real.coe_toNNReal _ hr.1,
        Real.coe_toNNReal _ (add_nonneg hr.1 s.coe_nonneg)])
    simp only [F, H, e]
  have bound (u : ℝ) : |∫ r in u..u + s, F r| ≤ ‖f‖ * s := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖)
      (fun _ _ => f.norm_coe_le_norm _)).trans_eq ?_
    rw [add_sub_cancel_left, abs_of_nonneg s.coe_nonneg]
  have he : (∫ r in (0 : ℝ)..(t : ℝ), F r) - (∫ r in (0 : ℝ)..(t : ℝ), G r) =
      ((∫ r in (0 : ℝ)..(s : ℝ), F r) - (∫ r in (t : ℝ)..(t : ℝ) + s, F r)) +
        lagError P s f ω t := by
    change _ = _ + ∫ r in (0 : ℝ)..(t : ℝ), H r - G r
    rw [intervalIntegral.integral_sub (cH.intervalIntegrable _ _) (cG.intervalIntegrable _ _), hH]
    have j (a : ℝ) := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (cF.intervalIntegrable (0 : ℝ) a) (cF.intervalIntegrable a ((t : ℝ) + s))
    linarith [j t, j s]
  unfold ν
  rw [occupation_integral ω ht f.continuous.measurable,
    occupation_integral ω ht (f := forecast P s f) (hp.feller s f).measurable, ← sub_div, abs_div,
    abs_of_nonneg t.coe_nonneg]
  change |(∫ r in (0 : ℝ)..(t : ℝ), F r) - ∫ r in (0 : ℝ)..(t : ℝ), G r| / _ ≤ _
  rw [he]
  apply div_le_div_of_nonneg_right _ t.coe_nonneg
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
  have h₀ := bound 0
  rw [zero_add] at h₀
  linarith [bound t]

private theorem transfer (hp : IsKolmogorovDiffusion d P) {s : ℝ≥0}
    {f : BoundedContinuousFunction State ℝ} {G : Set Trajectory}
    (hg : Sublinear G (lagError P s f)) {ω : ℕ → Trajectory} {t : ℕ → ℝ≥0}
    {ν : ProbabilityMeasure State} (hw : ∀ n, ω n ∈ G) (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν)) :
    (∫ y, f y ∂(ν : Measure State)) = ∫ y, forecast P s f y ∂(ν : Measure State) := by
  have := hp.probability
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (forecast P s f)
    (hp.feller s f) ‖f‖ (forecast_bound _ _)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hv
  have hr := (hg.limit hw ht).abs
  rw [abs_zero] at hr
  have hc := (tendsto_const_nhds (x := 2 * ‖f‖ * (s : ℝ))).div_atTop
    (NNReal.tendsto_coe_atTop.mpr ht)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  have hu := hc.add hr
  rw [zero_add] at hu
  refine le_antisymm (le_of_tendsto_of_tendsto ((h f).sub (h g)).abs hu ?_) (abs_nonneg _)
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [abs_div, abs_of_nonneg (t n).coe_nonneg, ← add_div]
  exact shift hp s f (ω n) hn

/-- For any compact family `K` of probabilities, outside a uniformly small exceptional set
of paths, every weak limit in `K` of occupation measures along a sequence of these paths at
times tending to infinity is invariant. This holds for any Kolmogorov diffusion and set of
starting states. -/
public theorem typical_invariance (hp : IsKolmogorovDiffusion d P)
    {K : Set (ProbabilityMeasure State)} (hk : IsCompact K) (A : Set State) :
    Typical P A (fun G => ∀ (ω : ℕ → Trajectory) (t : ℕ → ℝ≥0) (ν : ProbabilityMeasure State),
      (∀ n, ω n ∈ G) → Tendsto t atTop atTop → ν ∈ K →
      Tendsto (fun n => occupationMeasure (ω n) (t n)) atTop (𝓝 ν) → IsInvariant P ν) := by
  have := hp.probability
  let _ := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure State)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let I := ℝ≥0 × BoundedContinuousFunction State ℝ
  let U (i : I) := {ν : K | (∫ z, i.2 z ∂(ν.val : Measure State)) ≠
    ∫ z, forecast P i.1 i.2 z ∂(ν.val : Measure State)}
  have ho (i : I) : IsOpen (U i) := by
    let g := BoundedContinuousFunction.ofNormedAddCommGroup (forecast P i.1 i.2)
      (hp.feller _ _) ‖i.2‖ (forecast_bound _ _)
    have h (f : BoundedContinuousFunction State ℝ) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        (continuous_subtype_val (p := (· ∈ K)))
    exact isOpen_ne_fun (h i.2) (h g)
  let B := {ν : K | ¬ IsInvariant P ν.val}
  have hb : B ⊆ ⋃ i, U i := by
    intro ν hν
    by_contra h
    apply hν
    intro t
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [forecast_integral]
    exact Eq.symm (Classical.byContradiction fun he => h (mem_iUnion.mpr ⟨(t, f), he⟩))
  obtain ⟨J, hj, hj'⟩ := (HereditarilyLindelofSpace.isLindelof B).elim_countable_subcover U ho hb
  have : Countable J := hj.to_subtype
  have h := Typical.all (fun i : J => typical_lag hp i.val.1 i.val.2 A)
  refine h.mono fun G hg ω t ν hw ht hν hv => ?_
  by_contra hne
  have hm := hj' (show (⟨ν, hν⟩ : K) ∈ B from hne)
  obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp hm
  exact he (transfer hp (hg ⟨i, hi⟩) hw ht hv)

end WantedExt.Biology.StochasticRockPaperScissorsWanted
