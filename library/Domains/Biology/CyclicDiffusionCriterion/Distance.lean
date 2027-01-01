/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Restrictions
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Asymptotic differences of transition probabilities

The supremum over continuous tests is lower semicontinuous in the starting pair by the
Feller property. Composition decreases it in time. Its limit is bounded above by the
average of the same limit for the two independently evolved starting states.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

variable {d : KolmogorovData} {P : Kernel State Trajectory} {s t : ℝ≥0}

/-- Continuous tests taking values in the real unit interval. -/
public abbrev Payoff := {f : BoundedContinuousFunction State ℝ // ∀ x, f x ∈ Icc 0 1}

/-- The supremum of the differences of transition expectations of common continuous tests
with values in the unit interval, in the order of the two starting states. -/
@[expose] public def gap (P : Kernel State Trajectory) (t : ℝ≥0) (z : State × State) : ℝ :=
  ⨆ f : Payoff, forecast P t f.val z.1 - forecast P t f.val z.2

/-- Infimum over nonnegative times of the supremum of test differences at each time. -/
@[expose] public def finalGap (P : Kernel State Trajectory) (z : State × State) : ℝ :=
  ⨅ t : ℝ≥0, gap P t z

local instance instPayoffNonempty : Nonempty Payoff := ⟨⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩⟩

/-- The forecast of a unit-interval test belongs to the unit interval for Markov kernels,
by `Convex.integral_mem`. -/
public theorem unit_forecast [IsMarkovKernel P] (t : ℝ≥0) (f : Payoff) (x : State) :
    forecast P t f.val x ∈ Icc 0 1 := by
  exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).integral_mem isClosed_Icc (.of_forall f.property)
    (f.val.integrable (transition P t x))

private theorem bounded [IsMarkovKernel P] (t : ℝ≥0) (z : State × State) :
    BddAbove (range fun f : Payoff => forecast P t f.val z.1 - forecast P t f.val z.2) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact (sub_le_self _ (unit_forecast t f z.2).1).trans (unit_forecast t f z.1).2

/-- For a Markov path kernel the gap bounds the transition expectation difference of each
continuous unit-interval test from above. -/
public theorem forecast_sub_le [IsMarkovKernel P] (t : ℝ≥0) (f : Payoff) (z : State × State) :
    forecast P t f.val z.1 - forecast P t f.val z.2 ≤ gap P t z := by
  exact le_ciSup (bounded t z) f

/-- The gap of a Markov path kernel lies in the unit interval. -/
public theorem gap_mem [IsMarkovKernel P] (t : ℝ≥0) (z : State × State) :
    gap P t z ∈ Icc 0 1 := by
  constructor
  · have h := forecast_sub_le (P := P) t ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩ z
    simpa [forecast] using h
  exact ciSup_le fun f => (sub_le_self _ (unit_forecast t f z.2).1).trans
    (unit_forecast t f z.1).2

/-- For a Kolmogorov diffusion the gap at each time is measurable in the starting pair. -/
public theorem measurable_gap (hp : IsKolmogorovDiffusion d P) (t : ℝ≥0) :
    Measurable (gap P t) := by
  have := hp.probability
  suffices h : LowerSemicontinuous (gap P t) from h.measurable
  exact lowerSemicontinuous_ciSup (bounded t) fun f =>
    (((hp.feller t f.val).comp continuous_fst).sub
      ((hp.feller t f.val).comp continuous_snd)).lowerSemicontinuous

private theorem iterate (hp : IsKolmogorovDiffusion d P) (s t : ℝ≥0) (f : Payoff) (x : State) :
    forecast P (s + t) f.val x = ∫ y, forecast P t f.val y ∂transition P s x := by
  have := hp.probability
  unfold forecast
  rw [transition_add hp, Kernel.integral_comp (f.val.integrable _)]

private theorem decreasing (hp : IsKolmogorovDiffusion d P) (z : State × State) :
    Antitone fun t => gap P t z := by
  have := hp.probability
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  apply ciSup_le
  intro f
  let g : Payoff := ⟨BoundedContinuousFunction.ofNormedAddCommGroup (forecast P u f.val)
    (hp.feller u f.val) ‖f.val‖ (forecast_bound _ _), unit_forecast _ f⟩
  rw [iterate hp s u f, iterate hp s u f]
  exact forecast_sub_le s g z

/-- For a Kolmogorov diffusion the gap at a fixed starting pair tends to its infimum over
nonnegative times. -/
public theorem gap_limit (hp : IsKolmogorovDiffusion d P) (z : State × State) :
    Tendsto (fun t => gap P t z) atTop (𝓝 (finalGap P z)) := by
  have := hp.probability
  exact tendsto_atTop_ciInf (decreasing hp z)
    ⟨0, forall_mem_range.mpr fun t => (gap_mem t z).1⟩

/-- The asymptotic gap of a Markov path kernel is nonnegative and at most every finite-time
value at the same starting pair. -/
public theorem finalGap_bounds [IsMarkovKernel P] (z : State × State) (t : ℝ≥0) :
    0 ≤ finalGap P z ∧ finalGap P z ≤ gap P t z := by
  exact ⟨le_ciInf fun u => (gap_mem u z).1,
    ciInf_le ⟨0, forall_mem_range.mpr fun u => (gap_mem u z).1⟩ t⟩

/-- The asymptotic gap of a diffusion is integrable against every probability on pairs. -/
public theorem integrable_finalGap (hp : IsKolmogorovDiffusion d P)
    (ρ : Measure (State × State)) [IsProbabilityMeasure ρ] : Integrable (finalGap P) ρ := by
  have := hp.probability
  have hm := measurable_of_tendsto_metrizable' atTop (measurable_gap hp)
    (tendsto_pi_nhds.mpr (gap_limit hp))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
  obtain ⟨h, h'⟩ := finalGap_bounds (P := P) z 0
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact h'.trans (gap_mem _ _).2

private theorem joint (hp : IsKolmogorovDiffusion d P) (s t : ℝ≥0) (x y : State) :
    gap P (s + t) (x, y) ≤ ∫ z, gap P t z ∂(transition P s x).prod (transition P s y) := by
  have := hp.probability
  apply ciSup_le
  intro f
  let u := forecast P t f.val
  have hi (x) : Integrable u (transition P s x) :=
    Integrable.of_bound (hp.feller t f.val).aestronglyMeasurable ‖f.val‖
      (.of_forall (forecast_bound _ _))
  have hg : Integrable (gap P t) ((transition P s x).prod (transition P s y)) := by
    refine Integrable.of_bound (measurable_gap hp t).aestronglyMeasurable 1 (.of_forall ?_)
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (gap_mem t z).1]
    exact (gap_mem _ _).2
  have h := integral_mono (((hi x).comp_fst _).sub ((hi y).comp_snd _)) hg
    (fun z => forecast_sub_le t f z)
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((hi x).comp_fst _) ((hi y).comp_snd _), integral_fun_fst, integral_fun_snd,
    probReal_univ, probReal_univ, one_smul, one_smul] at h
  rw [iterate hp s t f, iterate hp s t f]
  exact h

/-- For a Kolmogorov diffusion the asymptotic gap is at most the mean asymptotic gap
after independent transitions from the two starting states for any common time `s`. -/
public theorem finalGap_le_average (hp : IsKolmogorovDiffusion d P) (s : ℝ≥0) (x y : State) :
    finalGap P (x, y) ≤ ∫ z, finalGap P z ∂(transition P s x).prod (transition P s y) := by
  have := hp.probability
  let ρ := (transition P s x).prod (transition P s y)
  have h : Tendsto (fun t => ∫ z, gap P t z ∂ρ) atTop (𝓝 (∫ z, finalGap P z ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun t => (measurable_gap hp t).aestronglyMeasurable) ?_
      (integrable_const _) (.of_forall (gap_limit hp))
    exact .of_forall fun t => .of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gap_mem t z).1]
      exact (gap_mem t z).2
  exact ge_of_tendsto' h fun t => (finalGap_bounds _ (s + t)).2.trans (joint hp s t x y)

end WantedExt.Biology.StochasticRockPaperScissorsWanted
