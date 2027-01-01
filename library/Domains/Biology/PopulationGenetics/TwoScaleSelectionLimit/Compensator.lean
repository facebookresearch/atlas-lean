/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Filtration
import MathlibExt.Probability.SDE.TimeIntegrals

/-!
# Integrated state observables

A continuous state observable is uniformly bounded. Its time integral is continuous along
every path and depends measurably only on the past, for any filtration adapting the path.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Integral of a state observable along the canonical path up to time `t`. -/
@[expose] public def action (F : State → ℝ) (t : ℝ≥0) (p : CPath) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ), F (p u.toNNReal)

variable {F : State → ℝ} (hf : Continuous F)

include hf

/-- A continuous state observable integrated along a continuous path has continuous
primitive by `ProbabilityTheory.continuous_timeIntegral`. -/
public lemma action_continuous (p : CPath) : Continuous (fun t => action F t p) := by
  exact ProbabilityTheory.continuous_timeIntegral (hf.comp p.continuous)

/-- The action increment of a continuous observable over `s ≤ t` is its time integral
over the half-open interval `(s,t]`. -/
public lemma action_sub {s t : ℝ≥0} (hst : s ≤ t) (p : CPath) :
    action F t p - action F s p = ∫ u in Ioc (s : ℝ) t, F (p u.toNNReal) := by
  have hc : Continuous (fun u : ℝ => F (p u.toNNReal)) :=
    hf.comp (p.continuous.comp continuous_real_toNNReal)
  unfold action
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]

omit hf in
/-- For a state observable bounded in norm by `K`, the norm of its action
at time `t` on each path is at most `K * t`. -/
public lemma action_bound {K : ℝ} (hk : ∀ x, ‖F x‖ ≤ K) (t : ℝ≥0) (p : CPath) :
    ‖action F t p‖ ≤ K * t := by
  unfold action
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun _ _ => hk _)).trans_eq
    (by rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)])

/-- For any filtration adapting the coordinate process, the action of a continuous
observable is strongly adapted by `ProbabilityTheory.IsProgressive.adapted_timeIntegral`. -/
public lemma action_adapted {ℱ : Filtration ℝ≥0 (borel CPath)}
    (ha : StronglyAdapted ℱ (fun t (p : CPath) => p t)) : StronglyAdapted ℱ (action F) := by
  have hF : StronglyAdapted ℱ (fun t (p : CPath) => F (p t)) :=
    fun t => hf.comp_stronglyMeasurable (ha t)
  have hp := hF.isStronglyProgressive_of_continuous (fun p => hf.comp p.continuous)
  exact (ProbabilityTheory.IsProgressive.adapted_timeIntegral hp.isProgressive).stronglyAdapted

/-- At each fixed time the action of a continuous observable is integrable under every
finite measure on continuous paths. -/
public lemma action_integrable {μ : Measure CPath} [IsFiniteMeasure μ] (t : ℝ≥0) :
    Integrable (action F t) μ := by
  obtain ⟨K, hk⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound
    (action_adapted hf history_adapted).stronglyMeasurable.aestronglyMeasurable
    (K * t) (Eventually.of_forall (action_bound (fun x => hk x (mem_univ _)) t))

end Domains.Biology.PopulationGenetics.TwoScaleSelection
