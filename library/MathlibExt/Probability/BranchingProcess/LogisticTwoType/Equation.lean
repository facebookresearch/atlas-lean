/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Reversal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differential equations for weighted moments

Bundle a solution and its law to compare solutions on different probability spaces.
Expectations of continuous tests against bounded continuous functions of finite
observations depend continuously on time. Suppose all observation times are at most
`s ≥ 0`. For a C² test and `t > s`, the derivative at `t` is the weighted expectation
with the generator applied to that test. Hence
the weighted moments satisfy the tridiagonal equations in the chosen coordinate.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

noncomputable section

universe u

/-- A solution on a probability space, with the parameters and initial law of a regime. -/
structure Realization (R : Regime) where
  Ω : Type u
  [space : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  ℱ : Filtration ℝ≥0 space
  W : ℝ≥0 → Ω → ℝ
  solution : IsGillespieWrightFisherSolution R.m R.sp R.sm R.vp R.vm R.θp R.θm ℱ P W
  initial : P.map (W 0) = R.ρ

attribute [instance] Realization.space Realization.prob

namespace Realization

variable {R : Regime} (X : Realization R) {ι : Type} (r : ι → ℝ≥0)
    (G : BoundedContinuousFunction (ι → ℝ) ℝ) {f : ℝ → ℝ}

/-- For every realization `X` of a regime, `X.W t ω` lies in `[0, 1]` for every nonnegative time
`t` and every sample `ω`. -/
lemma mem (t ω) : X.W t ω ∈ Set.Icc (0 : ℝ) 1 := X.solution.1 t ω

/-- For every realization `X` of a regime and every sample `ω`, the path `t ↦ X.W t ω` is
continuous on the nonnegative reals. -/
lemma continuous (ω) : Continuous fun t => X.W t ω := X.solution.2.1 ω

/-- For a realization `X` of a regime and each nonnegative time `t`, `X.W t` is measurable. -/
lemma measurable (t) : Measurable (X.W t) := X.solution.2.2.1.adapted.measurable

/-- Vector of observations of this solution at the indexed times. -/
def vector (r : ι → ℝ≥0) (ω : X.Ω) (i : ι) := X.W (r i) ω

/-- For a realization `X` and any family `r` of nonnegative times, the vector of values of `X.W`
at those times is measurable in the sample. -/
lemma measurable_vector : Measurable (X.vector r) := measurable_pi_iff.mpr fun _ => X.measurable _

/-- Integral of a real test at time `t` multiplied by a bounded continuous function of an
observation vector, extending the process constantly to negative times. The integral uses the
usual zero value for a nonintegrable integrand. -/
def weighted (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, G (X.vector r ω) * f (X.W t.toNNReal ω) ∂X.P

/-- For a realization `X`, finitely many nonnegative times `r`, a bounded continuous weight `G`,
and continuous `f`, the product of `G` on the observation vector and `f` on `X.W` at any
nonnegative time is integrable under `X.P`. -/
lemma integrable_weighted [Finite ι] (hf : Continuous f) (t : ℝ≥0) :
    Integrable (fun ω => G (X.vector r ω) * f (X.W t ω)) X.P := by
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have h : Integrable (fun ω => f (X.W t ω)) X.P :=
    Integrable.of_bound (hf.measurable.comp (X.measurable t)).aestronglyMeasurable C
      (.of_forall fun _ => hc _ (X.mem ..))
  exact h.bdd_mul (G.continuous.measurable.comp (X.measurable_vector r)).aestronglyMeasurable
    (.of_forall fun _ => G.norm_coe_le_norm _)

/-- For a realization `X`, finitely many nonnegative observation times `r`, a bounded continuous
weight `G`, and continuous `f`, the weighted expectation of `f` evaluated at time `t.toNNReal`
is continuous in real `t`. -/
lemma continuous_weighted [Finite ι] (hf : Continuous f) : Continuous (X.weighted r G f) := by
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine continuous_of_dominated
    (fun t => (X.integrable_weighted r G hf t.toNNReal).aestronglyMeasurable)
    (bound := fun _ => ‖G‖ * C) (fun _ => .of_forall fun ω => ?_) (integrable_const _)
    (.of_forall fun ω => continuous_const.mul (hf.comp ((X.continuous ω).comp (by fun_prop))))
  rw [norm_mul]
  exact mul_le_mul (G.norm_coe_le_norm _) (hc _ (X.mem ..)) (norm_nonneg _) (norm_nonneg _)

private lemma weighted_derivative [Finite ι] {s : ℝ≥0} (hr : ∀ i, r i ≤ s) (hf : ContDiff ℝ 2 f)
    {t : ℝ} (ht : (s : ℝ) < t) :
    HasDerivAt (X.weighted r G f) (X.weighted r G (R.generator f) t) t := by
  have h := X.continuous_weighted r G (R.continuous_generator hf)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable (s : ℝ) t) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  refine (hd.const_add (X.weighted r G f s)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  have hu' := s.coe_nonneg.trans hu.le
  have hsu : s ≤ u.toNNReal := by
    change (s : ℝ) ≤ (u.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hu']
    exact hu.le
  have he := Regime.equations_of_solution X.solution hr G.continuous hsu hf
  rw [Real.coe_toNNReal _ hu'] at he
  simp only [mul_sub] at he
  change (∫ ω, G (X.vector r ω) * f (X.W u.toNNReal ω) -
    G (X.vector r ω) * f (X.W s ω) ∂X.P) = _ at he
  rw [integral_sub (X.integrable_weighted r G hf.continuous _)
    (X.integrable_weighted r G hf.continuous _)] at he
  rw [intervalIntegral.integral_of_le hu.le]
  unfold weighted
  rw [Real.toNNReal_coe]
  exact sub_eq_iff_eq_add'.mp he

variable {a : ℝ → ℝ} {H : MomentSystem}

/-- For a realization `X`, nonnegative observation times `r`, and a bounded continuous weight
`G`, if `a` maps `[0, 1]` into itself, the absolute weighted expectation of any natural power of
`a` applied to `X.W` at time `t.toNNReal` is at most `‖G‖`. -/
lemma power_bound (ha : Set.MapsTo a (Set.Icc (0 : ℝ) 1) (Set.Icc 0 1)) (n : ℕ) (t : ℝ) :
    |X.weighted r G (fun y => a y ^ n) t| ≤ ‖G‖ := by
  rw [← Real.norm_eq_abs]
  unfold weighted
  refine (norm_integral_le_of_norm_le_const (C := ‖G‖) ?_).trans (by simp)
  refine .of_forall fun ω => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (ha (X.mem ..)).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (ha (X.mem ..)).1
    (ha (X.mem ..)).2)).trans (G.norm_coe_le_norm _)

/-- Let `X` realize `R`, let `s ≥ 0`, and fix finitely many observation times `0 ≤ r i ≤ s`
and a bounded continuous weight `G`. Let `a` be `C²`. Suppose the generator of `R` on each `a^n`
agrees at every `w` with `H.apply n` on the powers of `a w`. At every real `t > s`, the
derivative of the weighted expectation of `a^n` is `H.apply n` on the sequence of weighted power
expectations at `t`. -/
lemma power_derivative [Finite ι] {s : ℝ≥0} (hr : ∀ i, r i ≤ s) (ha : ContDiff ℝ 2 a)
    (h : ∀ n w, R.generator (fun y => a y ^ n) w = H.apply n (fun j => a w ^ j))
    (n : ℕ) {t : ℝ} (ht : (s : ℝ) < t) :
    HasDerivAt (X.weighted r G (fun y => a y ^ n))
      (H.apply n (fun j => X.weighted r G (fun y => a y ^ j) t)) t := by
  have hi (i : ℕ) := X.integrable_weighted r G (f := fun x => a x ^ i)
    (ha.continuous.pow i) t.toNNReal
  convert X.weighted_derivative r G hr (ha.pow n) ht using 1
  unfold weighted MomentSystem.apply
  simp only [h, MomentSystem.apply]
  rw [← integral_sub' (hi _) (hi _), ← integral_sub' (hi _) (hi _),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add' (((hi _).sub (hi _)).const_mul _) (((hi _).sub (hi _)).const_mul _),
    ← integral_sub _ ((hi _).const_mul _)]
  · exact integral_congr_ae (.of_forall fun ω => by dsimp; ring)
  · exact (((hi _).sub (hi _)).const_mul _).add (((hi _).sub (hi _)).const_mul _)

end Realization

end

end MathlibExt.Probability.LogisticBranching
