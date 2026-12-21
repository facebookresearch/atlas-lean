/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.IndividualVaccinationTiming
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constructing the finite-capacity clock from an exogenous susceptible fraction

This constructs a minimizer for the **right-derivative variant** of Appendix C, Theorem 1.
Equation (21) asks for differentiability; even with a constant susceptible pool, the stopped
CDF can have a positive left derivative and zero right derivative at an interior cutoff.
For this right-derivative class, the favorable case has a unique crossing and a unique
minimizing law.

While the susceptible fraction `S` is positive, the remaining fraction under full capacity is
`exp (-(∫ y in 0..t, u / S y))`. At depletion it extends by zero because
the cumulative capacity diverges. Here and throughout, `S` is the exogenous susceptible
fraction, not a vaccine inventory. Laguzet–Turinici, arXiv:2410.03567, Appendix C,
Theorem 1, equations (21)–(23). The divergence is an explicit input about the susceptible curve;
no property of an individual strategy or of its cost is assumed.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped NNReal

namespace Domains.Biology.Epidemiology.IndividualVaccinationTiming

/-- `∫ y in 0..t, u / S y`, the cumulative individual capacity before depletion.
Division by zero is totalized to zero; a non-interval-integrable rate gives interval integral
zero, not the improper limit at depletion. The construction uses that limit separately. -/
noncomputable def cumulativeCapacity (u : ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in 0..t, u / S y

/-- Inputs for (21): `u` is the capacity and `S` the susceptible fraction, not a vaccine stock.
The fields require `0 < u`, `S` continuous and antitone on `ℝ`, `0 < S 0`, `0 ≤ S t` for
every real `t`, and, at every `z` with `S z = 0`, `cumulativeCapacity u S x → ∞` as `x → z`
within `{x | 0 < S x}`. Extend the continuous nonincreasing curve to negative times by its
initial value if needed. The last field records the divergence `∫ u / S → ∞` from the proof
of Theorem 1 on approach to finite depletion through positive `S`. An upper bound on `S` is
not needed. -/
structure CapacityInputs where
  u : ℝ
  positive : 0 < u
  S : ℝ → ℝ
  continuous : Continuous S
  decreasing : Antitone S
  initial : 0 < S 0
  nonneg : ∀ t, 0 ≤ S t
  diverges : ∀ z, S z = 0 → Tendsto (cumulativeCapacity u S) (𝓝[{x | 0 < S x}] z) atTop

/-- On a compact interval ending before depletion the capacity rate is integrable. -/
lemma integrable_capacity (A : CapacityInputs) {t : ℝ} (ht : 0 < A.S t) :
    IntervalIntegrable (fun x ↦ A.u / A.S x) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div A.continuous.continuousOn
  intro x hx
  have hmax : 0 < A.S (max 0 t) := by
    rcases le_total 0 t with h | h
    · simpa [max_eq_right h] using ht
    · simpa [max_eq_left h] using A.initial
  exact (hmax.trans_le (A.decreasing hx.2)).ne'

/-- Before depletion, the derivative of cumulative capacity is the capacity rate. -/
lemma deriv_capacity (A : CapacityInputs) {t : ℝ} (ht : 0 < A.S t) :
    HasDerivAt (cumulativeCapacity A.u A.S) (A.u / A.S t) t :=
  intervalIntegral.integral_hasDerivAt_right (integrable_capacity A ht)
    ((measurable_const.div A.continuous.measurable).stronglyMeasurable.stronglyMeasurableAtFilter)
    (continuousAt_const.div A.continuous.continuousAt ht.ne')

/-- The remaining fraction under full capacity is `exp (-(∫ y in 0..t, u/S y))`
when `S t > 0`, and zero otherwise. This uses no interval-integral value after depletion. -/
noncomputable def capacitySurvival (A : CapacityInputs) (t : ℝ) : ℝ :=
  if 0 < A.S t then Real.exp (-cumulativeCapacity A.u A.S t) else 0

/-- The full-capacity remaining fraction extends continuously across depletion. -/
lemma survival_continuous (A : CapacityInputs) : Continuous (capacitySurvival A) := by
  apply continuous_if' (f := fun t ↦ Real.exp (-cumulativeCapacity A.u A.S t))
  · intro z hz
    have hz' : ¬ 0 < A.S z := fun hp ↦ hz.2 (by
      rwa [(isOpen_lt continuous_const A.continuous).interior_eq])
    simpa only [ite_eq_right hz', Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (A.diverges z (le_antisymm (not_lt.mp hz') (A.nonneg z)))
  · intro z hz
    have hz' : ¬ 0 < A.S z := fun hp ↦ hz.2 (by
      rwa [(isOpen_lt continuous_const A.continuous).interior_eq])
    simp [hz', tendsto_const_nhds]
  · intro t ht
    exact (Real.continuous_exp.continuousAt.comp
      (deriv_capacity A ht).continuousAt.neg).continuousWithinAt
  · exact continuousOn_const

/-- Construct the capacity clock from the susceptible curve and rate bound: the `Capacity`
with `u := A.u`, `S := A.S` and `survival := capacitySurvival A`, whose other fields are
proved from those of `A`. No solution of the individual control problem or of the
maximal-rate ODE is an input. -/
noncomputable def CapacityInputs.toCapacity (A : CapacityInputs) : Capacity where
  u := A.u
  positive := A.positive
  S := A.S
  initial_pos := A.initial
  earlier := fun _ h hs ↦ hs.trans_le (A.decreasing h)
  nonneg := fun x _ ↦ A.nonneg x
  survival := capacitySurvival A
  initial := by simp [capacitySurvival, A.initial, cumulativeCapacity]
  continuous := survival_continuous A
  decreasing := by
    intro x hx y hy hxy
    by_cases hs : 0 < A.S y
    · have hxs := hs.trans_le (A.decreasing hxy)
      simp only [capacitySurvival, ite_eq_left hs, ite_eq_left hxs, Real.exp_le_exp, neg_le_neg_iff]
      apply sub_nonneg.mp
      rw [cumulativeCapacity, cumulativeCapacity, intervalIntegral.integral_interval_sub_left
        (integrable_capacity A hs) (integrable_capacity A hxs)]
      exact intervalIntegral.integral_nonneg_of_forall hxy
        fun t ↦ div_nonneg A.positive.le (A.nonneg t)
    · by_cases hxs : 0 < A.S x <;> simp [capacitySurvival, hs, hxs, Real.exp_nonneg]
  remaining := by
    intro x _
    by_cases hs : 0 < A.S x <;> simp [capacitySurvival, hs, Real.exp_nonneg]
  live := by intro x _; by_cases hs : 0 < A.S x <;> simp [capacitySurvival, hs, Real.exp_pos]
  ode := by
    intro x _ hx
    have he : capacitySurvival A =ᶠ[𝓝 x] fun t ↦ Real.exp (-cumulativeCapacity A.u A.S t) :=
      (show ∀ᶠ t in 𝓝 x, 0 < A.S t from
        (isOpen_lt continuous_const A.continuous).mem_nhds hx).mono fun t ht ↦ ite_eq_left ht
    rw [he.eq_of_nhds]
    apply HasDerivAt.hasDerivWithinAt
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa [mul_comm] using (deriv_capacity A hx).neg.exp

/-- For given risk and capacity inputs with `0 < i`, `0 < v` and `v < i*q`, there is
a unique positive `θ` with residual risk `v/i`. The law stopped at `θ` is right-derivative
admissible (`BoundedLaw A.u A.S`) and is the unique minimizer of (4) in the right-derivative
class. Its right derivative is `(u/S x)*(1-C x)` for `0 ≤ x < θ` with `S x > 0`, and it
schedules no mass after `θ`. This variant of Theorem 1c permits a corner, unlike the
ordinary derivative in (21). -/
theorem bounded_optimum_from_pool (R : Risk) (A : CapacityInputs) {i v : ℝ}
    (hi : 0 < i) (hv : 0 < v) (h : v < i * R.q) :
    ∃ θ : ℝ≥0, 0 < θ ∧ (∀ t, residual R t = v / i ↔ t = θ) ∧
      BoundedLaw A.u A.S (stopped A.toCapacity θ) ∧
      (∀ μ, BoundedLaw A.u A.S μ →
        ((∀ ν, BoundedLaw A.u A.S ν → cost R i v μ ≤ cost R i v ν) ↔
          μ = stopped A.toCapacity θ)) ∧
      (∀ x : ℝ, 0 ≤ x → x < θ → 0 < A.S x →
        HasDerivWithinAt (scheduledBy (stopped A.toCapacity θ))
          (A.u / A.S x * (1 - scheduledBy (stopped A.toCapacity θ) x)) (Ici x) x) ∧
      (∀ᵐ t ∂stopped A.toCapacity θ, t ≤ θ) := by
  obtain ⟨θ, hθ, huniq, hb, hmin⟩ := bounded_optimum R A.toCapacity hi hv h
  refine ⟨θ, hθ, huniq, hb, hmin, fun _ hx ht hs ↦ stopped_saturates A.toCapacity hx ht hs, ?_⟩
  exact stopped_ae_le A.toCapacity θ

end Domains.Biology.Epidemiology.IndividualVaccinationTiming
