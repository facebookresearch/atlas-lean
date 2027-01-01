/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.InfinitelyDivisible
public import MathlibExt.Probability.ProbabilityGeneratingFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import MathlibExt.MeasureTheory.Measure.LaplaceDeterminacy

/-!
# Generating functions for a random number of families

A control law `μ` gives the number of families. Summing independent family sizes of law `ν`
gives the distribution `μ.bind ν.convPow`. Its generating function is a composition. We also
need this outside the unit interval for offspring with all exponential moments.
-/

public section

namespace Domains.Biology.PopulationDynamics.ControlledBranching

open MeasureTheory ProbabilityTheory MathlibExt.Probability Set
open scoped ENNReal

/-- A random sum with count law `μ` and independent summands of law `ν` has total mass one
when both laws are probabilities on the nonnegative integers. -/
theorem compound_probability (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (μ.bind ν.convPow) :=
  isProbabilityMeasure_bind measurable_from_nat.aemeasurable
    (ae_of_all _ fun k => Measure.isProbabilityMeasure_convPow k)

/-- Two finite measures on the nonnegative integers with the same generating function on
`[0,1]` coincide. -/
theorem eq_of_pgf {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s ∈ Icc (0 : ℝ) 1, pgf id μ s = pgf id ν s) : μ = ν := by
  let f := fun n : ℕ => (n : ℝ)
  have hf : MeasurableEmbedding f :=
    (continuous_of_discreteTopology (f := f)).measurableEmbedding Nat.cast_injective
  have supp (ρ : Measure ℕ) : (ρ.map f) (Iio 0) = 0 := by
    rw [hf.map_apply, show f ⁻¹' Iio 0 = ∅ by ext n; simp [f], measure_empty]
  apply hf.map_injective
  refine ext_of_forall_integral_exp_neg_natCast_mul_eq (supp μ) (supp ν) fun n => ?_
  rw [hf.integral_map, hf.integral_map]
  have e (k : ℕ) : Real.exp (-((n : ℝ) * f k)) = Real.exp (-(n : ℝ)) ^ k := by
    rw [← Real.exp_nat_mul, mul_neg, mul_comm]
  simp_rw [e]
  exact h _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by simp)⟩

private lemma lintegral_pow (ν : Measure ℕ) [SFinite ν] (s : ℝ≥0∞) (n : ℕ) :
    ∫⁻ k, s ^ k ∂ν.convPow n = (∫⁻ k, s ^ k ∂ν) ^ n := by
  induction n with
  | zero => simp [Measure.convPow_zero]
  | succ n ih =>
    rw [Measure.convPow_succ, Measure.lintegral_conv measurable_from_nat, pow_succ, ← ih]
    simp_rw [pow_add, lintegral_const_mul _ measurable_from_nat]
    rw [lintegral_mul_const _ measurable_from_nat]

private lemma pgf_real (ν : Measure ℕ) {s : ℝ} (hs : 0 ≤ s) :
    pgf id ν s = (∫⁻ k, ENNReal.ofReal s ^ k ∂ν).toReal := by
  simp_rw [← ENNReal.ofReal_pow hs]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun k => pow_nonneg hs k)
    measurable_from_nat.aestronglyMeasurable

/-- For an s-finite measure `ν`, the generating function of its `n`-fold convolution power
at a nonnegative real argument is the `n`th power of the generating function. A divergent
real integral uses the value zero. -/
theorem pgf_convPow (ν : Measure ℕ) [SFinite ν] (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    pgf id (ν.convPow n) s = pgf id ν s ^ n := by
  rw [pgf_real _ hs, lintegral_pow, ENNReal.toReal_pow, pgf_real _ hs]

/-- For a measure `μ` and an s-finite measure `ν` on counts, the generating function of
`μ.bind ν.convPow` is the composition of their generating functions at every `s ≥ 0`
where `k ↦ s ^ k` is integrable under `ν`. -/
theorem pgf_compound (μ ν : Measure ℕ) [SFinite ν] {s : ℝ} (hs : 0 ≤ s)
    (hi : Integrable (fun k : ℕ => s ^ k) ν) :
    pgf id (μ.bind ν.convPow) s = pgf id μ (pgf id ν s) := by
  have hn : 0 ≤ pgf id ν s := integral_nonneg fun k => pow_nonneg hs k
  have he : ENNReal.ofReal (pgf id ν s) = ∫⁻ k, ENNReal.ofReal s ^ k ∂ν := by
    simp_rw [← ENNReal.ofReal_pow hs]
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun k => pow_nonneg hs k)
  rw [pgf_real _ hs, Measure.lintegral_bind measurable_from_nat.aemeasurable
    measurable_from_nat.aemeasurable, pgf_real _ hn, he]
  simp_rw [lintegral_pow]

/-- A count law splits into `n` independent, identically distributed counts if it is the
`n`-fold convolution of a probability law on the nonnegative integers. -/
@[expose] def Splits (n : ℕ) (μ : Measure ℕ) : Prop :=
  ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ μ = ν.convPow n

/-- When the number of summands splits into `n` i.i.d. counts, the random sum of independent
family sizes with common probability distribution `ν` also splits into `n` i.i.d. counts. -/
theorem Splits.compound {n : ℕ} {μ : Measure ℕ} (h : Splits n μ)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] : Splits n (μ.bind ν.convPow) := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  have := Measure.isProbabilityMeasure_convPow (ν := ρ) n
  have hsum := compound_probability ρ ν
  have := compound_probability (ρ.convPow n) ν
  have := Measure.isProbabilityMeasure_convPow (ν := ρ.bind ν.convPow) n
  refine ⟨ρ.bind ν.convPow, hsum, eq_of_pgf fun s hs => ?_⟩
  have hi := integrable_pow_of_abs_le_one (μ := ν) measurable_id
    (show |s| ≤ 1 by rw [abs_of_nonneg hs.1]; exact hs.2)
  rw [pgf_compound _ _ hs.1 hi, pgf_convPow _ _ hs.1, pgf_compound _ _ hs.1 hi]
  exact pgf_convPow ρ n (integral_nonneg fun k => pow_nonneg hs.1 k)

/-- A random sum with an infinitely divisible count and any common probability law for
independent family sizes on the nonnegative integers is infinitely divisible. -/
theorem compound_infinitelyDivisible {μ : Measure ℕ} (h : μ.IsInfinitelyDivisible)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] : (μ.bind ν.convPow).IsInfinitelyDivisible :=
  fun n hn => Splits.compound (n := n) (μ := μ) (h n hn) ν

end Domains.Biology.PopulationDynamics.ControlledBranching
