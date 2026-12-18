/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Moment-generating bounds for bounded nonnegative variables

A variable taking values in a bounded nonnegative interval has a moment-generating
bound in terms of its mean. For a finite sum of independent variables with a
common bound, the means add in the exponent.

Promoted from this repository's
`FormalizedPapers.TheoreticalComputerScience.NasirEtAl2015.PartialKeyGrouping.UpperBounds`
formalization of Nasir et al., *The Power of Both Choices*, arXiv:1504.00788v1.
-/

open MeasureTheory

namespace ProbabilityTheory

private lemma exp_mul_le_chord {x t M : ℝ} (hM : 0 < M) (hx : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp (t * x) ≤ 1 + (Real.exp (t * M) - 1) / M * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * M))
    (sub_nonneg.mpr ((div_le_one hM).2 hxM)) (div_nonneg hx hM.le)
    (sub_add_cancel 1 (x / M))
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show x / M * (t * M) = t * x by field_simp] at h
  convert h using 1
  ring

/-- The MGF of a measurable variable with values in `[0, M]` is bounded by
`exp (((exp (t * M) - 1) / M) * E[X])` for every real `t` when `0 < M`. -/
public theorem mgf_le_exp_of_nonneg_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {t M : ℝ} (hM : 0 < M) (hb : ∀ ω, 0 ≤ X ω ∧ X ω ≤ M) :
    mgf X μ t ≤ Real.exp ((Real.exp (t * M) - 1) / M * ∫ ω, X ω ∂μ) := by
  have hXi : Integrable X μ := Integrable.of_mem_Icc 0 M hX.aemeasurable (ae_of_all _ hb)
  have hExp : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX.aemeasurable (ae_of_all _ hb)
  let c := (Real.exp (t * M) - 1) / M
  have hCi : Integrable (fun ω => c * X ω) μ := hXi.const_mul c
  calc
    mgf X μ t ≤ ∫ ω, 1 + c * X ω ∂μ :=
      integral_mono hExp ((integrable_const 1).add hCi)
        (fun ω => exp_mul_le_chord hM (hb ω).1 (hb ω).2)
    _ = 1 + c * ∫ ω, X ω ∂μ := by
      rw [integral_add (integrable_const 1) hCi, integral_const_mul]
      simp
    _ ≤ Real.exp (c * ∫ ω, X ω ∂μ) := by
      rw [add_comm]
      exact Real.add_one_le_exp _

/-- The MGF of a finite sum of independent measurable variables in `[0, M]` is bounded by
`exp (((exp (t * M) - 1) / M) * q)` when `0 < M`, `0 ≤ t`, and `q` bounds their total mean. -/
public theorem iIndepFun.mgf_sum_le_exp_of_nonneg_of_le {Ω : Type*} {ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, Measurable (X i)) (s : Finset ι) {t M q : ℝ}
    (hM : 0 < M) (ht : 0 ≤ t) (hb : ∀ i ω, 0 ≤ X i ω ∧ X i ω ≤ M)
    (hq : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ q) :
    mgf (fun ω => ∑ i ∈ s, X i ω) μ t ≤ Real.exp ((Real.exp (t * M) - 1) / M * q) := by
  let : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let c := (Real.exp (t * M) - 1) / M
  have hc : 0 ≤ c :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hM.le))) hM.le
  calc
    mgf (fun ω => ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t := by
      have hsum : (∑ i ∈ s, X i) = (fun ω => ∑ i ∈ s, X i ω) := by
        funext ω
        simp only [Finset.sum_apply]
      rw [← hsum, hindep.mgf_sum hX]
    _ ≤ ∏ i ∈ s, Real.exp (c * ∫ ω, X i ω ∂μ) :=
      Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
        (fun i _ => mgf_le_exp_of_nonneg_of_le (hX i) hM (hb i))
    _ = Real.exp (c * ∑ i ∈ s, ∫ ω, X i ω ∂μ) := by rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (c * q) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq hc)

end ProbabilityTheory
