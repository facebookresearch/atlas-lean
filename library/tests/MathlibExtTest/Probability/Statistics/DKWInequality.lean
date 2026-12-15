/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.DKWInequality
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the Dvoretzky–Kiefer–Wolfowitz inequality with Massart's constant

The hypotheses hold for the coordinates of the infinite product of copies of any law `μ` on `ℝ`,
atoms included, and the inequality then bounds the uniform deviation of their empirical
distribution function from `cdf μ`. For `0 < α < 2`, the inequality gives the distribution-free
confidence
band `F_{n+1}(x) ± √(log (2 / α) / (2 (n + 1)))`, which misses `F` somewhere with probability at
most `α`.
-/

namespace MathlibExt.Probability.Statistics.DKWInequalityTests

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.GlivenkoCantelliWanted
open MathlibExt.Probability.Statistics.DKWInequalityWanted

/-- For every law `μ` on `ℝ`, atoms included, the coordinates `ω ↦ ω i` under the infinite
product of copies of `μ` satisfy the hypotheses, and the distribution function of `X₀` is
`cdf μ`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Measure.infinitePi (fun _ : ℕ => μ) {ω | ∃ x : ℝ, ε <
      |(empiricalCount (fun i (ω : ℕ → ℝ) => ω i) n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) - cdf μ x|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * ε ^ 2)) := by
  have hlaw : ∀ i, (Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω : ℕ → ℝ => ω i) = μ :=
    fun i => Measure.infinitePi_map_eval _ i
  have hcdf : ∀ x, cdf μ x =
      (Measure.infinitePi (fun _ : ℕ => μ) ((fun ω : ℕ → ℝ => ω 0) ⁻¹' Set.Iic x)).toReal := by
    intro x
    rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic, hlaw, cdf_eq_real,
      measureReal_def]
  simp_rw [hcdf]
  have hIndep : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ => ℝ) (P := fun _ : ℕ => μ)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hIdent : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0)
      (Measure.infinitePi (fun _ : ℕ => μ)) (Measure.infinitePi (fun _ : ℕ => μ)) :=
    fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hlaw, hlaw]⟩
  exact measure_exists_abs_empiricalCDF_sub_gt_le (fun i (ω : ℕ → ℝ) => ω i)
    (fun i => measurable_pi_apply i) hIndep hIdent n hε

/-- The confidence band: for iid real observations and `0 < α < 2`, the empirical distribution
function is farther than
`√(log (2 / α) / (2 (n + 1)))` from `F` somewhere with probability at most `α`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    P {ω | ∃ x : ℝ, Real.sqrt (Real.log (2 / α) / (2 * ((n + 1 : ℕ) : ℝ))) <
      |(empiricalCount X n ω x : ℝ) / ((n + 1 : ℕ) : ℝ) - (P (X 0 ⁻¹' Set.Iic x)).toReal|} ≤
      ENNReal.ofReal α := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; exact hα2)
  have hε : 0 < Real.sqrt (Real.log (2 / α) / (2 * ((n + 1 : ℕ) : ℝ))) :=
    Real.sqrt_pos.mpr (by positivity)
  refine (measure_exists_abs_empiricalCDF_sub_gt_le X hMeas hIndep hIdent n hε).trans_eq ?_
  congr 1
  rw [Real.sq_sqrt (by positivity)]
  have h : -2 * ((n + 1 : ℕ) : ℝ) * (Real.log (2 / α) / (2 * ((n + 1 : ℕ) : ℝ))) =
      -Real.log (2 / α) := by
    field_simp
  rw [h, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

end MathlibExt.Probability.Statistics.DKWInequalityTests
