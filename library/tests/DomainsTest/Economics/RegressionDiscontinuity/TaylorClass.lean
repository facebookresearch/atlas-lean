/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.RegressionDiscontinuity.TaylorClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Tests for Taylor classes and linear estimators in the regression-discontinuity model -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace DomainsTest.Economics.RegressionDiscontinuity.TaylorClass

open Domains.Economics.RegressionDiscontinuity

/-- For `p = 0` the Taylor polynomial is the empty sum and `|x| ^ 0 = 1`, so the class only bounds
`|g|` by `C` on `X`. -/
theorem taylorClass_zero_eq (C : ℝ) (X : Set ℝ) :
    taylorClass 0 C X = {g | ∀ x ∈ X, |g x| ≤ C} := by
  ext g
  simp [taylorClass]

/-- The sine function, which is no polynomial, belongs to the class of order `1` with constant
`1` on `[0, ∞)`: `|sin x - sin 0| ≤ |x|`. -/
theorem sin_mem_taylorClass : Real.sin ∈ taylorClass 1 1 (Ici 0) := by
  refine ⟨fun j hj => by omega, fun j hj => by omega, fun x _ => ?_⟩
  simpa using Real.abs_sin_le_abs (x := x)

/-- The unit step is a piecewise constant, so it lies in `𝓕_{RDT,1}(0)`. -/
theorem step_mem_rdTaylorClass :
    (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) ∈ rdTaylorClass 1 0 := by
  rw [mem_rdTaylorClass_zero_iff]
  refine ⟨Polynomial.C 1, 0, ?_, ?_, fun x => ?_⟩
  · exact Polynomial.degree_C_le.trans_lt (by norm_num)
  · simp
  · split_ifs <;> simp

/-- The absolute value is piecewise linear, so it lies in `𝓕_{RDT,2}(0)`, but it is not a
polynomial on all of `ℝ`. -/
theorem abs_mem_rdTaylorClass : (fun x : ℝ => |x|) ∈ rdTaylorClass 2 0 := by
  rw [mem_rdTaylorClass_zero_iff]
  refine ⟨Polynomial.X, -Polynomial.X, ?_, ?_, fun x => ?_⟩
  · rw [Polynomial.degree_X]
    norm_num
  · rw [Polynomial.degree_neg, Polynomial.degree_X]
    norm_num
  · split_ifs with hx
    · simp [abs_of_nonneg hx]
    · simp [abs_of_neg (not_le.mp hx)]

/-- The identity is not in `𝓕_{RDT,1}(0)`, whose members are constant on each side of the
cutoff. -/
theorem id_not_mem_rdTaylorClass : (fun x : ℝ => x) ∉ rdTaylorClass 1 0 := by
  rw [mem_rdTaylorClass_zero_iff]
  rintro ⟨qp, qm, hqp, -, hf⟩
  have hc := Polynomial.eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.mp hqp)
  have h0 := hf 0
  have h1 := hf 1
  rw [hc] at h0 h1
  simp at h0 h1
  linarith

/-- The unit step jumps by `1` at the cutoff: its piece below the cutoff is `0`, in the class of
order `1` with constant `0`. -/
theorem step_rdJump : rdJump (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) = 1 := by
  have hgm : (fun _ : ℝ => (0 : ℝ)) ∈ taylorClass 1 0 (Iic 0) := by
    refine ⟨fun j hj => by omega, fun j hj => by omega, fun x _ => ?_⟩
    simp
  have h := rdJump_eq_sub (gp := fun _ => 1) le_rfl hgm fun x => rfl
  simpa using h

/-- A function with no limit from the left at `0` has jump `0`, under the convention that reads
the missing limit as `f 0`. -/
theorem rdJump_of_no_left_limit :
    rdJump (fun x : ℝ => if x < 0 then x⁻¹ else 0) = 0 := by
  rw [rdJump, leftLim_eq_of_not_tendsto, sub_self]
  rintro ⟨y, hy⟩
  have hbot : Tendsto (fun x : ℝ => if x < 0 then x⁻¹ else 0) (𝓝[<] 0) atBot := by
    refine tendsto_inv_nhdsLT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [ite_eq_left (show x < 0 from hx)]
  exact not_tendsto_nhds_of_tendsto_atBot hbot y hy

-- One design point on each side of the cutoff, and the difference of the two outcomes.
private noncomputable def x2 : Fin 2 → ℝ := ![-1, 1]

private noncomputable def w2 (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The difference of the two outcomes is unbiased for the unit step. -/
theorem difference_bias_step :
    linearEstimatorBias x2 w2 (fun x => if 0 ≤ x then 1 else 0) = 0 := by
  rw [linearEstimatorBias, step_rdJump]
  simp [x2, w2, Fin.sum_univ_two]

/-- Over the empty class the worst-case bias is `-∞` and the least bias is `+∞`. -/
theorem bias_empty : worstCaseBias x2 w2 ∅ = ⊥ ∧ leastBias x2 w2 ∅ = ⊤ := by
  simp [worstCaseBias, leastBias]

/-- Over a single function both the worst-case and the least bias are its bias. -/
theorem bias_singleton (f : ℝ → ℝ) :
    worstCaseBias x2 w2 {f} = linearEstimatorBias x2 w2 f ∧
      leastBias x2 w2 {f} = linearEstimatorBias x2 w2 f := by
  simp [worstCaseBias, leastBias]

/-- With independent standard normal errors at the two design points, the difference estimator
of the unit step is normal with mean `1` and variance `2`. -/
theorem difference_law :
    HasLaw (fun z : Fin 2 → ℝ =>
        linearEstimator x2 w2 fun i => (if 0 ≤ x2 i then (1 : ℝ) else 0) + z i)
      (gaussianReal 1 2) (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := by
  have h := hasLaw_linearEstimator x2 (fun _ => 1) w2 (fun x => if 0 ≤ x then 1 else 0)
    (P := Measure.pi fun _ : Fin 2 => gaussianReal 0 1) (u := fun i z => z i)
    (iIndepFun_pi (X := fun _ t => t) fun _ => aemeasurable_id)
    fun i => (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).hasLaw
  have hm : rdJump (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) +
      linearEstimatorBias x2 w2 (fun x => if 0 ≤ x then 1 else 0) = 1 := by
    rw [difference_bias_step, step_rdJump, add_zero]
  have hv : linearEstimatorSd x2 (fun _ => 1) w2 ^ 2 = 2 := by
    apply NNReal.eq
    rw [NNReal.coe_pow, linearEstimatorSd_sq]
    norm_num [x2, w2, Fin.sum_univ_two]
  rw [hm, hv] at h
  exact h

end DomainsTest.Economics.RegressionDiscontinuity.TaylorClass
