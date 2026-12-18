/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.Contraction
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

/-!
# Tests for contracting systems and the matrix measure

* The matrix measure of `a • 1` is `a`, on `ℝ²` with its sup norm.
* `ẋ = -2x + cos t` on `ℝ` is contracting, by the matrix-measure criterion.
* For `ẋ = -x`, the solutions `t ↦ e^{-t} a` and `t ↦ e^{-t} b` exist, and the criterion's bound
  `|x(t) - y(t)| ≤ e^{-t} |a - b|` holds for them.
* On `ℝ²` with the sup norm, `A = !![-3, 4; 1, -4]` has matrix measure at least `1`, but with
  `Θ = diag(1, 2)` the generalized Jacobian `Θ A Θ⁻¹ = !![-3, 2; 2, -4]` has matrix measure at
  most `-1`, so `ẋ = A x` is contracting.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Analysis.ODE.Contraction

namespace MathlibExtTest.Analysis.ODE.Contraction

example : matrixMeasure ((-3 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) = -3 :=
  matrixMeasure_smul_one _

/-- The matrix measure of `-a • 1` is a lower bound of every difference quotient. -/
example (a h : ℝ) (hh : 0 < h) :
    -a ≤ (‖(1 : ℝ →L[ℝ] ℝ) + h • (-a) • (1 : ℝ →L[ℝ] ℝ)‖ - 1) / h := by
  have := matrixMeasure_le_quotient ((-a) • (1 : ℝ →L[ℝ] ℝ)) hh
  rwa [matrixMeasure_smul_one] at this

private theorem hasFDerivAt_scalar (k : ℝ) (u : ℝ → ℝ) (t x : ℝ) :
    HasFDerivAt (fun y : ℝ => k * y + u t) (k • (1 : ℝ →L[ℝ] ℝ)) x := by
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k).add_const (u t)

private theorem isContractingSystemWith_scalar {k : ℝ} (u : ℝ → ℝ) :
    IsContractingSystemWith (fun x t => k * x + u t) (-k) 1 := by
  have h := isContractingSystemWith_of_matrixMeasure_le (J := fun _ _ => k • (1 : ℝ →L[ℝ] ℝ))
    (fun t _ x => hasFDerivAt_scalar k u t x) (ContinuousLinearEquiv.refl ℝ ℝ) (c := -k)
    (fun _ _ _ => by simp [matrixMeasure_smul_one])
  simpa using h

/-- `ẋ = -2x + cos t` on `ℝ` is contracting. -/
example : IsContractingSystem (fun (x : ℝ) t => -2 * x + Real.cos t) :=
  ⟨2, two_pos, 1, by simpa using isContractingSystemWith_scalar (k := -2) Real.cos⟩

/-- For `ẋ = -x`, the curves `t ↦ e^{-t} a` are solutions on `[0, ∞)`. -/
theorem isSolutionFrom_exp (a : ℝ) :
    IsSolutionFrom (fun x _ => -1 * x + 0) 0 (fun t => Real.exp (-t) * a) := by
  intro t _
  refine ((((hasDerivAt_neg t).exp).mul_const a).congr_deriv ?_).hasDerivWithinAt
  ring

/-- The criterion's bound for two explicit solutions of `ẋ = -x`. -/
example (a b t : ℝ) (ht : 0 ≤ t) :
    |Real.exp (-t) * a - Real.exp (-t) * b| ≤ Real.exp (-t) * |a - b| := by
  have h := isContractingSystemWith_scalar (k := -1) (fun _ => (0 : ℝ)) _ _ (isSolutionFrom_exp a)
    (isSolutionFrom_exp b) t ht
  simpa [Real.norm_eq_abs] using h

/-! ### A nontrivial change of coordinates in the sup norm -/

/-- The matrix `A = !![-3, 4; 1, -4]`, as an operator on `ℝ²` with the sup norm. -/
noncomputable def opA : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' !![-3, 4; 1, -4])

/-- The change of coordinates `Θ = diag(1, 2)`. -/
noncomputable def theta : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v 0, 2 * v 1]
      invFun := fun v => ![v 0, v 1 / 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp; ring
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp; ring }

private theorem gen_apply (v : Fin 2 → ℝ) :
    ((theta : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ∘L opA ∘L
      (theta.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) v =
      ![-3 * v 0 + 2 * v 1, 2 * v 0 - 4 * v 1] := by
  ext i
  fin_cases i <;> simp [theta, opA] <;> ring

private theorem matrixMeasure_gen_le :
    matrixMeasure ((theta : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ∘L opA ∘L
      (theta.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ≤ -1 := by
  set B := (theta : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ∘L opA ∘L
    (theta.symm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))
  have hnorm : ‖(1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) + (1 / 4 : ℝ) • B‖ ≤ 3 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have happ : ((1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) + (1 / 4 : ℝ) • B) v =
        ![v 0 / 4 + v 1 / 2, v 0 / 2] := by
      have := gen_apply v
      change v + (1 / 4 : ℝ) • B v = _
      rw [show B v = _ from this]
      ext j
      fin_cases j <;> simp <;> ring
    rw [happ, Real.norm_eq_abs]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc |v 0 / 4 + v 1 / 2| ≤ |v 0| / 4 + |v 1| / 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 / 4 * ‖v‖ := by linarith [hv 0, hv 1]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hv 0, norm_nonneg v]
  calc matrixMeasure B ≤ (‖1 + (1 / 4 : ℝ) • B‖ - 1) / (1 / 4) :=
        matrixMeasure_le_quotient B (by norm_num)
    _ ≤ (3 / 4 - 1) / (1 / 4) := by gcongr
    _ = -1 := by norm_num

/-- `ẋ = A x` with `A = !![-3, 4; 1, -4]` is contracting on `ℝ²` with the sup norm. -/
example : IsContractingSystem (fun (x : Fin 2 → ℝ) (_ : ℝ) => opA x) :=
  isContractingSystem_of_matrixMeasure_le (J := fun _ _ => opA)
    (fun _ _ _ => opA.hasFDerivAt) theta one_pos (fun _ _ _ => matrixMeasure_gen_le)

/-- Without the change of coordinates, the matrix measure of `A` in the sup norm is at least `1`:
the first entry of `(1 + h A) (1, 1)` is `1 + h`, so `‖1 + h A‖ ≥ 1 + h` for every `h > 0`. -/
example : 1 ≤ matrixMeasure opA := by
  refine le_ciInf fun h => ?_
  have hh : (0 : ℝ) < h := h.2
  rw [le_div_iff₀ hh]
  -- test on the vector `(1, 1)`
  have hle := ((1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) + (h : ℝ) • opA).le_opNorm ![1, 1]
  have hnorm1 : ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, 1] : Fin 2 → ℝ) 0
  have happ : (((1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) + (h : ℝ) • opA) ![1, 1]) 0 = 1 + h := by
    simp [opA]
    ring
  have hcomp := norm_le_pi_norm (((1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) + (h : ℝ) • opA) ![1, 1]) 0
  rw [happ, Real.norm_eq_abs, abs_of_pos (by linarith)] at hcomp
  rw [hnorm1, mul_one] at hle
  linarith

end MathlibExtTest.Analysis.ODE.Contraction
