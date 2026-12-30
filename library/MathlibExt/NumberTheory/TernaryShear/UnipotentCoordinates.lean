/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.PolynomialShear
public import Mathlib.Analysis.Matrix.Normed
public import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinates for the ternary form

Congruence on matrices describes a change of variables. The one-parameter group
`U` preserves both the indefinite form and the square of the last coordinate.
-/

@[expose] public noncomputable section

open Matrix Filter Topology
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence

namespace MathlibExt.NumberTheory.TernaryShear

/-- Real ternary columns. -/
abbrev Vec := Fin 3 → ℝ

/-- Congruence by a change of variables `g`, possibly singular. -/
def pull (D g : Mat) : Mat := gᵀ * D * g

/-- `QuadraticFormCongruence.quadForm` on real ternary columns. -/
abbrev value (D : Mat) (x : Vec) : ℝ := quadForm D x

/-- The form on coordinates in the frame `g`. -/
def form (g : Mat) : Mat := pull J g

/-- Pullback by `g * h` acts by pulling back first by `g` and then by `h`. -/
theorem pull_mul (D g h : Mat) : pull D (g * h) = pull (pull D g) h := by
  simp only [pull, transpose_mul, mul_assoc]

/-- Pullback by the identity leaves every real ternary matrix unchanged. -/
@[simp] theorem pull_one (D : Mat) : pull D 1 = D := by simp [pull]

/-- Pullback by any real ternary matrix distributes over matrix addition. -/
theorem pull_add (D B g : Mat) : pull (D + B) g = pull D g + pull B g := by
  simp only [pull, mul_add, add_mul]

/-- Pullback by any real ternary matrix distributes over matrix subtraction. -/
theorem pull_sub (D B g : Mat) : pull (D - B) g = pull D g - pull B g := by
  simp only [pull, mul_sub, sub_mul]

/-- Pullback by `g` multiplies the determinant of `D` by the square of `g.det`. -/
theorem pull_det (D g : Mat) : (pull D g).det = D.det * g.det ^ 2 := by
  rw [pull, det_mul, det_mul, det_transpose]
  ring

/-- If `g` has nonzero determinant, equal pullbacks by `g` imply equal matrices. -/
theorem pull_injective {g : Mat} (h : IsUnit g.det) : Function.Injective (pull · g) := by
  intro A B he
  have he' := congrArg (pull · g⁻¹) he
  simpa only [← pull_mul, mul_nonsing_inv g h, pull_one] using he'

/-- The form in any real ternary frame is symmetric, by
`QuadraticFormCongruence.IsSymm_congr` applied to `J`. -/
theorem form_symm (g : Mat) : (form g).IsSymm := by
  apply IsSymm_congr J g
  change Jᵀ = J
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The form in the frame `g * h` is the pullback by `h` of the form in the frame `g`. -/
theorem form_mul (g h : Mat) : form (g * h) = pull (form g) h := pull_mul J g h

/-- Evaluation after congruence is evaluation on the transformed column,
by `QuadraticFormCongruence.quadForm_congr`, including singular matrices. -/
theorem value_pull (D g : Mat) (v : Vec) : value (pull D g) v = value D (g *ᵥ v) :=
  quadForm_congr D g v

/-- At any real column, the quadratic value of a sum of matrices is the sum of their values. -/
theorem value_add (D B : Mat) (x : Vec) : value (D + B) x = value D x + value B x := by
  rw [value, quadForm, add_mulVec, dotProduct_add]
  rfl

/-- On a real column `(x, y, z)`, the form `J` has value `2xz − y²`. -/
theorem value_J (x : Vec) : value J x = 2 * x 0 * x 2 - x 1 ^ 2 := by
  simp [value, quadForm, J, sym, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- On a real column `(x, y, z)`, the form `E f` has value `f z²`. -/
theorem value_E (f : ℝ) (x : Vec) : value (E f) x = f * x 2 ^ 2 := by
  simp [value, quadForm, E, sym, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Scaling a real column by `a` multiplies its quadratic value by `a²` for any matrix. -/
theorem value_smul (D : Mat) (a : ℝ) (x : Vec) :
    value D (a • x) = a ^ 2 * value D x := by
  simp only [value, quadForm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two,
    mul_assoc]

/-- Setting the lower right coefficient of `E` to zero gives the zero matrix. -/
@[simp] theorem E_zero : E 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The difference `E f − E g` has lower right entry `f − g` and zeros elsewhere. -/
@[simp] theorem E_sub (f g : ℝ) : E f - E g = E (f - g) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, sym]

/-- The shear at time zero is the identity matrix. -/
@[simp] theorem U_zero : U 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U]

/-- The product of the shears at times `s` and `t` is the shear at time `s + t`. -/
theorem U_mul (s t : ℝ) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Every real shear `U s` has determinant one. -/
@[simp] theorem det_U (s : ℝ) : (U s).det = 1 := by
  simp [U, Matrix.det_fin_three]

/-- The inverse of the shear at time `s` is the shear at time `−s`. -/
@[simp] theorem inv_U (s : ℝ) : (U s)⁻¹ = U (-s) :=
  Matrix.inv_eq_left_inv (by rw [U_mul, neg_add_cancel, U_zero])

/-- Pulling `J` back by any shear `U s` gives `J`. -/
@[simp] theorem form_U (s : ℝ) : form (U s) = J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [form, pull, J, U, sym, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Left multiplication of any frame by `U s` leaves its form unchanged. -/
@[simp] theorem form_U_mul (s : ℝ) (g : Mat) : form (U s * g) = form g := by
  rw [form_mul, form_U]
  rfl

/-- Pullback by any shear `U s` fixes every multiple `E f` of the last coordinate square. -/
@[simp] theorem pull_E_U (f s : ℝ) : pull (E f) (U s) = E f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pull, E, U, sym, Matrix.mul_apply, Fin.sum_univ_three]

/-- The shear `U s` sends the real column `(x, y, z)` to `(x + s y + s² z / 2, y + s z, z)`. -/
theorem U_vec (s : ℝ) (x : Vec) :
    U s *ᵥ x = ![x 0 + s * x 1 + s ^ 2 / 2 * x 2, x 1 + s * x 2, x 2] := by
  ext i
  fin_cases i <;> simp [U, mulVec, dotProduct, Fin.sum_univ_three]

section Limits

variable {X : Type*} [TopologicalSpace X]

/-- For continuous matrix-valued maps `D` and `g`, the pullback of `D` by `g` is continuous. -/
@[fun_prop] theorem continuous_pull {D g : X → Mat} (hD : Continuous D) (hg : Continuous g) :
    Continuous fun x => pull (D x) (g x) :=
  (hg.matrix_transpose.matrix_mul hD).matrix_mul hg

/-- A continuous family of real ternary frames gives a continuous family of forms. -/
@[fun_prop] theorem continuous_form {g : X → Mat} (hg : Continuous g) :
    Continuous fun x => form (g x) :=
  continuous_pull continuous_const hg

/-- For a continuous family of matrices and a continuous family of columns on the same space,
evaluating each quadratic form at its corresponding column gives a continuous function. -/
@[fun_prop] theorem continuous_value {D : X → Mat} {v : X → Vec}
    (hD : Continuous D) (hv : Continuous v) : Continuous fun x => value (D x) (v x) :=
  hv.dotProduct (hD.matrix_mulVec hv)

/-- Inversion is continuous at a real ternary matrix with nonzero determinant,
by `continuousAt_matrix_inv` and continuity of real inversion off zero. -/
theorem continuousAt_inv {g : Mat} (h : IsUnit g.det) : ContinuousAt Inv.inv g := by
  apply continuousAt_matrix_inv
  simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ h.ne_zero

variable {ι : Type*} {l : Filter ι} {A B : ι → Mat} {g h : Mat}

/-- If `A` and `B` tend to `g` and `h` along the same filter, the pullback of `A` by `B` tends
to the pullback of `g` by `h`. -/
theorem tendsto_pull (ha : Tendsto A l (𝓝 g)) (hb : Tendsto B l (𝓝 h)) :
    Tendsto (fun i => pull (A i) (B i)) l (𝓝 (pull g h)) := by
  have ht : Tendsto (fun i => (B i)ᵀ) l (𝓝 hᵀ) :=
    ((continuous_id (X := Mat)).matrix_transpose.tendsto h).comp hb
  exact (ht.mul ha).mul hb

/-- If a matrix tends to `g` and a column tends to `x` along the same filter, their
matrix-vector product tends to `g *ᵥ x`. -/
theorem tendsto_vec {v : ι → Vec} {x : Vec} (ha : Tendsto A l (𝓝 g)) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => A i *ᵥ v i) l (𝓝 (g *ᵥ x)) :=
  (((continuous_fst (X := Mat) (Y := Vec)).matrix_mulVec continuous_snd).tendsto _).comp
    (ha.prodMk_nhds hv)

end Limits

end MathlibExt.NumberTheory.TernaryShear
