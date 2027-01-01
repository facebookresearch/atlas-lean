/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Multivariate.PolarDifferential
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases

/-!
# Tests for the polar differential matrix of a quadratic map

Every triple $(A, b, c)$ gives a quadratic map with one component $x^T A x + b^T x + c$, whose polar
differential matrix is $A + A^T$; an invertible change of coordinates replaces this matrix by a
congruent one. Then concrete maps over the fields with two and three elements: the squares that the
matrix loses in characteristic two, two polynomials with the same values, and a matrix of odd rank
in characteristic three.
-/

namespace CSLibExtTest.Crypto.Multivariate.PolarDifferential

open Matrix MvPolynomial
open MultivariateQuadratic (evaluate)
open MultivariateQuadratic.QuadraticMap

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

section General

variable {F : Type*} [Field F] {n m : ℕ}

/-- The quadratic map with the single component $x^T A x + b^T x + c$. -/
noncomputable def ofMatrix (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (c : F) :
    MultivariateQuadratic.QuadraticMap F n 1 :=
  ⟨fun _ => ∑ i, ∑ j, C (A i j) * (X i * X j) + ∑ i, C (b i) * X i + C c, fun _ => by
    have hX (i : Fin n) : (X i : MvPolynomial (Fin n) F).totalDegree ≤ 1 :=
      (isHomogeneous_X F i).totalDegree_le
    have hC (a : F) (p : MvPolynomial (Fin n) F) : (C a * p).totalDegree ≤ p.totalDegree := by
      simpa using totalDegree_mul (C a) p
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => ?_
      exact (hC _ _).trans ((totalDegree_mul _ _).trans (add_le_add (hX i) (hX j)))
    · exact totalDegree_finsetSum_le fun i _ => ((hC _ _).trans (hX i)).trans one_le_two
    · simp⟩

theorem evaluate_ofMatrix (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (c : F) (x : Fin n → F) :
    evaluate (ofMatrix A b c) x 0 = x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x + c := by
  simp only [evaluate, ofMatrix, map_add, map_sum, map_mul, eval_C, eval_X, dotProduct, mulVec,
    Finset.mul_sum, mul_left_comm]

/-- Every matrix $A$, upper triangular or not, gives the polar differential matrix $A + A^T$. -/
theorem polarMatrix_ofMatrix (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) (c : F) :
    (ofMatrix A b c).polarMatrix 0 = A + Aᵀ :=
  polarMatrix_eq_add_transpose _ 0 (evaluate_ofMatrix A b c)

/-- An invertible change of coordinates replaces the matrix by a congruent one. -/
example (P : MultivariateQuadratic.QuadraticMap F n m) (T : GL (Fin n) F) (k : Fin m) :
    (P.compMatrix T.val).polarMatrix k = T.valᵀ * P.polarMatrix k * T.val :=
  P.polarMatrix_compMatrix T.val k

/-- With no variables the polar differential matrix is the empty matrix. -/
example (P : MultivariateQuadratic.QuadraticMap F 0 m) (k : Fin m) : P.polarMatrix k = 0 :=
  Subsingleton.elim _ _

end General

/-! ### The field with two elements -/

/-- The polar differential matrix of $x_0^2 + x_0 x_1 + x_1 + 1$ over the field with two
elements. -/
theorem polarMatrix_withSquare :
    (ofMatrix !![(1 : ZMod 2), 1; 0, 0] ![0, 1] 1).polarMatrix 0 = !![0, 1; 1, 0] := by
  rw [polarMatrix_ofMatrix]
  decide

/-- Without the square, $x_0 x_1$ has the same polar differential matrix. -/
theorem polarMatrix_withoutSquare :
    (ofMatrix !![(0 : ZMod 2), 1; 0, 0] 0 0).polarMatrix 0 = !![0, 1; 1, 0] := by
  rw [polarMatrix_ofMatrix]
  decide

/-- The value of the polar form of $x_0^2 + x_0 x_1 + x_1 + 1$ at the two basis vectors is $1$. -/
example : (ofMatrix !![(1 : ZMod 2), 1; 0, 0] ![0, 1] 1).polarForm 0 ![1, 0] ![0, 1] = 1 := by
  rw [polarForm_apply_eq_dotProduct, polarMatrix_withSquare]
  decide

/-- The coefficient of $x_0 x_1$ is the same in both polynomials. -/
example : (ofMatrix !![(1 : ZMod 2), 1; 0, 0] ![0, 1] 1).coeffMatrix 0 0 1 =
    (ofMatrix !![(0 : ZMod 2), 1; 0, 0] 0 0).coeffMatrix 0 0 1 :=
  (polarMatrix_eq_iff_of_charTwo _ 0 _ 0).mp
    (polarMatrix_withSquare.trans polarMatrix_withoutSquare.symm) 0 1 (by decide)

example : Even (!![(0 : ZMod 2), 1; 1, 0]).rank :=
  polarMatrix_withSquare ▸ even_rank_polarMatrix _ 0

/-- $x^2$ and $x$ have the same values over the field with two elements, and the polar form of
both is zero. -/
example : (ofMatrix !![(1 : ZMod 2)] 0 0).polarMatrix 0 = 0 ∧
    (ofMatrix 0 ![(1 : ZMod 2)] 0).polarMatrix 0 = 0 := by
  constructor <;> rw [polarMatrix_ofMatrix] <;> decide

/-! ### The field with three elements -/

/-- The polar differential matrix of $x^2$ over the field with three elements is $(2)$. -/
theorem polarMatrix_square : (ofMatrix !![(1 : ZMod 3)] 0 0).polarMatrix 0 = !![2] := by
  rw [polarMatrix_ofMatrix]
  decide

/-- Its rank is $1$, so the rank need not be even when the characteristic is not two. -/
example : ((ofMatrix !![(1 : ZMod 3)] 0 0).polarMatrix 0).rank = 1 := by
  rw [polarMatrix_square, rank_of_isUnit, Fintype.card_fin]
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by decide))

/-- $x^2$ is half of $x \cdot 2 x$. -/
example (x : Fin 1 → ZMod 3) :
    x ⬝ᵥ ((ofMatrix !![(1 : ZMod 3)] 0 0).coeffMatrix 0 *ᵥ x) = 2⁻¹ * (x ⬝ᵥ (!![2] *ᵥ x)) := by
  rw [← polarMatrix_square]
  exact dotProduct_coeffMatrix_mulVec (by simp [ZMod.ringChar_zmod_n]) _ 0 x

/-- A symmetric matrix of $2 x_0 x_1$, which is not upper triangular, gives the same polar
differential matrix as an upper-triangular matrix of $2 x_0 x_1 + x_0 + x_1 + 1$, so both
polynomials have the same quadratic part. -/
example : homogeneousComponent 2 ((ofMatrix !![(0 : ZMod 3), 1; 1, 0] 0 0).val 0) =
    homogeneousComponent 2 ((ofMatrix !![(0 : ZMod 3), 2; 0, 0] ![1, 1] 1).val 0) := by
  rw [← polarMatrix_eq_iff_homogeneousComponent_two_eq (by simp [ZMod.ringChar_zmod_n]),
    polarMatrix_ofMatrix, polarMatrix_ofMatrix]
  decide

end CSLibExtTest.Crypto.Multivariate.PolarDifferential
