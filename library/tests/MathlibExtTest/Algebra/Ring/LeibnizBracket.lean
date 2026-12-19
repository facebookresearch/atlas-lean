/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Ring.LeibnizBracket
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing

/-!
# Tests for brackets obeying the Leibniz rule

* The commutator `x * y - y * x`, and the commutator `y * x - x * y` taken in the other order,
  obey the Leibniz rule in each argument in every ring, with or without an identity element, so
  `mul_commutator_eq_commutator_mul_of_leibniz` applies to them in rings without one, which
  `dirac_quantum_poissonBracket_identity` does not cover.
* On `2 × 2` integer matrices the commutator, as a `ℤ`-bilinear map, meets the hypotheses of
  `dirac_quantum_poissonBracket_identity`. With `E` the matrix unit at `(0, 1)` and `F` the one
  at `(1, 0)`, both sides of the identity at `u₁ = u₂ = E` and `v₁ = v₂ = F` equal the identity
  matrix, so the identity is not trivially `0 = 0` there.
-/

@[expose] public section

namespace MetaMathlibExt.LeibnizBracketTests

open MetaMathlibExt

/-- The commutator obeys the Leibniz rule in its first argument, in any ring without an identity
element. -/
theorem commutator_leibniz_left {A : Type*} [NonUnitalRing A] (x y z : A) :
    x * y * z - z * (x * y) = (x * z - z * x) * y + x * (y * z - z * y) := by
  noncomm_ring

/-- The commutator obeys the Leibniz rule in its second argument, in any ring without an
identity element. -/
theorem commutator_leibniz_right {A : Type*} [NonUnitalRing A] (x y z : A) :
    x * (y * z) - y * z * x = (x * y - y * x) * z + y * (x * z - z * x) := by
  noncomm_ring

/-- The identity for the commutator taken in the other order, `y * x - x * y`, in a ring without
an identity element. -/
theorem swapCommutator_mul_commutator {A : Type*} [NonUnitalRing A] (u₁ v₁ u₂ v₂ : A) :
    (v₁ * u₁ - u₁ * v₁) * (u₂ * v₂ - v₂ * u₂) = (u₁ * v₁ - v₁ * u₁) * (v₂ * u₂ - u₂ * v₂) :=
  mul_commutator_eq_commutator_mul_of_leibniz (fun x y => y * x - x * y)
    (fun _ _ _ => by noncomm_ring) (fun _ _ _ => by noncomm_ring) u₁ v₁ u₂ v₂

/-- The commutator on `2 × 2` integer matrices, as a `ℤ`-bilinear map. -/
noncomputable def matrixCommutator :
    Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
  LinearMap.mul ℤ _ - (LinearMap.mul ℤ _).flip

/-- The matrix commutator applied to two matrices. -/
theorem matrixCommutator_apply (x y : Matrix (Fin 2) (Fin 2) ℤ) :
    matrixCommutator x y = x * y - y * x := by
  simp [matrixCommutator]

/-- At `u₁ = u₂ = E` and `v₁ = v₂ = F`, with `E` and `F` the matrix units at `(0, 1)` and
`(1, 0)`, both sides of the identity for the matrix commutator equal the identity matrix. -/
theorem dirac_quantum_poissonBracket_identity_matrixUnits :
    matrixCommutator !![0, 1; 0, 0] !![0, 0; 1, 0] *
        (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) = 1 ∧
      (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) *
        matrixCommutator !![0, 1; 0, 0] !![0, 0; 1, 0] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have h := WantedExt.Physics.dirac_quantum_poissonBracket_identity matrixCommutator
    (fun x y z => by simp only [matrixCommutator_apply]; exact commutator_leibniz_left x y z)
    (fun x y z => by simp only [matrixCommutator_apply]; exact commutator_leibniz_right x y z)
    !![0, 1; 0, 0] !![0, 0; 1, 0] !![0, 1; 0, 0] !![0, 0; 1, 0]
  have h₁ : matrixCommutator !![0, 1; 0, 0] !![0, 0; 1, 0] *
      (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [matrixCommutator_apply]
    decide
  exact ⟨h₁, h.symm.trans h₁⟩

end MetaMathlibExt.LeibnizBracketTests

#print axioms MetaMathlibExt.mul_commutator_eq_commutator_mul_of_leibniz
#print axioms WantedExt.Physics.dirac_quantum_poissonBracket_identity
