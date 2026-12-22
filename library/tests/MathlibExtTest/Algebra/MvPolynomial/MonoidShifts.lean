/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.MvPolynomial.MonoidShifts
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.Algebra.Ring.Prod

/-! # Clients of the free algebra of monoid shifts -/

open MPolynomial

namespace MPolynomialTest

variable {M A B : Type*} [Monoid M] [CommRing A] [MulSemiringAction M A]
variable [CommRing B] [MulSemiringAction M B]

-- Even without unknowns there is one extension, not an empty space of maps.
private theorem noUnknowns (h : A →+*[M] B) (F G : Extension (Fin 0) h) : F = G := by
  apply (lift (Fin 0) h).symm.injective
  exact funext fun i ↦ i.elim0

-- A nontrivial coefficient action survives even when the ring has no orbit variables.
private theorem movingConstant :
    shift (ℤ × ℤ) (Fin 0) (RingEquiv.prodComm (R := ℤ) (S := ℤ)).toRingHom (MvPolynomial.C (0, 1)) ≠
      MvPolynomial.C (0, 1) := by
  rw [shift_C]
  intro eq
  have h := MvPolynomial.C_injective _ _ eq
  exact zero_ne_one (congrArg Prod.snd h)

-- Distinct words give different orbit variables, even though polynomial multiplication commutes.
private theorem leftNotRight {R : Type*} [CommRing R] [Nontrivial R]
    [MulSemiringAction (FreeMonoid Bool) R] :
    shift R (Fin 1) (FreeMonoid.of false) (MvPolynomial.X (FreeMonoid.of true, 0)) ≠
      MvPolynomial.X (FreeMonoid.of true * FreeMonoid.of false, 0) := by
  rw [shift_X]
  intro eq
  have words :=
    congrArg (fun j : FreeMonoid Bool × Fin 1 ↦ j.1.toList) (MvPolynomial.X_injective eq)
  exact Bool.false_ne_true (List.cons.inj words).1

-- The global action multiplies the orbit index; it is not the coefficientwise action.
private theorem actsOnIndex (m u : M) :
    m • (X (u, 0) : MPolynomial M A (Fin 1)) = X (m * u, 0) := by
  simp

-- Shifting a constant through the coefficient embedding shifts its coefficient.
private theorem constantShift (m : M) (a : A) :
    m • CHom M A (Fin 1) a = C (m • a) := by
  simp

-- With only the identity shift, evaluating an orbit variable just returns the assignment.
private theorem identityOrbit [Subsingleton M] (h : A →+*[M] B) (b : Fin 1 → B) (u : M) :
    (specialize h b).1 (X (u, 0)) = b 0 := by
  rw [Subsingleton.elim u 1, specialize_X, one_smul]

-- A user with one endomorphism supplies one value, not a choice at every time.
private theorem fibonacciPolynomial {R : Type*} [CommRing R] (σ : R →+* R) (b : R) :
    letI := MulSemiringAction.compHom R (powersHom _ σ)
    let F := specialize (MulSemiringActionHom.id (Multiplicative ℕ)) (fun _ : Fin 1 ↦ b)
    let x := fun j : ℕ ↦
      (X (Multiplicative.ofAdd j, (0 : Fin 1)) : MPolynomial (Multiplicative ℕ) R (Fin 1))
    F.1 (x 2 - x 1 - x 0) = σ (σ b) - σ b - b := by
  let := MulSemiringAction.compHom R (powersHom _ σ)
  dsimp only
  rw [map_sub, map_sub, specialize_X, specialize_X, specialize_X]
  change (σ ^ 2) b - (σ ^ 1) b - (σ ^ 0) b = _
  simp [pow_two]

-- Recover an arbitrary extension from just one value when there is a single named unknown.
private theorem recoverOne (h : A →+*[M] B) (F : Extension (Fin 1) h) :
    specialize h (fun _ : Fin 1 ↦ F.1 (X (1, 0))) = F := by
  symm
  apply specialize_unique
  intro i
  rw [Subsingleton.elim i 0]

-- The first letter copies the first coordinate, the second swaps coordinates. Their actions
-- do not commute, and the copy is not invertible. Specializing the two words tells them apart.
private theorem wordValues :
    let R := ℤ × ℤ
    let letters : Bool → (R →+* R) := fun t ↦ if t then RingEquiv.prodComm.toRingHom
      else (RingHom.fst ℤ ℤ).prod (RingHom.fst ℤ ℤ)
    letI := MulSemiringAction.compHom R (FreeMonoid.lift letters)
    let h := MulSemiringActionHom.id (FreeMonoid Bool) (R := R)
    let F := lift (Fin 1) h (fun _ ↦ (0, 1))
    let a := FreeMonoid.of false
    let b := FreeMonoid.of true
    F.1 (X (a * b, 0)) = (1, 1) ∧ F.1 (X (b * a, 0)) = (0, 0) := by
  dsimp only
  simp only [lift_apply, specialize_X]
  exact ⟨rfl, rfl⟩

end MPolynomialTest
