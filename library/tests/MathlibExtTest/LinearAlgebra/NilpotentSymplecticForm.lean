/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.NilpotentSymplecticForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Module
open LinearMap (BilinForm)

namespace NilpotentSymplecticTest

private abbrev Space (K : Type*) {n : ℕ} (d : Fin n → ℕ) := (Σ i, Fin (d i + 1)) → K

private noncomputable def shift (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) : End K (Space K d) :=
  let b := Pi.basisFun K (Σ i, Fin (d i + 1))
  b.constr K fun ⟨i, j⟩ => Fin.cases 0 (fun r => b ⟨i, r.castSucc⟩) j

private theorem criterion (K : Type*) [Field K] {n : ℕ} (d : Fin n → ℕ) :
    (∃ B : BilinForm K (Space K d), B.IsAlt ∧ B.Nondegenerate ∧ B.IsSkewAdjoint (shift K d)) ↔
      ∀ r : ℕ, Odd r → Even (Fintype.card {i : Fin n // d i + 1 = r}) := by
  let b := Pi.basisFun K (Σ i, Fin (d i + 1))
  apply (shift K d).exists_isAlt_nondegenerate_isSkewAdjoint_iff_of_jordanBasis d b
  · intro i; simp [shift, b]
  · intro i j; simp [shift, b]

-- At dimension eight, (3,3,2) is allowed but (3,1,2,2) is not: the two odd blocks must
-- match in size. The even size is allowed an odd multiplicity in the first example.
example : ∃ B : BilinForm ℚ (Space ℚ (![2, 2, 1] : Fin 3 → ℕ)),
    B.IsAlt ∧ B.Nondegenerate ∧ B.IsSkewAdjoint (shift ℚ ![2, 2, 1]) := by
  apply (criterion ℚ _).mpr
  intro r hr
  by_cases h : r = 3
  · subst r; decide
  · have he : IsEmpty {i : Fin 3 // (![2, 2, 1] : Fin 3 → ℕ) i + 1 = r} := by
      refine ⟨fun ⟨i, hi⟩ => ?_⟩
      have h₂ : r ≠ 2 := fun h₂ => (by decide : ¬ Odd 2) (h₂ ▸ hr)
      fin_cases i <;> simp_all
    simp

example : ¬ ∃ B : BilinForm ℚ (Space ℚ (![2, 0, 1, 1] : Fin 4 → ℕ)),
    B.IsAlt ∧ B.Nondegenerate ∧ B.IsSkewAdjoint (shift ℚ ![2, 0, 1, 1]) := by
  intro h
  have hn := (criterion ℚ _).mp h 3 (by decide)
  have hcard : Fintype.card {i : Fin 4 // (![2, 0, 1, 1] : Fin 4 → ℕ) i + 1 = 3} = 1 := by decide
  rw [hcard] at hn
  exact (by decide : ¬ Even 1) hn

-- In characteristic two a single length-four chain already admits a genuinely alternating
-- witness: its value on (x,x) vanishes for every x, not just the basis vectors.
example : ∃ B : BilinForm (ZMod 2) (Space (ZMod 2) (fun _ : Fin 1 => 3)),
    (∀ x, B x x = 0) ∧ B.Nondegenerate ∧
      B.IsSkewAdjoint (shift (ZMod 2) (fun _ : Fin 1 => 3)) := by
  apply (criterion (ZMod 2) (fun _ : Fin 1 => 3)).mpr
  intro r hr
  have h : 3 + 1 ≠ r := by rintro rfl; exact (by decide : ¬ Odd 4) hr
  simp [h]

-- On a line over F₂, multiplication is skew-symmetric but not alternating. The lone length-one
-- block fails the criterion, even though the zero shift is skew-adjoint for multiplication.
example : (∀ x y : ZMod 2, x * y = -(y * x)) ∧ (1 : ZMod 2) * 1 ≠ 0 ∧
    ¬ ∃ B : BilinForm (ZMod 2) (Space (ZMod 2) (fun _ : Fin 1 => 0)),
      B.IsAlt ∧ B.Nondegenerate ∧ B.IsSkewAdjoint (shift (ZMod 2) (fun _ : Fin 1 => 0)) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  have h₁ := (criterion (ZMod 2) _).mp h 1 (by decide)
  exact (by decide : ¬ Even (Fintype.card {i : Fin 1 // (fun _ : Fin 1 => 0) i + 1 = 1})) h₁

-- On the zero space the basis-free theorem gives its empty Jordan family.
example : ∃ (n : ℕ) (d : Fin n → ℕ) (b : Basis (Σ i, Fin (d i + 1)) ℚ (Fin 0 → ℚ)),
    (∀ i, (0 : End ℚ (Fin 0 → ℚ)) (b ⟨i, 0⟩) = 0) ∧
    (∀ i (j : Fin (d i)), (0 : End ℚ (Fin 0 → ℚ)) (b ⟨i, j.succ⟩) = b ⟨i, j.castSucc⟩) ∧
    ∀ r : ℕ, Odd r → Even (Fintype.card {i : Fin n // d i + 1 = r}) := by
  apply ((0 : End ℚ (Fin 0 → ℚ)).exists_isAlt_nondegenerate_isSkewAdjoint_iff_of_isNilpotent
    (IsNilpotent.zero)).mp
  refine ⟨0, fun _ => rfl, ⟨fun _ _ => Subsingleton.elim .., fun _ _ => Subsingleton.elim ..⟩, ?_⟩
  intro x y; rfl

end NilpotentSymplecticTest
