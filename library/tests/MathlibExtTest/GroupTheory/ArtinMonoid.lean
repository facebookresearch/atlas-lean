/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ArtinMonoid

/-! # Tests for the Artin monoid of a Coxeter matrix -/

open CoxeterMatrix CoxeterMatrix.ArtinMonoid

/-- The Coxeter matrix of type `A₂`. -/
private def matrixA2 : CoxeterMatrix (Fin 2) :=
  ⟨!![1, 3; 3, 1], by decide, by decide, by
    intro i j h; fin_cases i <;> fin_cases j <;> revert h <;> decide⟩

/-- The Coxeter matrix on two generators whose off-diagonal entries are `∞`, encoded as `0`. -/
private def matrixInfinite : CoxeterMatrix (Fin 2) :=
  ⟨!![1, 0; 0, 1], by decide, by decide, by
    intro i j h; fin_cases i <;> fin_cases j <;> revert h <;> decide⟩

/-- Ordinary case: the relation `a b a = b a b` of positive braids on three strands. -/
example : of matrixA2 0 * of matrixA2 1 * of matrixA2 0 =
    of matrixA2 1 * of matrixA2 0 * of matrixA2 1 := by
  have h : matrixA2 0 1 = 3 := rfl
  simpa [h, alternatingWord, mul_assoc] using
    braid_relation matrixA2 (i := 0) (j := 1) (by decide) (by decide)

/-- An infinite entry gives no relation, so this Artin monoid is free: the words `a b` and `b a`
represent different elements. -/
example : of matrixInfinite 0 * of matrixInfinite 1 ≠ of matrixInfinite 1 * of matrixInfinite 0 := by
  have h : ∀ u v, ¬ matrixInfinite.artinMonoidRel u v := by
    rintro _ _ ⟨i, j, hij, h, -, -⟩
    revert hij h
    fin_cases i <;> fin_cases j <;> decide
  let f : matrixInfinite.ArtinMonoid →* FreeMonoid (Fin 2) :=
    PresentedMonoid.lift FreeMonoid.of fun u v huv => absurd huv (h u v)
  intro he
  have hf : FreeMonoid.of (0 : Fin 2) * .of 1 = .of 1 * .of 0 := congrArg f he
  exact absurd (congrArg FreeMonoid.toList hf) (by decide)

/-- Boundary case: without generators, the Artin monoid is trivial. -/
example (M : CoxeterMatrix PEmpty) (x : M.ArtinMonoid) : x = 1 := by
  obtain ⟨w, rfl⟩ := exists_prod_map_of_eq x
  cases w with
  | nil => rfl
  | cons i _ => exact i.elim

/-- The length counts the factors of a product of generators, so no generator is trivial. -/
example {B : Type*} (M : CoxeterMatrix B) (i j : B) :
    length (of M i * of M j * of M i) = 3 ∧ of M i ≠ 1 :=
  ⟨by simp, fun h => by simpa using congrArg length h⟩

/-- The homomorphism to the Artin group maps products of generators to products of generators. -/
example {B : Type*} (M : CoxeterMatrix B) (i j : B) :
    toArtinGroup M (of M i * of M j) = ArtinGroup.of M i * ArtinGroup.of M j := by simp
