/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.FreeGroup.Reduce
import CSLibExt.Computability.Decidability.InverseSemigroupPresentation

/-! Tests for the signed-list and first-letter-and-tail encodings of the word problems. -/

open MetaMathlibExt.InverseSemigroupPresentation
open Cslib.Decidability.InverseSemigroupPresentation

private def a : Word (Fin 2) := FreeMonoid.of (0, true)
private def b : Word (Fin 2) := FreeMonoid.of (1, true)
private def sa : NonemptyWord (Fin 2) := FreeSemigroup.of (0, true)
private def sb : NonemptyWord (Fin 2) := FreeSemigroup.of (1, true)
private def killA (u v : Word (Fin 2)) : Prop := u = a ∧ v = 1
private def identify (u v : NonemptyWord (Fin 2)) : Prop := u = sa ∧ v = sb
private def noR : Word (Fin 2) → Word (Fin 2) → Prop := fun _ _ ↦ False

-- With no displayed relations, the group image maps each generator to the
-- corresponding free generator. This distinguishes a surviving letter from the empty list.
private def freeGroupModel : GroupOf noR →* FreeGroup (Fin 2) :=
  PresentedGroup.toGroup (show ∀ r ∈ groupRelators noR, FreeGroup.lift FreeGroup.of r = 1 by
    rintro _ ⟨_, _, hr, _⟩
    exact hr.elim)

example : ¬EncodedWordProblem noR ([], [(1, true)]) := by
  intro h
  have hmap : freeGroupModel (toGroupOf noR (monoidWord noR b)) = FreeGroup.of (1 : Fin 2) := by
    have hb : toFreeGroup b = FreeGroup.of (1 : Fin 2) := rfl
    rw [toGroupOf_monoidWord, hb]
    exact PresentedGroup.toGroup.of _
  have heq := congrArg (freeGroupModel.comp (toGroupOf noR)) h
  change freeGroupModel (toGroupOf noR (monoidWord noR 1)) =
    freeGroupModel (toGroupOf noR (monoidWord noR b)) at heq
  rw [map_one, map_one, map_one, hmap] at heq
  exact FreeGroup.of_ne_one _ heq.symm

example : EncodedWordProblem killA ([(1, true), (0, true)], [(1, true)]) := by
  change monoidWord killA (b * a) = monoidWord killA b
  rw [map_mul, monoidWord_eq_of_rel (rel := killA) (u := a) (v := 1) ⟨rfl, rfl⟩,
    map_one, mul_one]

private def noSemigroupRel : NonemptyWord (Fin 2) → NonemptyWord (Fin 2) → Prop :=
  fun _ _ ↦ False

-- Send either sign of the first generator to zero and of the second to one. This
-- model also checks that a first-letter or a tail-letter change can affect decoding.
private def nonemptyWeight (x : Fin 2 × Bool) : ℕ := if x.1 = 0 then 0 else 1

private def evalNonempty : NonemptyWord (Fin 2) →ₙ* ℕ := FreeSemigroup.lift nonemptyWeight

private theorem evalNonempty_inv (w : NonemptyWord (Fin 2)) :
    evalNonempty (inverseNonemptyWord w) = evalNonempty w := by
  refine FreeSemigroup.recOnMul w ?_ ?_
  · rintro ⟨i, s⟩
    simp only [inverseNonemptyWord, FreeSemigroup.lift_of, MulOpposite.unop_op, evalNonempty]
    rfl
  · intro i v hi hv
    rw [inverseNonemptyWord_mul, map_mul, hi, hv, map_mul, Nat.mul_comm]

private theorem evalNonempty_zero_or_one (w : NonemptyWord (Fin 2)) :
    evalNonempty w = 0 ∨ evalNonempty w = 1 := by
  refine FreeSemigroup.recOnMul w ?_ ?_
  · intro i
    by_cases hi : i.1 = 0 <;> simp [evalNonempty, nonemptyWeight, hi]
  · intro i v hi hv
    rw [map_mul]
    rcases hi with h | h
    · simp [h]
    · simpa only [h, one_mul] using hv

private def semigroupZeroModel : SemigroupOf noSemigroupRel →ₙ* ℕ :=
  PresentedSemigroup.lift (rels := relations inverseNonemptyWord noSemigroupRel)
    nonemptyWeight (by
      intro u v h
      change evalNonempty u = evalNonempty v
      rcases h with h | h
      · cases h with
        | sandwich =>
          simp only [map_mul, evalNonempty_inv]
          rcases evalNonempty_zero_or_one v with h | h <;> simp [h]
        | commute w v => simp only [map_mul, Nat.mul_comm]
      · exact h.elim)

private theorem semigroupZeroModel_apply (w : NonemptyWord (Fin 2)) :
    semigroupZeroModel (PresentedSemigroup.mk (relations inverseNonemptyWord noSemigroupRel) w) =
      evalNonempty w :=
  PresentedSemigroup.lift_mk (rels := relations inverseNonemptyWord noSemigroupRel)
    nonemptyWeight _ w

example : ¬EncodedSemigroupWordProblem noSemigroupRel
    (((0, true), [(1, true)]), ((1, true), [(1, true)])) := by
  intro h
  have heq := congrArg semigroupZeroModel h
  simp only [semigroupZeroModel_apply] at heq
  exact Nat.zero_ne_one heq

example : ¬EncodedSemigroupWordProblem noSemigroupRel
    (((1, true), [(0, true)]), ((1, true), [(1, true)])) := by
  intro h
  have heq := congrArg semigroupZeroModel h
  simp only [semigroupZeroModel_apply] at heq
  exact Nat.zero_ne_one heq

example : EncodedSemigroupWordProblem identify (((0, true), []), ((1, true), [])) := by
  change PresentedSemigroup.mk (relations inverseNonemptyWord identify) sa =
    PresentedSemigroup.mk (relations inverseNonemptyWord identify) sb
  exact PresentedSemigroup.mk_eq_mk_of_rel (Or.inr (show identify sa sb from ⟨rfl, rfl⟩))
