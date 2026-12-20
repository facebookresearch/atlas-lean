/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Set.Finite.Basic
import MathlibExt.GroupTheory.InverseSemigroupPresentation

/-! Tests for signed words and inverse semigroup and monoid presentations. -/

open MetaMathlibExt.InverseSemigroupPresentation

private def a : Word (Fin 2) := FreeMonoid.of (0, true)
private def b : Word (Fin 2) := FreeMonoid.of (1, true)
private def sa : NonemptyWord (Fin 2) := FreeSemigroup.of (0, true)
private def sb : NonemptyWord (Fin 2) := FreeSemigroup.of (1, true)

example : inverseWord (a * inverseWord b) = b * inverseWord a := rfl
example : inverseNonemptyWord (sa * inverseNonemptyWord sb) = sb * inverseNonemptyWord sa := rfl

private def killA (u v : Word (Fin 2)) : Prop := u = a ∧ v = 1

example : wordProblem killA (b * a) b := by
  change monoidWord killA (b * a) = monoidWord killA b
  rw [map_mul, monoidWord_eq_of_rel (rel := killA) (u := a) (v := 1) ⟨rfl, rfl⟩,
    map_one, mul_one]

example : IsPositiveSpecial killA := by
  refine ⟨fun _ _ h ↦ h.2, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨FreeMonoid.of_ne_one _, by simp [a]⟩

private def identify (u v : NonemptyWord (Fin 2)) : Prop := u = sa ∧ v = sb

example : IsFinitePresentation killA := by
  refine ⟨inferInstance, (Set.finite_singleton (a, 1)).subset ?_⟩
  rintro ⟨u, v⟩ h
  change u = a ∧ v = 1 at h
  obtain ⟨rfl, rfl⟩ := h
  simp

example : IsFiniteSemigroupPresentation identify := by
  refine ⟨inferInstance, (Set.finite_singleton (sa, sb)).subset ?_⟩
  rintro ⟨u, v⟩ h
  change u = sa ∧ v = sb at h
  obtain ⟨rfl, rfl⟩ := h
  simp

-- Finitely many relations do not make an infinite generating alphabet finite.
example : ¬ IsFinitePresentation (fun _ _ : Word ℕ ↦ False) := fun h ↦
  (not_finite_iff_infinite.mpr inferInstance : ¬ Finite ℕ) h.1

example : ¬ IsFiniteSemigroupPresentation (fun _ _ : NonemptyWord ℕ ↦ False) := fun h ↦
  (not_finite_iff_infinite.mpr inferInstance : ¬ Finite ℕ) h.1

private abbrev identifyRelations := relations inverseNonemptyWord identify

example : semigroupWordProblem identify (sa * sb) (sb * sb) := by
  change PresentedSemigroup.mk identifyRelations (sa * sb) =
    PresentedSemigroup.mk identifyRelations (sb * sb)
  have h :
      PresentedSemigroup.mk identifyRelations sa = PresentedSemigroup.mk identifyRelations sb :=
    PresentedSemigroup.mk_eq_mk_of_rel (Or.inr (show identify sa sb from ⟨rfl, rfl⟩))
  simpa only [map_mul] using congrArg (· * PresentedSemigroup.mk identifyRelations sb) h

example : ∃! x,
    MutualInverse (PresentedSemigroup.mk identifyRelations (sa * inverseNonemptyWord sb)) x :=
  semigroup_existsUnique_inverse identify _

private def noR : Word (Fin 2) → Word (Fin 2) → Prop := fun _ _ ↦ False

-- Sending every signed letter to zero models the Vagner relations in the multiplicative
-- monoid of naturals. It distinguishes the empty word from a letter followed by its inverse.
private def evalZero : Word (Fin 2) →* ℕ := FreeMonoid.lift fun _ ↦ 0

private theorem evalZero_list (w : List (Fin 2 × Bool)) :
    evalZero (FreeMonoid.ofList w) = if w.isEmpty then 1 else 0 := by
  cases w <;> simp [evalZero, FreeMonoid.lift_ofList]

private theorem evalZero_inverse (w : Word (Fin 2)) : evalZero (inverseWord w) = evalZero w := by
  rw [← FreeMonoid.ofList_toList w, inverseWord, FreeMonoid.toList_ofList, evalZero_list,
    evalZero_list]
  cases w.toList <;> simp [FreeGroup.invRev]

private theorem evalZero_cases (w : Word (Fin 2)) : evalZero w = 0 ∨ evalZero w = 1 := by
  rw [← FreeMonoid.ofList_toList w, evalZero_list]
  split <;> simp

private def zeroModel : MonoidOf noR →* ℕ :=
  (conGen (relations inverseWord noR)).lift evalZero (Con.conGen_le.2 (by
    intro u v h
    change evalZero u = evalZero v
    rcases h with h | h
    · cases h with
      | sandwich =>
        simp only [map_mul, evalZero_inverse]
        rcases evalZero_cases v with h | h <;> simp [h]
      | commute w v => simp only [map_mul, Nat.mul_comm]
    · exact h.elim))

example : ¬wordProblem noR (a * inverseWord a) 1 := by
  intro h
  have heq : (0 : ℕ) = 1 := congrArg zeroModel h
  exact Nat.zero_ne_one heq

example : toGroupOf noR (monoidWord noR (a * inverseWord a)) = 1 := by
  rw [toGroupOf_monoidWord, map_mul]
  change PresentedGroup.mk _ (FreeGroup.mk a.toList) *
    PresentedGroup.mk _ (FreeGroup.mk (FreeGroup.invRev a.toList)) = 1
  rw [← FreeGroup.inv_mk, map_inv, mul_inv_cancel]

-- The displayed relation kills `a` even after passage to the presented group.
example : toGroupOf killA (monoidWord killA a) = 1 := by
  rw [toGroupOf_monoidWord]
  apply PresentedGroup.one_of_mem
  exact ⟨a, 1, ⟨rfl, rfl⟩, by rw [map_one, inv_one, mul_one]⟩

-- The interpretation sending `a` to the identity and `b` to a swap satisfies
-- the displayed group relation and therefore descends to the presented group.
private def groupAssign (i : Fin 2) : Equiv.Perm (Fin 2) :=
  if i = 0 then 1 else Equiv.swap 0 1

private theorem killA_groupRelators_eval :
    ∀ r ∈ groupRelators killA, FreeGroup.lift groupAssign r = 1 := by
  rintro _ ⟨u, v, ⟨rfl, rfl⟩, rfl⟩
  have ha : toFreeGroup a = FreeGroup.of (0 : Fin 2) := rfl
  rw [map_mul, map_inv, map_one, ha, FreeGroup.lift_apply_of]
  simp [groupAssign]

private def killAGroupModel : GroupOf killA →* Equiv.Perm (Fin 2) :=
  PresentedGroup.toGroup killA_groupRelators_eval

private theorem killAGroupModel_b :
    killAGroupModel (toGroupOf killA (monoidWord killA b)) = Equiv.swap 0 1 := by
  have hb : toFreeGroup b = FreeGroup.of (1 : Fin 2) := rfl
  rw [toGroupOf_monoidWord, hb]
  change PresentedGroup.toGroup killA_groupRelators_eval (PresentedGroup.of (1 : Fin 2)) = _
  rw [PresentedGroup.toGroup.of]
  simp [groupAssign]

example : toGroupOf killA (monoidWord killA b) ≠ 1 := by
  intro h
  have heq := killAGroupModel_b
  rw [h, map_one] at heq
  have hzero := congrArg (fun f : Equiv.Perm (Fin 2) ↦ f 0) heq
  simp at hzero
