/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.AccessControl.ChineseWallMinimumSubjects

/-!
# Tests for the minimum number of subjects that can access a conflict class

Three objects in one conflict-of-interest class, each in its own company dataset, need exactly
three subjects, so two subjects do not suffice; a class with no objects needs none; and a class
of infinitely many objects, all in one company dataset, needs exactly one subject.
-/

namespace ChineseWallMinimumSubjectsTest

open Cslib.Security.AccessControl.ChineseWall

/-- One conflict-of-interest class for three objects. -/
def coi3 : Fin 3 → Unit := fun _ => ()

/-- Each of the three objects is its own company dataset, so the datasets refine the class. -/
theorem sameClass3 : coi3.FactorsThrough (id : Fin 3 → Fin 3) := fun _ _ _ => rfl

/-- The three company datasets of the class need exactly three subjects. -/
example : IsLeast {n : ℕ | ∃ N, (model (Fin n) coi3 id sameClass3).2.CanReach
    (model (Fin n) coi3 id sameClass3).1 N ∧ ∀ c, coi3 c = () → ∃ u, N u c = true} 3 := by
  have h := isLeast_card_subjects_accessing_conflictClass_of_finite sameClass3 () (Set.toFinite _)
  have h3 : (id '' {c | coi3 c = ()}).ncard = 3 := by
    simp [coi3, Set.ncard_univ]
  rwa [h3] at h

/-- Two subjects cannot reach a history in which every object of the class has been accessed. -/
example : ¬ ∃ N, (model (Fin 2) coi3 id sameClass3).2.CanReach
    (model (Fin 2) coi3 id sameClass3).1 N ∧ ∀ c, coi3 c = () → ∃ u, N u c = true := by
  intro h2
  have h := (isLeast_card_subjects_accessing_conflictClass_of_finite sameClass3 ()
    (Set.toFinite _)).2 h2
  have h3 : (id '' {c | coi3 c = ()}).ncard = 3 := by
    simp [coi3, Set.ncard_univ]
  omega

/-- Labels with every object in the class `false`, so the class `true` has no objects. -/
def coiFalse : Fin 3 → Bool := fun _ => false

/-- Each object is its own company dataset, so the datasets refine the classes. -/
theorem sameClassFalse : coiFalse.FactorsThrough (id : Fin 3 → Fin 3) := fun _ _ _ => rfl

/-- A class with no objects needs no subjects. -/
example : IsLeast {n : ℕ | ∃ N, (model (Fin n) coiFalse id sameClassFalse).2.CanReach
    (model (Fin n) coiFalse id sameClassFalse).1 N ∧
      ∀ c, coiFalse c = true → ∃ u, N u c = true} 0 := by
  have h := isLeast_card_subjects_accessing_conflictClass_of_finite sameClassFalse true
    (Set.toFinite _)
  have h0 : (id '' {c | coiFalse c = true}).ncard = 0 := by
    simp [coiFalse]
  rwa [h0] at h

/-- All natural numbers in one conflict-of-interest class and one company dataset. -/
theorem sameClassNat : (fun _ : ℕ => ()).FactorsThrough (fun _ : ℕ => ()) := fun _ _ _ => rfl

/-- A class of infinitely many objects, all in one company dataset, needs exactly one subject:
one subject assigned every object permits every finite list of requests. -/
example : IsLeast {n : ℕ | ∃ σ : {c : ℕ // (fun _ : ℕ => ()) c = ()} → Fin n,
    ∀ L : List {c : ℕ // (fun _ : ℕ => ()) c = ()},
    ∃ N, (model (Fin n) (fun _ : ℕ => ()) (fun _ : ℕ => ()) sameClassNat).2.MTr
      (model (Fin n) (fun _ : ℕ => ()) (fun _ : ℕ => ()) sameClassNat).1
      (L.map fun c => (σ c, c.1, true)) N} 1 := by
  have h := isLeast_card_subjects_accessing_conflictClass sameClassNat () (Set.toFinite _)
  have h1 : ((fun _ : ℕ => ()) '' {c : ℕ | () = ()}).ncard = 1 := by
    simp
  rwa [h1] at h

end ChineseWallMinimumSubjectsTest
