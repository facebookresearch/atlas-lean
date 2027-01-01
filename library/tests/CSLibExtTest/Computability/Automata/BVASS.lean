/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.BVASS

namespace BVASSTest

open Cslib.Automata

-- In dimension zero both children can be copies of the same leaf.
example :
    let B : BVASS Bool 0 := { unary := ∅, splits := {(false, true, true)} }
    B.Reachable false {true} := by
  intro B
  have leaf : B.Witness {true} (true, 0) := .leaf rfl
  exact ⟨.split (by simp [B]) leaf leaf⟩

private def counters : BVASS Bool 1 where
  unary := {(false, fun _ ↦ -1, true)}
  splits := {(true, false, false)}

-- The two children consume one counter each.
example : Nonempty (counters.Witness {true} (true, fun _ ↦ 2)) := by
  have child : counters.Witness {true} (false, fun _ ↦ 1) :=
    .unary (u := fun _ ↦ -1) (r := true) (w := 0) (by simp [counters])
      (fun _ ↦ by simp) (.leaf rfl)
  exact ⟨.split (by simp [counters]) child child⟩

-- The same decrement cannot take a zero counter to a natural number.
example : ¬ counters.Reachable false {true} := by
  rintro ⟨tree⟩
  generalize hc : (false, (0 : Fin 1 → ℕ)) = c at tree
  cases tree with
  | leaf h => simp_all
  | @unary q r u v w rule update _ =>
    have hv : v = 0 := (congrArg Prod.snd hc).symm
    simp [counters] at rule
    have step := update 0
    simp [hv, rule.2.1] at step
  | split rule => simp_all [counters]
  | test rule => simp [counters] at rule

private def testOnly : BVASS Bool 2 where
  unary := ∅
  splits := ∅
  tests := {(false, true)}

example : testOnly.Reachable false {true} :=
  ⟨.test (r := true) (by simp [testOnly]) (.leaf rfl)⟩

-- Zero in the first coordinate does not enable a full zero test.
example : ¬ Nonempty (testOnly.Witness {true} (false, fun i ↦ i.val)) := by
  rintro ⟨tree⟩
  generalize hc : (false, fun i : Fin 2 ↦ i.val) = c at tree
  cases tree with
  | leaf h => simp_all
  | unary rule => simp [testOnly] at rule
  | split rule => simp [testOnly] at rule
  | test =>
    have h := congrArg (fun z : VASS.Config Bool 2 ↦ z.2 1) hc
    exact absurd h (show (1 : ℕ) ≠ 0 by decide)

-- Repeating a zero test forever cannot supply a finite witness.
example :
    let B : BVASS Unit 0 := { unary := ∅, splits := ∅, tests := {((), ())} }
    ¬ B.Reachable () ∅ := by
  intro B
  rintro ⟨tree⟩
  generalize ((), (0 : Fin 0 → ℕ)) = c at tree
  induction tree with
  | leaf h => exact h
  | unary rule => simp [B] at rule
  | split rule => simp [B] at rule
  | test _ _ ih => exact ih

-- An ordinary VASS with one labelled step has a reachable target after erasure.
example :
    let A : VASS Unit Bool 1 := ⟨by decide, {⟨false, some (), 0, true⟩}, false, {true}⟩
    ∃ w, w ∈ A.language .reachability := by
  intro A
  apply A.toBVASS_reachable_iff.mp
  refine ⟨.unary (r := true) (u := 0) (w := 0) ?_ (fun _ ↦ by simp) (.leaf rfl)⟩
  exact (A.mem_toBVASS_unary_iff _ _ _).mpr ⟨some (), by simp [A]⟩

end BVASSTest
