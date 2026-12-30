/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.ReverseTagSystem

/-!
# Tests for reverse tag systems

For the production `a ↦ aa` an unfinished singleton continues. A singleton at a
boundary halts. Deletion on the final emission instead gives a two-state cycle.
-/

namespace Cslib.ReverseTagSystemTest

open StateTransition StepFunction

private def double (w : List Unit) (h : w ≠ []) : PostTwoTagSystem Unit where
  system := ⟨2, by decide, fun _ => [(), ()]⟩
  deletion_eq := rfl
  output_pos _ := Nat.zero_lt_succ _
  initial := w
  initial_ne_nil := h

private def pair := double [(), ()] (by decide)
private def single := double [()] (by decide)

/-- Deleting the whole old word leaves the first output token. -/
example : pair.toReverseTagSystem.step pair.toReverseTagSystem.initial =
    some [pair.first ()] := rfl

/-- Despite its length, this word lies inside a production and can still step. -/
example : pair.toReverseTagSystem.step [pair.first ()] = some (pair.production ()) := rfl

/-- The production finishes exactly at the second emission. -/
example : runSteps pair.toReverseTagSystem.step 2 pair.toReverseTagSystem.initial =
    some (pair.production ()) ∧ pair.IsBoundary (pair.production ()) :=
  ⟨rfl, ⟨by simp [pair, double, PostTwoTagSystem.production], rfl⟩⟩

/-- A singleton at a boundary halts without emitting a token. -/
example : single.toReverseTagSystem.step single.toReverseTagSystem.initial = none :=
  single.step_singleton (.inl ()) single.represents_initial.1

private theorem post_halts : (eval single.system.step single.initial).Dom :=
  (mem_eval.mpr ⟨Relation.ReflTransGen.refl, rfl⟩ :
    single.initial ∈ eval single.system.step single.initial).elim fun h _ => h

/-- The halting equivalence applies even at a one-letter initial word. -/
example : (eval single.toReverseTagSystem.step single.toReverseTagSystem.initial).Dom :=
  single.halts_iff.mpr post_halts

-- In the final-emission convention false denotes a₁, and true denotes a₂.
private def lastDeletion : ReverseTagSystem Bool where
  produce _ tail := !tail
  deletion b := if b then 0 else 2
  initial := [false]
  initial_ne_nil := by decide

/-- The alternative convention cycles between the singleton and the pair. -/
example : lastDeletion.step [false] = some [false, true] ∧
    lastDeletion.step [false, true] = some [false] := ⟨rfl, rfl⟩

/-- In that cycle the reverse run diverges even though the Post run halts. -/
example : (eval single.system.step single.initial).Dom ∧
    ¬ (eval lastDeletion.step lastDeletion.initial).Dom := by
  refine ⟨post_halts, fun h => ?_⟩
  have e := Part.get_mem h
  refine evalInduction (C := fun v => v = [false] ∨ v = [false, true] → False) e ?_ (.inl rfl)
  rintro _ _ ih (rfl | rfl)
  · exact ih [false, true] rfl (.inr rfl)
  · exact ih [false] rfl (.inl rfl)

/-- The old head alone selects a length-one output, immediately at a boundary. -/
example :
    let P : PostTwoTagSystem Bool :=
      ⟨⟨2, by decide, fun a => [a]⟩, rfl, fun _ => Nat.zero_lt_succ _, [true, false], by decide⟩
    ∃ v, runSteps P.toReverseTagSystem.step 1 P.toReverseTagSystem.initial = some v ∧
      P.Represents [true] v := by
  intro P
  exact P.simulation P.represents_initial rfl

end Cslib.ReverseTagSystemTest
