/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ConjunctiveQueryEntailment

/-! # Boolean queries with empty bodies, repeated arguments and infinite models -/

namespace Cslib.Databases.ConjunctiveQueries.BooleanQueryTests

open BooleanQuery

private def emptyDB : DB := fun _ => ∅

-- The same variable is tested twice. Variable 1 is unused.
private def loopQuery : BooleanQuery := ⟨2, [(0, [0, 0])], by decide⟩

private def edges : DB := fun r => if r = Nat.pair 2 0 then {[2, 3], [4, 4]} else ∅

example : Holds (tableModel edges) loopQuery := by
  rw [holds_tableModel_iff, WithConstants.answers_ofCQ, mem_answers]
  exact ⟨fun _ => 4, by unfold Satisfies; decide, rfl⟩

example : ¬ Holds (tableModel (fun _ => {[2, 3]})) loopQuery := by
  rw [holds_tableModel_iff, WithConstants.answers_ofCQ, mem_answers]
  rintro ⟨f, h, _⟩
  have he := h (Nat.pair 2 0, [0, 0]) (by decide)
  simp at he
  omega

example : [] ∈ WithConstants.answers emptyDB (WithConstants.ofCQ
    (toCQ ⟨0, [], by simp⟩)) :=
  (holds_tableModel_iff _ _).mp (holds_empty _ 0)

example : Holds (tableModel emptyDB) ⟨3, [], by simp⟩ := holds_empty _ 3

-- The sentence permits every infinite model but requires a loop in finite ones.
private def sat (M : Model.{0}) (_ : Unit) : Prop := Infinite M ∨ Holds M loopQuery

example : problem (fun _ => True) sat true (Encodable.encode ((), loopQuery)) := by
  rw [← fixedProblem_iff]
  refine ⟨(), rfl, fun M _ hfin h => ?_⟩
  exact h.resolve_left (hfin rfl).not_infinite

example : ¬ Entails (fun _ => True) sat false () loopQuery := by
  rw [not_entails_iff]
  refine ⟨tableModel emptyDB, trivial, by simp, .inl (inferInstanceAs (Infinite ℕ)), ?_⟩
  rw [holds_tableModel_iff, WithConstants.answers_ofCQ, mem_answers]
  rintro ⟨f, h, _⟩
  exact Finset.notMem_empty _ (h (Nat.pair 2 0, [0, 0]) (by decide))

example : Encodable.decode (Encodable.encode ((), loopQuery)) = some ((), loopQuery) :=
  Encodable.encodek _

-- Wrong outer and atom tags, a zero-arity atom and a variable just out of scope.
private theorem rejects (t : ℕ × ℕ × List (ℕ × ℕ × List ℕ)) (h : ¬ WellFormed t) :
    Encodable.decode (α := BooleanQuery) (Encodable.encode t) = none := by
  rw [Encodable.decode_ofEquiv taggedEquiv]
  change (Encodable.decodeSubtype (P := WellFormed) (Encodable.encode t)).map
    taggedEquiv.symm = none
  rw [Encodable.decodeSubtype, Encodable.encodek]
  simp [h]

example : ∀ t ∈ ([(1, 0, []), (0, 1, [(0, 0, [0])]), (0, 1, [(1, 0, [])]),
    (0, 1, [(1, 0, [1])])] : List (ℕ × ℕ × List (ℕ × ℕ × List ℕ))),
    Encodable.decode (α := BooleanQuery) (Encodable.encode t) = none := by
  intro t ht
  apply rejects
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide

end Cslib.Databases.ConjunctiveQueries.BooleanQueryTests
