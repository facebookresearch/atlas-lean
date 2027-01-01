/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray.DC3
meta import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray.DC3
meta import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray

/-! # DC3 tests for short texts, equal letters, recursion and word-RAM checkpoints -/

namespace Cslib.Algorithms.Lean.SuffixArray.DC3Tests

open DC3

-- All three residues for the length, including the extra sample at the end of a singleton.
#guard sample 0 == []
#guard sample 1 == [1]
#guard sample 2 == [1]
#guard sample 6 == [1, 4, 2, 5]
#guard sample 7 == [1, 4, 7, 2, 5]
#guard sample 8 == [1, 4, 7, 2, 5]

-- Input size and preprocessing cost are independent of tie breaking.
example {α : Type*} [ord : LinearOrder α] {text : List α}
    (sorted : TimeM ℕ (LetterOrder text)) :
    (letterInput sorted).ret.length = 2 * text.length + 1 ∧
    (letterInput sorted).time = sorted.time + 1 + 4 * text.length := by
  have h : sorted.ret.val.length = text.length :=
    sorted.ret.property.1.length_eq.trans List.length_zipIdx
  simp [letterInput, h, two_mul]

-- The packet describes a sort of letters, not a supplied ranking of suffixes.
#guard (letterInput ⟨sortLetters [42, 0, 88, 0, 88, 0], 10⟩).ret ==
  [6, 1, 3, 5, 0, 2, 4, 1, 0, 0, 1, 1, 0]
#guard (letterInput ⟨sortLetters [42, 0, 88, 0, 88, 0], 10⟩).time == 35
#guard rankTable 6 (sortLetters [42, 0, 88, 0, 88, 0]).val == (#[2, 1, 3, 1, 3, 1], 3)

#guard (build []).1 == []
#guard (build [1]).1 == [0]
#guard (build [1, 1]).1 == [1, 0]
#guard (build [1, 2]).1 == [0, 1]
-- The dummy leads triple order but neither the retained sample nor the answer contains it.
#guard (build [1, 1, 1, 1]).2 ==
  [[1, 1, 1, 1], [4, 2, 1], [3, 1, 2], [2, 1], [3, 0], [3, 2, 1, 0]]
-- The equal triples at positions 1 and 2 force recursion; their final order reverses.
#guard reduce [1, 1, 1, 1, 1, 1] == ([5, 4, 1, 2], [3, 2, 3, 1], 3)
#guard (build [1, 1, 1, 1, 1, 1]).2.length == 12
#guard (build [1, 1, 1, 1, 1, 1]).1 == [5, 4, 3, 2, 1, 0]
#guard (build [2, 1, 3, 1, 3, 1]).1 == suffixArray [42, 0, 88, 0, 88, 0]

open Cslib.Computability.Machines.WordRAM

-- A store of the initial zero register changes the only cell between the two checkpoints.
example : ∃ s, RunsWith [.store 0 0] id id [1] 1 s [[1], [0]] := by
  let start : State 1 1 := ⟨0, fun _ => 0, fun i =>
    if h : i.val < [1].length then BitVec.ofNat 1 ([1].get ⟨i.val, h⟩) else 0⟩
  let finish := { start with pc := 1, mem := Function.update start.mem 0 0 }
  have hs : step (.store 0 0) start = some finish := by rw [step_store]; rfl
  refine ⟨finish, by decide, ?_, id, strictMono_id, ?_⟩
  · rw [runsIn_iff]
    refine ⟨fun m => ⟨le_rfl, Nat.lt_two_pow_self.le⟩, ?_⟩
    rw [runExact_succ]
    change (step (.store 0 0) start).bind (runExact [.store 0 0] 0) = _
    rw [hs, Option.bind_some, runExact_zero]
    rfl
  · intro i
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with h | h <;> subst i
    · refine ⟨start, 0, rfl, fun j => ?_⟩
      rw [(by decide : ∀ k : Fin 1, k = 0) j]
      exact ⟨by decide, rfl⟩
    · refine ⟨finish, 0, hs, fun j => ?_⟩
      rw [(by decide : ∀ k : Fin 1, k = 0) j]
      exact ⟨by decide, rfl⟩

-- An unsigned input word must fit before conversion to a bit vector.
example : ¬ ∃ s, RunsWith [] id id [2] 0 s [] := by
  rintro ⟨s, fit, _⟩
  exact (by decide : ¬ 2 < 2 ^ id [2].length) (fit 2 (by simp))

-- Even two identical checkpoints require two different observation times.
example : ¬ ∃ s, RunsWith [] id id [] 0 s [[], []] := by
  rintro ⟨s, _, _, time, strict, _⟩
  have h := strict (show (0 : Fin 2) < 1 by decide)
  exact (by decide : ∀ i j : Fin 1, ¬ i < j) _ _ h

end Cslib.Algorithms.Lean.SuffixArray.DC3Tests
