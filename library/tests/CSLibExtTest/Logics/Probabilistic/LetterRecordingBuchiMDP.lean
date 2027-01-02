/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.LetterRecordingBuchiMDP

/-!
# Tests for the letter-recording MDP of a probabilistic Büchi automaton

For the automaton with states `false` and `true`, one letter `()`, transitions to each state with
probability `1/2`, initial state `false` with probability one, and accepting state `true`: the
initial distribution of its letter-recording MDP puts mass one on `(false, none)` and none on
`(true, some ())`; action `()` leads from `(false, none)` to `(true, some ())` with weight `1/2` and
to `(true, none)` with weight zero; and the labels record the letter last read and acceptance.
-/

namespace CSLibExtTest.Logics.Probabilistic.LetterRecordingBuchiMDP

open Cslib.Probabilistic.MarkovDecisionProcessWanted
open Cslib.Probabilistic.LetterRecordingBuchiMDP

/-- The automaton with states `false` and `true`, one letter, transitions to each state with
probability `1/2`, initial state `false` with probability one, and accepting state `true`. -/
private def coin : RationalPBA Bool Unit where
  trans := fun _ _ _ => 1 / 2
  init := fun q => if q then 0 else 1
  accepting := {true}
  trans_nonneg := fun _ _ _ => by norm_num
  trans_sum := fun _ _ => by simp
  init_nonneg := fun q => by cases q <;> simp
  init_sum := by simp

/-- The initial distribution of the letter-recording MDP of `coin` gives mass one to
`(false, none)`. -/
theorem letterRecordingInitial_false_none : coin.letterRecordingInitial (false, none) = 1 := by
  rw [RationalPBA.letterRecordingInitial_apply]
  simp [coin]

/-- The initial distribution of the letter-recording MDP of `coin` gives mass zero to
`(true, some ())`. -/
theorem letterRecordingInitial_true_some : coin.letterRecordingInitial (true, some ()) = 0 := by
  rw [RationalPBA.letterRecordingInitial_apply]
  simp

/-- In the letter-recording MDP of `coin` started at `(false, none)`, action `()` leads from
`(false, none)` to `(true, some ())` with weight `1/2`. -/
theorem weight_false_none_true_some :
    weight (coin.letterRecordingMDP false) (false, none) () (true, some ()) =
      ENNReal.ofReal (1 / 2) := by
  rw [RationalPBA.letterRecordingMDP_weight]
  simp [coin]

/-- In the letter-recording MDP of `coin` started at `(false, none)`, action `()` leads from
`(false, none)` to `(true, none)` with weight zero. -/
theorem weight_false_none_true_none :
    weight (coin.letterRecordingMDP false) (false, none) () (true, none) = 0 := by
  rw [RationalPBA.letterRecordingMDP_weight]
  simp

/-- In the letter-recording MDP of `coin`, the label of the accepting state `(true, none)` contains
the accepting proposition `none` and not the letter proposition `some ()`. -/
theorem label_true_none :
    none ∈ (coin.letterRecordingMDP false).label (true, none) ∧
      some () ∉ (coin.letterRecordingMDP false).label (true, none) := by
  simp [RationalPBA.mem_letterRecordingMDP_label, coin]

/-- In the letter-recording MDP of `coin`, the label of the non-accepting state `(false, some ())`
contains the letter proposition `some ()` and not the accepting proposition `none`. -/
theorem label_false_some :
    some () ∈ (coin.letterRecordingMDP false).label (false, some ()) ∧
      none ∉ (coin.letterRecordingMDP false).label (false, some ()) := by
  simp [RationalPBA.mem_letterRecordingMDP_label, coin]

/-- The initial state of the letter-recording MDP of `coin` started at `false` is
`(false, none)`. -/
theorem initial_eq : (coin.letterRecordingMDP false).initial = (false, none) :=
  RationalPBA.letterRecordingMDP_initial coin false

end CSLibExtTest.Logics.Probabilistic.LetterRecordingBuchiMDP
