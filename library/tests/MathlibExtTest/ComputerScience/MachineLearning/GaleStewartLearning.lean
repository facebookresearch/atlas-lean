/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.MachineLearning.GaleStewartLearning

/-!
# Winning prefixes in the Boolean learning game

The first two rounds give opposite labels to the same point. A constant continuation of
the first round shows why a prefix forcing a learner win must include the second round.
In the play that a pair of strategies induces, round `0` is played from the empty history.
-/

namespace Cslib.MachineLearning.GaleStewartLearning

private def conflicting (i : ℕ) : Bool × Bool := (false, decide (i ≠ 0))

example : ∃ n ≥ 2, ∀ q, (∀ i < n, q i = conflicting i) →
    q ∈ learnerWins (Set.univ : Set (Bool → Bool)) := by
  have hw : conflicting ∈ learnerWins (Set.univ : Set (Bool → Bool)) := by
    refine ⟨2, Set.eq_empty_of_forall_notMem ?_⟩
    intro f hf
    have h₀ : f false = false := hf.2 0
    have h₁ : f false = true := hf.2 1
    exact Bool.false_ne_true (h₀.symm.trans h₁)
  obtain ⟨n, hn⟩ := learnerWins_isFinitelyDecidable _ conflicting hw
  refine ⟨n, ?_, hn⟩
  by_contra h
  have hagree : ∀ i < n, (false, false) = conflicting i := by
    intro i hi
    have : i = 0 := by omega
    subst i
    rfl
  obtain ⟨m, hm⟩ := hn (fun _ => (false, false)) hagree
  refine Set.nonempty_iff_ne_empty.mp ?_ hm
  exact ⟨id, Set.mem_univ _, fun _ => rfl⟩

example (A : AdversaryStrategy Bool) (L : LearnerStrategy Bool) :
    play A L 0 = (A [], L [] (A [])) := by
  rw [play_eq]
  simp [MathlibExt.SetTheory.Determinacy.history]

end Cslib.MachineLearning.GaleStewartLearning
