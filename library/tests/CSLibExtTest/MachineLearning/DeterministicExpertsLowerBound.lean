/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DeterministicExpertsLowerBound

/-!
# Tests for `CSLibExt.MachineLearning.DeterministicExpertsLowerBound`

* Against the algorithm that always plays the first of two actions, over `5` rounds, a sequence of
  losses in `{0, 1}` makes the algorithm lose `5` while the best action loses `⌊5 / 2⌋ = 2`, so
  the external regret is `3`.
* Against follow the leader on two actions, which plays the action with the smaller earlier loss
  and the first action on a tie, the algorithm loses `T` while the best action loses `⌊T / 2⌋`.
* With one action, the external regret on the sequence is `0`.
-/

namespace CSLibExtTest.MachineLearning.DeterministicExpertsLowerBound

open MathlibExt.GameTheory.Regret Cslib.MachineLearning.OnlineExperts

-- The algorithm that always plays the first of two actions, over `5` rounds.
example : ∃ loss : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1,
    (∀ t i, (loss t i : ℝ) = 0 ∨ (loss t i : ℝ) = 1) ∧
    expectedLoss
      (fun (t : Fin 5) i => (decision (ofDeterministic fun _ _ => 0) loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) = 5 ∧
    bestLoss loss 5 = 2 ∧
    externalRegret
      (fun (t : Fin 5) i => (decision (ofDeterministic fun _ _ => 0) loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) = 3 := by
  obtain ⟨loss, h0, h1, h2, h3⟩ :=
    exists_loss_expectedLoss_eq_and_bestLoss_eq (X := Fin 2) (fun _ _ => 0) 5
  have hm : (5 / Fintype.card (Fin 2) : ℕ) = 2 := by simp
  rw [hm] at h2 h3
  refine ⟨loss, h0, by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
  rw [h3]
  norm_num

/-- Follow the leader on two actions: play the action with the smaller total loss over the earlier
rounds, and the first action on a tie. -/
noncomputable def followLeader (t : ℕ) (h : Fin t → Fin 2 → Set.Icc (0 : ℝ) 1) : Fin 2 :=
  if ∑ s, (h s 0 : ℝ) ≤ ∑ s, (h s 1 : ℝ) then 0 else 1

-- Follow the leader loses `T` while the best action loses `⌊T / 2⌋`.
example (T : ℕ) : ∃ loss : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1,
    expectedLoss
      (fun (t : Fin T) i => (decision (ofDeterministic followLeader) loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) = T ∧
    bestLoss loss T = (T / 2 : ℕ) := by
  obtain ⟨loss, -, h1, h2, -⟩ := exists_loss_expectedLoss_eq_and_bestLoss_eq followLeader T
  exact ⟨loss, h1, by simpa using h2⟩

-- With one action, the external regret on the sequence is `0`.
example (choose : (t : ℕ) → (Fin t → Unit → Set.Icc (0 : ℝ) 1) → Unit) (T : ℕ) :
    ∃ loss : ℕ → Unit → Set.Icc (0 : ℝ) 1,
      externalRegret (fun (t : Fin T) i => (decision (ofDeterministic choose) loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) = 0 := by
  obtain ⟨loss, -, -, -, h3⟩ := exists_loss_expectedLoss_eq_and_bestLoss_eq choose T
  refine ⟨loss, ?_⟩
  rw [h3]
  simp

end CSLibExtTest.MachineLearning.DeterministicExpertsLowerBound
