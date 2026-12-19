/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DynamicRegretLowerBound
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.MachineLearning.DynamicRegretLowerBound`

* Against every algorithm on three actions over `6` rounds, a sequence of losses in `{0, 1}` and a
  sequence of actions of total loss `0` make the expected loss of the algorithm at least `4`, and
  its regret against the best sequence of actions at least `4`.
* Against the uniform algorithm on two actions, which puts probability `1/2` on each action in
  every round, the expected loss over `T` rounds is at least `T / 2`.
* With one action, the bound is `0`.
-/

namespace CSLibExtTest.MachineLearning.DynamicRegretLowerBound

open Convexity Finset MathlibExt.GameTheory.Regret Cslib.MachineLearning.OnlineExperts

-- Every algorithm on three actions over `6` rounds.
example (H : Policy (Fin 3)) : ∃ (loss : ℕ → Fin 3 → Set.Icc (0 : ℝ) 1) (g : ℕ → Fin 3),
    ∑ t ∈ range 6, (loss t (g t) : ℝ) = 0 ∧
    4 ≤ expectedLoss (fun (t : Fin 6) i => (decision H loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) ∧
    4 ≤ expectedLoss (fun (t : Fin 6) i => (decision H loss t.val).weights i)
        (fun t i => (loss t.val i : ℝ)) -
      univ.inf' univ_nonempty (fun g' : Fin 6 → Fin 3 => ∑ t, (loss t.val (g' t) : ℝ)) := by
  obtain ⟨loss, g, -, h0, h1, h2⟩ := exists_loss_and_actions_mul_le_expectedLoss H 6
  have h : ((6 : ℕ) : ℝ) * (1 - 1 / Fintype.card (Fin 3)) = 4 := by norm_num
  rw [h] at h1 h2
  exact ⟨loss, g, h0, h1, h2⟩

/-- The uniform algorithm on two actions. -/
noncomputable def uniform : Policy (Fin 2) := fun _ _ =>
  StdSimplex.ofWeights (fun _ => 1 / 2) (fun _ => by norm_num) (by norm_num)

-- Its expected loss over `T` rounds is at least `T / 2`.
example (T : ℕ) : ∃ loss : ℕ → Fin 2 → Set.Icc (0 : ℝ) 1,
    (T : ℝ) / 2 ≤ expectedLoss (fun (t : Fin T) i => (decision uniform loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) := by
  obtain ⟨loss, -, -, -, h1, -⟩ := exists_loss_and_actions_mul_le_expectedLoss uniform T
  refine ⟨loss, le_of_eq_of_le ?_ h1⟩
  norm_num
  ring

-- With one action, the bound is `0`.
example (H : Policy Unit) (T : ℕ) : ∃ loss : ℕ → Unit → Set.Icc (0 : ℝ) 1,
    0 ≤ expectedLoss (fun (t : Fin T) i => (decision H loss t.val).weights i)
      (fun t i => (loss t.val i : ℝ)) := by
  obtain ⟨loss, -, -, -, h1, -⟩ := exists_loss_and_actions_mul_le_expectedLoss H T
  refine ⟨loss, le_of_eq_of_le ?_ h1⟩
  simp

end CSLibExtTest.MachineLearning.DynamicRegretLowerBound
