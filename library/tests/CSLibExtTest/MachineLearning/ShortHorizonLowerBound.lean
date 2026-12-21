/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ShortHorizonLowerBound
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Tests for `CSLibExt.MachineLearning.ShortHorizonLowerBound`

* With eight actions and three rounds, every algorithm loses `3/2` on average over the eight
  strings, while some action never loses.
* When `T < log₂ N`, as in the page's "in particular" sentence, `2^T ≤ N`, and the mean external
  regret of every algorithm is `T/2`.
* With one action and no rounds, the mean expected loss is `0`.
-/

namespace CSLibExtTest.MachineLearning.ShortHorizonLowerBound

open Finset MathlibExt.GameTheory.Regret Cslib.MachineLearning.OnlineExperts

-- Eight actions, three rounds.
example : ∃ loss : (Fin 3 → Bool) → ℕ → Fin 8 → Set.Icc (0 : ℝ) 1,
    (∀ w, ∃ i, ∑ t ∈ range 3, (loss w t i : ℝ) = 0) ∧
    ∀ H : Policy (Fin 8),
      (∑ w, expectedLoss (fun (t : Fin 3) i => (decision H (loss w) t.val).weights i)
          (fun t i => (loss w t.val i : ℝ))) / 2 ^ 3 = 3 / 2 := by
  obtain ⟨loss, -, h0, -, hH⟩ := exists_losses_mean_expectedLoss_eq (X := Fin 8) (T := 3)
    (by simp)
  exact ⟨loss, h0, fun H => by simpa using (hH H).1⟩

-- When `T < log₂ N`, the mean external regret of every algorithm is `T/2`.
example {X : Type*} [Fintype X] [Nonempty X] {T : ℕ}
    (hT : (T : ℝ) < Real.logb 2 (Fintype.card X)) :
    ∃ loss : (Fin T → Bool) → ℕ → X → Set.Icc (0 : ℝ) 1, ∀ H : Policy X,
      (∑ w, externalRegret (fun (t : Fin T) i => (decision H (loss w) t.val).weights i)
          (fun t i => (loss w t.val i : ℝ))) / 2 ^ T = T / 2 := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hlt : (2 : ℝ) ^ (T : ℝ) < Fintype.card X :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) hN).mp hT
  rw [Real.rpow_natCast] at hlt
  have h2 : 2 ^ T ≤ Fintype.card X := by
    have : ((2 ^ T : ℕ) : ℝ) < Fintype.card X := by exact_mod_cast hlt
    exact_mod_cast this.le
  obtain ⟨loss, -, -, -, hH⟩ := exists_losses_mean_expectedLoss_eq h2
  exact ⟨loss, fun H => (hH H).2⟩

-- With one action and no rounds, the mean expected loss is `0`.
example : ∃ loss : (Fin 0 → Bool) → ℕ → Unit → Set.Icc (0 : ℝ) 1, ∀ H : Policy Unit,
    (∑ w, expectedLoss (fun (t : Fin 0) i => (decision H (loss w) t.val).weights i)
        (fun t i => (loss w t.val i : ℝ))) / 2 ^ 0 = 0 := by
  obtain ⟨loss, -, -, -, hH⟩ := exists_losses_mean_expectedLoss_eq (X := Unit) (T := 0) (by simp)
  exact ⟨loss, fun H => by simpa using (hH H).1⟩

end CSLibExtTest.MachineLearning.ShortHorizonLowerBound
