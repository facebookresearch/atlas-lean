/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.RegretSwapInternal
import Mathlib.Tactic

/-!
# Tests for the comparison of swap, internal and external regret

* On two actions, swap regret is at most twice the internal regret.
* With uniform play on three actions over three rounds against the losses `(0, 1, 1)`, internal
  regret is `1` and swap regret `2`, so the factor `N - 1 = 2` is attained, and swap regret is
  `N - 1` times internal regret for every `N ≥ 2`.
* Over one period of six rounds on three actions, external regret is `0` and swap regret `3`.
* Swap regret can be more than `100` times a positive external regret, and the deterministic plays
  of the separation are probability distributions, so external regret is at most swap regret
  there, as for all distributions.
-/

namespace MathlibExtTest.GameTheory.RegretSwapInternal

open MathlibExt.GameTheory.Regret

-- On two actions the factor is `2`.
example {T : ℕ} (play loss : Fin T → Fin 2 → ℝ) :
    swapRegret play loss ≤ 2 * internalRegret play loss := by
  simpa using swapRegret_le_card_mul_internalRegret play loss

-- Uniform play on three actions over three rounds against `(0, 1, 1)`.
example : internalRegret (fun (_ : Fin 3) (_ : Fin 3) => 1 / (3 : ℝ))
      (fun (_ : Fin 3) (i : Fin 3) => if i = 0 then (0 : ℝ) else 1) = 1 ∧
    swapRegret (fun (_ : Fin 3) (_ : Fin 3) => 1 / (3 : ℝ))
      (fun (_ : Fin 3) (i : Fin 3) => if i = 0 then (0 : ℝ) else 1) = 2 := by
  obtain ⟨-, h1, h2⟩ := internalRegret_eq_one_swapRegret_eq_of_uniform (N := 3) (by norm_num)
  refine ⟨by exact_mod_cast h1, ?_⟩
  have : swapRegret (fun (_ : Fin 3) (_ : Fin 3) => 1 / ((3 : ℕ) : ℝ))
      (fun (_ : Fin 3) (i : Fin 3) => if i = 0 then (0 : ℝ) else 1) = (3 : ℕ) - 1 := h2
  norm_num at this ⊢
  linarith

-- Swap regret `N - 1` times internal regret, for every `N ≥ 2`.
example (N : ℕ) [NeZero N] (hN : 2 ≤ N) : ∃ play loss : Fin N → Fin N → ℝ,
    swapRegret play loss = (N - 1) * internalRegret play loss := by
  obtain ⟨-, h1, h2⟩ := internalRegret_eq_one_swapRegret_eq_of_uniform hN
  exact ⟨_, _, by rw [h2, h1, mul_one]⟩

-- One period: six rounds, external regret `0` and swap regret `3`.
example : ∃ play loss : Fin 6 → Fin 3 → ℝ, (∀ t, ∃ a, play t = Pi.single a 1) ∧
    (∀ t i, loss t i = 0 ∨ loss t i = 1) ∧ externalRegret play loss = 0 ∧
      swapRegret play loss = 3 := by
  simpa using exists_externalRegret_eq_zero_swapRegret_eq 1

-- Swap regret more than `100` times a positive external regret.
example : ∃ (T : ℕ) (play loss : Fin T → Fin 3 → ℝ), 0 < externalRegret play loss ∧
    100 * externalRegret play loss < swapRegret play loss := by
  obtain ⟨T, play, loss, -, -, hpos, hlt⟩ := exists_externalRegret_pos_lt_swapRegret_div 100
  exact ⟨T, play, loss, hpos, (lt_div_iff₀ hpos).1 hlt⟩

-- No linear bound `R_swap ≤ c * R_ext + d` holds on three actions.
example : ¬ ∃ c d : ℝ, ∀ (T : ℕ) (play loss : Fin T → Fin 3 → ℝ),
    (∀ t, ∃ a, play t = Pi.single a 1) → (∀ t i, loss t i = 0 ∨ loss t i = 1) →
      swapRegret play loss ≤ c * externalRegret play loss + d := by
  rintro ⟨c, d, h⟩
  exact not_exists_swapRegret_le_externalRegret ⟨fun x => c * x + d, h⟩

-- Deterministic plays are probability distributions, so external regret is at most swap regret.
example {T : ℕ} (play loss : Fin T → Fin 3 → ℝ) (hplay : ∀ t, ∃ a, play t = Pi.single a 1) :
    externalRegret play loss ≤ swapRegret play loss := by
  refine externalRegret_le_swapRegret play loss fun t => ?_
  obtain ⟨a, ha⟩ := hplay t
  rw [ha, isSimplex_iff]
  refine ⟨fun b => ?_, by simp⟩
  by_cases hb : b = a <;> simp [hb]

end MathlibExtTest.GameTheory.RegretSwapInternal
