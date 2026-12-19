/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StoppedExpertRegret
import Mathlib.Tactic

open Filter MathlibExt.GameTheory.StoppedExpertRegret
open scoped Topology

namespace MathlibExtTest.StoppedExpertRegret

-- The stopping coin comes after play: at stopping probability one there is a round, not zero.
example : IsLeast {L : ℝ | ∃ P : List Outcome → ℕ → ℝ, (∀ h m, P h m ∈ Set.Icc (0 : ℝ) 1) ∧
    Tendsto (fun n => capped false 0 P n [] 0) atTop (𝓝 L)} (1 / 2) := by
  have h := (stopping_value 1 (by norm_num) le_rfl).1
  norm_num at h ⊢
  exact h

-- r=1/2 gives continuation probability 4/5 and starting value 5/6. After a gap of two
-- the worse expert receives probability 1/8 and the remaining game value is 5/24.
example : Tendsto (fun n => capped false (4 / 5) (fun _ j => (1 / 2 : ℝ) ^ j / 2) n [] 2)
    atTop (𝓝 (5 / 24)) := by
  have h := (minimax_certificate (1 / 2) (by norm_num) (by norm_num) (fun _ _ => 0)
    (by intro _ _; constructor <;> norm_num) [] 2).2.2.2
  norm_num at h ⊢; exact h

-- One-round worst and fair need not agree for a non-minimax forecaster, even at a tie.
example : capped false (4 / 5) (fun _ _ => 1) 1 [] 0 = 1 ∧
    capped true (4 / 5) (fun _ _ => 1) 1 [] 0 = 1 / 2 := by
  norm_num [capped, gain]

-- A lower expert catching up changes the hindsight comparator, and regret can decrease.
example : gain 0 (1 / 4) = 3 / 4 ∧ gain 1 (1 / 4) = -(1 / 4) ∧ down 0 = 1 ∧ down 1 = 0 := by
  norm_num [gain, down]

-- Cap zero gives value zero.
example (fair : Bool) (b : ℝ) (P : List Outcome → ℕ → ℝ) (h : List Outcome) (m : ℕ) :
    capped fair b P 0 h m = 0 := rfl

-- Stopping probability one from a tie: the minimax rule (r = 0) gets exactly 1/2.
example : capped false 0 (fun _ j => (0 : ℝ) ^ j / 2) 1 [] 0 = 1 / 2 := by
  norm_num [capped, gain]

-- Equal losses (both 0 or both 1) are one outcome: at cap one its branch adds nothing.
example (b : ℝ) (P : List Outcome → ℕ → ℝ) (h : List Outcome) (m : ℕ) :
    capped false b P 1 h m = max (P h m) (max (gain m (P h m)) 0) := by
  simp [capped]

-- Both experts charged at gap 1: the gap and the regret are unchanged.
example (p : ℝ) : 3 + 1 - (2 + 1) = 3 - 2 ∧
    (1 : ℝ) - (min (2 + 1) (3 + 1) : ℕ) + (min 2 3 : ℕ) = 0 :=
  (binary_increments 2 3 (by norm_num) p).2.2

-- r = 1/2, b = 4/5, cap three from a tie: fair capped regret 33/50 for every rule, not the
-- limiting 5/6.
example (P : List Outcome → ℕ → ℝ) : capped true (4 / 5) P 3 [] 0 = 33 / 50 := by
  simp only [capped, gain, down, ↓reduceIte]; ring

end MathlibExtTest.StoppedExpertRegret
