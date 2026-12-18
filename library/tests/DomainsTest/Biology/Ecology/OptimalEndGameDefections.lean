/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.OptimalEndGameDefections
import Mathlib.Tactic.NormNum

/-!
# Tests for the optimal number of end-game defections

With `a = 1/2`, `b = 1/5`, `c = 3/5` and `d = 2/5`, which satisfy the Prisoner's Dilemma
assumptions:

* the loner cutoff is `9/23`;
* the gain from the last two defections in a game of three steps is `9/8000` at `q = a² = 1/4` and
  `-127/20000` at `q = bc = 3/25`, the values in the page's expansion;
* below the cutoff, at `q = 1/10`, one final defection is the best reply in a game of three steps;
* above the cutoff, at `q = 1/2`, full defection is the best reply in a game of three steps.

With `a = 3/10`, `b = 1/5`, `c = 7/20` and `d = 1/4`, at `q = 1/10`, below the cutoff `3/20`, the
gains from one and from two final defections tie, so both are best replies in a game of three
steps.
-/

namespace DomainsTest.Biology.Ecology.OptimalEndGameDefections

open Domains.Biology.Ecology.IteratedSurvivalGame Domains.Biology.Ecology.OptimalEndGameDefections

private def u (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : unitInterval := ⟨x, h0, h1⟩

private noncomputable def a₁ : unitInterval := u (1 / 2) (by norm_num) (by norm_num)
private noncomputable def b₁ : unitInterval := u (1 / 5) (by norm_num) (by norm_num)
private noncomputable def c₁ : unitInterval := u (3 / 5) (by norm_num) (by norm_num)
private noncomputable def d₁ : unitInterval := u (2 / 5) (by norm_num) (by norm_num)

private theorem coe_a₁ : (a₁ : ℝ) = 1 / 2 := rfl
private theorem coe_b₁ : (b₁ : ℝ) = 1 / 5 := rfl
private theorem coe_c₁ : (c₁ : ℝ) = 3 / 5 := rfl
private theorem coe_d₁ : (d₁ : ℝ) = 2 / 5 := rfl

private theorem hb₁ : 0 < (b₁ : ℝ) := by rw [coe_b₁]; norm_num
private theorem hc₁ : (c₁ : ℝ) < 1 := by rw [coe_c₁]; norm_num
private theorem hbd₁ : (b₁ : ℝ) < d₁ := by rw [coe_b₁, coe_d₁]; norm_num
private theorem hda₁ : (d₁ : ℝ) < a₁ := by rw [coe_d₁, coe_a₁]; norm_num
private theorem hac₁ : (a₁ : ℝ) < c₁ := by rw [coe_a₁, coe_c₁]; norm_num
private theorem hco₁ : ((b₁ : ℝ) + c₁) / 2 < a₁ := by rw [coe_a₁, coe_b₁, coe_c₁]; norm_num

-- The loner cutoff.
example : lonerCutoff a₁ b₁ c₁ = 9 / 23 := by
  rw [coe_a₁, coe_b₁, coe_c₁, lonerCutoff]
  norm_num

-- The gain `A(S₂; S₀) - A(S₀; S₀)` in a game of three steps, at `q = a²` and at `q = bc`.
example : survivalProb a₁ b₁ c₁ d₁ (u (1 / 4) (by norm_num) (by norm_num)) 3 2 0 -
    survivalProb a₁ b₁ c₁ d₁ (u (1 / 4) (by norm_num) (by norm_num)) 3 0 0 = 9 / 8000 := by
  rw [((optimal_defections_and_loner_cutoff a₁ b₁ c₁ d₁ hb₁ hc₁ hbd₁ hda₁ hac₁ hco₁).2.2.1 _
    (by norm_num [u]) (by norm_num [u])).1 3 2 (by norm_num)]
  simp only [u, coe_a₁, coe_b₁, coe_c₁, defectionGain, powerDifference, Nat.cast_ofNat]
  norm_num [Real.rpow_two]

example : survivalProb a₁ b₁ c₁ d₁ (u (3 / 25) (by norm_num) (by norm_num)) 3 2 0 -
    survivalProb a₁ b₁ c₁ d₁ (u (3 / 25) (by norm_num) (by norm_num)) 3 0 0 = -127 / 20000 := by
  rw [((optimal_defections_and_loner_cutoff a₁ b₁ c₁ d₁ hb₁ hc₁ hbd₁ hda₁ hac₁ hco₁).2.2.1 _
    (by norm_num [u]) (by norm_num [u])).1 3 2 (by norm_num)]
  simp only [u, coe_a₁, coe_b₁, coe_c₁, defectionGain, powerDifference, Nat.cast_ofNat]
  norm_num [Real.rpow_two]

-- The gain at integer indices, as the closed form computes it.
private theorem gain_nat (a b c q : ℝ) (j : ℕ) (hab : q / a ^ 2 ≠ b * c / a ^ 2)
    (h1 : q / a ^ 2 ≠ 1) :
    defectionGain a b c q j = (b * c / a ^ 2) ^ j - 1 +
      c * (1 - b) / a ^ 2 *
        (((q / a ^ 2) ^ j - (b * c / a ^ 2) ^ j) / (q / a ^ 2 - b * c / a ^ 2)) -
      a * (1 - a) / a ^ 2 * (((q / a ^ 2) ^ j - 1) / (q / a ^ 2 - 1)) := by
  simp only [defectionGain, powerDifference, hab, h1, ↓reduceIte, Real.rpow_natCast, one_pow]

-- Below the cutoff, at `q = 1/10`, one final defection is the best reply in a game of three
-- steps.
example : BestReply a₁ b₁ c₁ d₁ (u (1 / 10) (by norm_num) (by norm_num)) 3 1 := by
  have hid := ((optimal_defections_and_loner_cutoff a₁ b₁ c₁ d₁ hb₁ hc₁ hbd₁ hda₁ hac₁ hco₁).2.2.1
    (u (1 / 10) (by norm_num) (by norm_num)) (by norm_num [u])
    (by norm_num [u])).1
  refine ⟨by norm_num, isMaxOn_iff.2 fun k hk => ?_⟩
  obtain ⟨-, hk⟩ := hk
  have e1 := hid 3 1 (by norm_num)
  have ek := hid 3 k hk
  have hg : ∀ j : ℕ, j ≤ 3 → defectionGain a₁ b₁ c₁ (u (1 / 10) (by norm_num) (by norm_num)) j ≤
      defectionGain a₁ b₁ c₁ (u (1 / 10) (by norm_num) (by norm_num)) ((1 : ℕ) : ℝ) := by
    intro j hj
    simp only [u, coe_a₁, coe_b₁, coe_c₁]
    rw [gain_nat (1 / 2) (1 / 5) (3 / 5) (1 / 10) j (by norm_num) (by norm_num),
      gain_nat (1 / 2) (1 / 5) (3 / 5) (1 / 10) 1 (by norm_num) (by norm_num)]
    interval_cases j <;> norm_num
  have := mul_le_mul_of_nonneg_left (hg k hk)
    (by rw [coe_a₁]; norm_num : (0 : ℝ) ≤ (a₁ : ℝ) ^ (2 * 3))
  linarith

-- Above the cutoff, at `q = 1/2`, full defection is the best reply in a game of three steps.
example : BestReply a₁ b₁ c₁ d₁ (u (1 / 2) (by norm_num) (by norm_num)) 3 3 :=
  ((optimal_defections_and_loner_cutoff a₁ b₁ c₁ d₁ hb₁ hc₁ hbd₁ hda₁ hac₁ hco₁).2.2.2.2 _
    (by rw [coe_a₁, coe_b₁, coe_c₁, lonerCutoff]; norm_num [u])
    (by norm_num [u]) 3).2

private noncomputable def a₂ : unitInterval := u (3 / 10) (by norm_num) (by norm_num)
private noncomputable def b₂ : unitInterval := u (1 / 5) (by norm_num) (by norm_num)
private noncomputable def c₂ : unitInterval := u (7 / 20) (by norm_num) (by norm_num)
private noncomputable def d₂ : unitInterval := u (1 / 4) (by norm_num) (by norm_num)

private theorem hb₂ : 0 < (b₂ : ℝ) := by norm_num [b₂, u]
private theorem hc₂ : (c₂ : ℝ) < 1 := by norm_num [c₂, u]
private theorem hbd₂ : (b₂ : ℝ) < d₂ := by norm_num [b₂, d₂, u]
private theorem hda₂ : (d₂ : ℝ) < a₂ := by norm_num [d₂, a₂, u]
private theorem hac₂ : (a₂ : ℝ) < c₂ := by norm_num [a₂, c₂, u]
private theorem hco₂ : ((b₂ : ℝ) + c₂) / 2 < a₂ := by norm_num [a₂, b₂, c₂, u]

-- The cutoff is `3/20`.
example : lonerCutoff a₂ b₂ c₂ = 3 / 20 := by
  simp only [a₂, b₂, c₂, u, lonerCutoff]
  norm_num

-- At `q = 1/10`, one and two final defections tie, and both are best replies in a game of three
-- steps.
example : defectionGain a₂ b₂ c₂ (u (1 / 10) (by norm_num) (by norm_num)) ((1 : ℕ) : ℝ) =
    defectionGain a₂ b₂ c₂ (u (1 / 10) (by norm_num) (by norm_num)) ((2 : ℕ) : ℝ) := by
  simp only [a₂, b₂, c₂, u]
  rw [gain_nat (3 / 10) (1 / 5) (7 / 20) (1 / 10) 1 (by norm_num) (by norm_num),
    gain_nat (3 / 10) (1 / 5) (7 / 20) (1 / 10) 2 (by norm_num) (by norm_num)]
  norm_num

example (k : ℕ) (hk : k = 1 ∨ k = 2) :
    BestReply a₂ b₂ c₂ d₂ (u (1 / 10) (by norm_num) (by norm_num)) 3 k := by
  have hid := ((optimal_defections_and_loner_cutoff a₂ b₂ c₂ d₂ hb₂ hc₂ hbd₂ hda₂ hac₂ hco₂).2.2.1
    (u (1 / 10) (by norm_num) (by norm_num)) (by norm_num [u])
    (by norm_num [u])).1
  have hk3 : k ≤ 3 := by omega
  refine ⟨hk3, isMaxOn_iff.2 fun i hi => ?_⟩
  obtain ⟨-, hi⟩ := hi
  have ek := hid 3 k hk3
  have ei := hid 3 i hi
  have hg : defectionGain a₂ b₂ c₂ (u (1 / 10) (by norm_num) (by norm_num)) i ≤
      defectionGain a₂ b₂ c₂ (u (1 / 10) (by norm_num) (by norm_num)) k := by
    simp only [a₂, b₂, c₂, u]
    rw [gain_nat (3 / 10) (1 / 5) (7 / 20) (1 / 10) i (by norm_num) (by norm_num),
      gain_nat (3 / 10) (1 / 5) (7 / 20) (1 / 10) k (by norm_num) (by norm_num)]
    rcases hk with rfl | rfl <;> interval_cases i <;> norm_num
  have := mul_le_mul_of_nonneg_left hg
    (by norm_num [a₂, u] : (0 : ℝ) ≤ (a₂ : ℝ) ^ (2 * 3))
  linarith

end DomainsTest.Biology.Ecology.OptimalEndGameDefections
