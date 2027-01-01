/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.ArmsThatNeedRest
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for arms that need rest

* One arm: every gap is `1`, and every schedule earns `n f(1)`.
* Fewer rounds than arms: taking turns gives the gap `t` at the round `t`.
* Two arms, five rounds and `f(g) = min(g, 2)`: every schedule earns at most `9`, and taking turns
  earns `9`.
* The example of the largest current reward: over `6` rounds it earns `7`, while pulling the
  second arm every fourth round earns `10` over `8` rounds.
* A reward without nonincreasing increments, `f(g) = 1` for `g ≥ 3` and `0` otherwise, with two
  arms and four rounds: taking turns earns `0`, while the schedule `0, 1, 1, 0` earns `1`.

The concrete examples discharge the reward assumptions.
-/

open Finset Cslib.MachineLearning.Bandit.ArmsThatNeedRest

namespace CSLibExtTest.MachineLearning.Bandit.ArmsThatNeedRest

/-! ### One arm and few rounds -/

/-- **One arm.** With a single arm, every gap is `1` and every schedule earns `n f(1)` for every
nondecreasing `f` with nonincreasing increments. -/
theorem one_arm (a : ℕ → Fin 1) (f : ℕ → ℝ) (hmono : Monotone f)
    (hconc : ∀ g, f (g + 2) - f (g + 1) ≤ f (g + 1) - f g) (n : ℕ) :
    (∀ t, 1 ≤ t → gap a t = 1) ∧ ∑ t ∈ Icc 1 n, f (gap a t) = n * f 1 := by
  have e : Fin (Fintype.card (Fin 1)) ≃ Fin 1 := finCongr (Fintype.card_fin 1)
  have ha : a = roundRobin e := funext fun _ => Subsingleton.elim _ _
  obtain ⟨-, hgap, hsum⟩ := take_turns f hmono hconc e n
  have hg : ∀ t, 1 ≤ t → gap a t = 1 := fun t ht => by
    rw [ha, hgap t ht, Fintype.card_fin]
    omega
  refine ⟨hg, ?_⟩
  rw [sum_congr rfl fun t ht => by rw [hg t (mem_Icc.1 ht).1], sum_const, Nat.card_Icc,
    nsmul_eq_mul]
  simp

/-- **Fewer rounds than arms.** When taking turns, the gap at a round `t` with `1 ≤ t ≤ K` is `t`.
-/
theorem few_rounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (e : Fin (Fintype.card ι) ≃ ι) (t : ℕ) (ht : 1 ≤ t) (htK : t ≤ Fintype.card ι) :
    gap (roundRobin e) t = t := by
  rw [(take_turns (fun _ => 0) monotone_const (by simp) e t).2.1 t ht, min_eq_left htK]

/-! ### Two arms and five rounds -/

/-- **Two arms and five rounds.** With `f(g) = min(g, 2)`, every schedule of two arms earns at most
`9` in five rounds, and taking turns earns `9`. -/
theorem two_arms_five_rounds (e : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    (∀ a : ℕ → Fin 2, ∑ t ∈ Icc 1 5, min ((gap a t : ℕ) : ℝ) 2 ≤ 9) ∧
      ∑ t ∈ Icc 1 5, min ((gap (roundRobin e) t : ℕ) : ℝ) 2 = 9 := by
  have hmono : Monotone fun g : ℕ => min (g : ℝ) 2 := fun x y hxy =>
    min_le_min_right 2 (by exact_mod_cast hxy)
  have hconc : ∀ g : ℕ, min ((g + 2 : ℕ) : ℝ) 2 - min ((g + 1 : ℕ) : ℝ) 2 ≤
      min ((g + 1 : ℕ) : ℝ) 2 - min (g : ℝ) 2 := by
    intro g
    rcases g with _ | _ | g
    · norm_num
    · norm_num
    · have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      push_cast
      rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
  obtain ⟨hall, -, hrr⟩ := take_turns (fun g : ℕ => min (g : ℝ) 2) hmono hconc e 5
  have hval : ∑ t ∈ Icc 1 5, min ((min t (Fintype.card (Fin 2)) : ℕ) : ℝ) 2 = 9 := by
    rw [Fintype.card_fin, show Icc 1 5 = {1, 2, 3, 4, 5} by decide, sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  exact ⟨fun a => (hall a).trans hval.le, hrr.trans hval⟩

/-! ### The example of the largest current reward -/

/-- **The example over a few rounds.** The schedule of the largest current reward earns `7` in six
rounds, and the schedule that pulls the second arm every fourth round earns `10` in eight rounds. -/
theorem example_few_rounds :
    ∑ t ∈ Icc 1 6, exampleReward (everyRound 3 t) (gap (everyRound 3) t) = 7 ∧
      ∑ t ∈ Icc 1 8, exampleReward (everyRound 4 t) (gap (everyRound 4) t) = 10 := by
  obtain ⟨-, -, h3, h4, -⟩ := largest_reward_now_can_be_wrong
  refine ⟨?_, ?_⟩
  · rw [h3]
    norm_num
  · rw [h4]
    norm_num

/-! ### Without nonincreasing increments -/

/-- A schedule of two arms: the arm `1` at the rounds `2` and `3`, the arm `0` otherwise. -/
def twoThenOne (t : ℕ) : Fin 2 := if t = 2 ∨ t = 3 then 1 else 0

/-- **Without nonincreasing increments.** For the nondecreasing reward `f(g) = 1` if `g ≥ 3` and
`0` otherwise, whose increments are `0, 0, 1, 0, …`, taking turns between two arms earns `0` in four
rounds, while the schedule `0, 1, 1, 0` earns `1`. -/
theorem without_concavity (e : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    Monotone (fun g : ℕ => if 3 ≤ g then (1 : ℝ) else 0) ∧
      ¬ ((if 3 ≤ 1 + 2 then (1 : ℝ) else 0) - (if 3 ≤ 1 + 1 then 1 else 0) ≤
        (if 3 ≤ 1 + 1 then 1 else 0) - (if 3 ≤ 1 then 1 else 0)) ∧
      ∑ t ∈ Icc 1 4, (if 3 ≤ gap (roundRobin e) t then (1 : ℝ) else 0) = 0 ∧
      ∑ t ∈ Icc 1 4, (if 3 ≤ gap twoThenOne t then (1 : ℝ) else 0) = 1 := by
  refine ⟨fun x y hxy => ?_, by norm_num, ?_, ?_⟩
  · simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  · have hg : ∀ t ∈ Icc 1 4, gap (roundRobin e) t ≤ 2 := fun t ht => by
      rw [(take_turns (fun _ => 0) monotone_const (by simp) e 4).2.1 t (mem_Icc.1 ht).1,
        Fintype.card_fin]
      omega
    exact sum_eq_zero fun t ht => by
      have := hg t ht
      simp only [show ¬ 3 ≤ gap (roundRobin e) t by omega, ↓reduceIte]
  · have h1 : gap twoThenOne 1 = 1 := by decide
    have h2 : gap twoThenOne 2 = 2 := by decide
    have h3 : gap twoThenOne 3 = 1 := by decide
    have h4 : gap twoThenOne 4 = 3 := by decide
    rw [show Icc 1 4 = {1, 2, 3, 4} by decide, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, h1, h2, h3, h4]
    norm_num

end CSLibExtTest.MachineLearning.Bandit.ArmsThatNeedRest
