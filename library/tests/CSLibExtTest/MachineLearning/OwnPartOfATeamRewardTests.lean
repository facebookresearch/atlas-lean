/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OwnPartOfATeamReward

/-!
# Rewarding an agent for its own part of a team reward: examples

Exact cases of paying an agent for its own part of a team reward:

* a single agent: its own part is the team reward minus the reward of the default action;
* an agent with a single action: its own part is `0`;
* `n` agents with fair coins and the number of heads as team reward: the gradient `1/4` of one
  agent and the total variances `n(n + 1)/16 - 1/16`, `(n - 1)/16` (the least over constant
  baselines), `1/16` and `0` with the team reward, the team reward minus `n/2`, the own part and
  the own part minus `1/2`, and the cases `n = 2` and `n = 5`.
-/

namespace CSLibExtTest.MachineLearning.OwnPartOfATeamReward

open Finset Cslib.MachineLearning.OwnPartOfATeamReward

/-- **With a single agent, its own part is the team reward minus the reward of the default
action.** -/
theorem one_agent {α : Type*} (G : (Fin 1 → α) → ℝ)
    (c : Fin 1 → α) (a : Fin 1 → α) : ownPart G c 0 a = G a - G c := by
  have : Function.update a 0 (c 0) = c := by
    funext j
    rw [Fin.fin_one_eq_zero j, Function.update_self]
  rw [ownPart, this]

/-- **An agent with a single action has the own part $0$.** -/
theorem one_action {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (G : (∀ j, A j) → ℝ) (c : ∀ j, A j) (i : ι) [Subsingleton (A i)]
    (a : ∀ j, A j) : ownPart G c i a = 0 := by
  have : Function.update a i (c i) = a := by
    rw [Subsingleton.elim (c i) (a i), Function.update_eq_self]
  rw [ownPart, this, sub_self]

-- Fair coins: every agent gets heads with probability `1/2`.
@[nolint docBlame]
noncomputable def coinPolicy (n : ℕ) : Fin n → Bool → ℝ := fun _ _ => 1 / 2

-- The part of an agent: `1` for heads and `0` for tails.
@[nolint docBlame]
noncomputable def coinPart (n : ℕ) : Fin n → Bool → ℝ := fun _ x => if x then 1 else 0

-- The score `±1/2` of a fair coin.
@[nolint docBlame]
noncomputable def coinScore : Bool → ℝ := fun x => if x then 1 / 2 else -(1 / 2)

-- The team reward: the number of heads.
@[nolint docBlame]
noncomputable def coinTeam (n : ℕ) (a : Fin n → Bool) : ℝ := ∑ j, coinPart n j (a j)

-- The mean square of the estimate `f • s_i` of agent `i`.
@[nolint docBlame]
noncomputable def coinMeanSq (n : ℕ) (i : Fin n) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ a, (∏ j, coinPolicy n j (a j)) * ‖f a • coinScore (a i)‖ ^ 2

/-- **For $n$ agents with fair coins, a team reward equal to the number of heads and the score
$\pm 1/2$ of agent $i$, the gradient is $1/4$; the total variance of the estimate of agent $i$ is
$n(n + 1)/16 - 1/16$ with the team reward, $(n - 1)/16$ with the team reward minus $n/2$, at least
$(n - 1)/16$ for every constant baseline, $1/16$ with the own part for the default tails, and $0$
with the own part minus $1/2$.** -/
theorem fair_coins (n : ℕ) (i : Fin n) :
    ∑ a, (∏ j, coinPolicy n j (a j)) • (coinTeam n a • coinScore (a i)) = 1 / 4 ∧
    coinMeanSq n i (fun a => coinTeam n a - 0) - (1 / 4) ^ 2 = n * (n + 1) / 16 - 1 / 16 ∧
    coinMeanSq n i (fun a => coinTeam n a - n / 2) - (1 / 4) ^ 2 = (n - 1) / 16 ∧
    (∀ β : ℝ, (n - 1) / 16 ≤ coinMeanSq n i (fun a => coinTeam n a - β) - (1 / 4) ^ 2) ∧
    coinMeanSq n i (fun a => ownPart (coinTeam n) (fun _ => false) i a - 0) - (1 / 4) ^ 2 =
      1 / 16 ∧
    coinMeanSq n i (fun a => ownPart (coinTeam n) (fun _ => false) i a - 1 / 2) -
      (1 / 4) ^ 2 = 0 := by
  have hπ : ∀ j, ∑ x, coinPolicy n j x = 1 := fun j => by
    simp [coinPolicy]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  have hcard : ((univ.erase i).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by exact_mod_cast i.pos : 1 ≤ n), Nat.cast_one]
  have hm : ∑ j ∈ univ.erase i, ∑ x, coinPolicy n j x * coinPart n j x = (n - 1) / 2 := by
    simp only [coinPolicy, coinPart, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hV : ∑ j ∈ univ.erase i, ∑ x, coinPolicy n j x * (coinPart n j x -
      ∑ y, coinPolicy n j y * coinPart n j y) ^ 2 = (n - 1) / 4 := by
    simp only [coinPolicy, coinPart, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have key : ∀ β : ℝ, coinMeanSq n i (fun a => coinTeam n a - β) =
      1 / 2 * ((1 + (n - 1) / 2 - β) * (1 / 2)) ^ 2 +
        1 / 2 * (((n - 1) / 2 - β) * (1 / 2)) ^ 2 + (n - 1) / 16 := by
    intro β
    obtain ⟨-, -, h, -⟩ := own_part_removes_noise (coinPolicy n) hπ (coinPart n)
      (fun _ => false) i coinScore β
    rw [coinMeanSq]
    simp only [coinTeam]
    rw [h, hm, hV]
    simp [coinPolicy, coinPart, coinScore, Real.norm_eq_abs, sq_abs]
    ring
  have kpart : ∀ β : ℝ, coinMeanSq n i (fun a => ownPart (coinTeam n) (fun _ => false) i a - β) =
      1 / 2 * ((1 - β) * (1 / 2)) ^ 2 + 1 / 2 * (β * (1 / 2)) ^ 2 := by
    intro β
    obtain ⟨-, -, -, h, -⟩ := own_part_removes_noise (coinPolicy n) hπ (coinPart n)
      (fun _ => false) i coinScore β
    rw [coinMeanSq]
    rw [show coinTeam n = (fun a => ∑ j, coinPart n j (a j)) from rfl, h]
    simp [coinPolicy, coinPart, coinScore, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_, ?_, fun β => ?_, ?_, ?_⟩
  · obtain ⟨-, h, -⟩ := own_part_removes_noise (coinPolicy n) hπ (coinPart n)
      (fun _ => false) i coinScore 0
    simp only [coinTeam]
    rw [h, hm]
    simp [coinPolicy, coinPart, coinScore]
    ring
  · rw [key]
    ring
  · rw [key]
    ring
  · rw [key]
    nlinarith [sq_nonneg ((n - 1) / 2 - β + 1 / 2)]
  · rw [kpart]
    norm_num
  · rw [kpart]
    norm_num

/-- **For $2$ agents with fair coins the total variances are $5/16$ with the team reward and
$1/16$ with the team reward minus $1$; for $5$ agents they are $29/16$ and $1/4$.** -/
theorem two_and_five_coins :
    coinMeanSq 2 0 (fun a => coinTeam 2 a - 0) - (1 / 4) ^ 2 = 5 / 16 ∧
    coinMeanSq 2 0 (fun a => coinTeam 2 a - 1) - (1 / 4) ^ 2 = 1 / 16 ∧
    coinMeanSq 5 0 (fun a => coinTeam 5 a - 0) - (1 / 4) ^ 2 = 29 / 16 ∧
    coinMeanSq 5 0 (fun a => coinTeam 5 a - 5 / 2) - (1 / 4) ^ 2 = 1 / 4 := by
  obtain ⟨-, h2, h2', -⟩ := fair_coins 2 0
  obtain ⟨-, h5, h5', -⟩ := fair_coins 5 0
  have e2 : (fun a => coinTeam 2 a - 1) = fun a => coinTeam 2 a - ((2 : ℕ) : ℝ) / 2 := by
    funext a
    norm_num
  have e5 : (fun a => coinTeam 5 a - 5 / 2) = fun a => coinTeam 5 a - ((5 : ℕ) : ℝ) / 2 := by
    funext a
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2]
    norm_num
  · rw [e2, h2']
    norm_num
  · rw [h5]
    norm_num
  · rw [e5, h5']
    norm_num

end CSLibExtTest.MachineLearning.OwnPartOfATeamReward
