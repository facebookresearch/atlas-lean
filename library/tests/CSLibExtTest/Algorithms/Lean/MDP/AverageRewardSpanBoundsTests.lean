/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.AverageRewardSpanBounds
import MathlibExt.Probability.FiniteProbability

/-!
# Tests for the bounds of average reward from one Bellman step

* The main clauses of `average_reward_verification` (a solution `ρ + v = T v` gives the optimal
  gain `ρ`, a bound `ρ` on the upper gain of every policy, and the convergence of the mean reward
  of the greedy policy to `ρ`) follow from the two theorems with `lo = hi = ρ`.
* Two states that alternate, with rewards `1` and `0`: for `h = (1/2, 0)`, `T h - h = 1/2`, so the
  optimal gain is `1/2` and every mean reward over `N ≥ 1` steps lies in
  `[1/2 - 1/(2N), 1/2 + 1/(2N)]`. Value iteration from `0` gives the differences `(1, 0)` and then
  `(0, 1)`: their span stays `1`, and the test still brackets the optimal gain in `[0, 1]`.
-/

open Filter Topology Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.AverageRewardSpanBounds

/-! ### The verification theorem as the case `lo = hi` -/

/-- The main clauses of `average_reward_verification`, from the two theorems. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] [Nonempty S]
    [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic) {ρ : ℝ} {v : S → ℝ}
    (hsol : IsACOE M ρ v) :
    (∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S),
      upperGain M hM π s₀ ≤ ρ) ∧
    (∀ s₀ : S, Tendsto (fun N : ℕ ↦
      meanReward M hM (HistoryPolicy.ofStationary (greedy M 1 v)) s₀ N) atTop (𝓝 ρ)) ∧
    ρ = optimalGain M hM := by
  have hstep : ∀ s, bellman M 1 v s - v s = ρ := fun s ↦ by
    rw [← hsol s]
    ring
  obtain ⟨-, hA2, hA3⟩ := meanReward_bounds_of_bellman_step hM v
  obtain ⟨hB1, -⟩ := optimalGain_bounds_of_bellman_step hM
  obtain ⟨hlo, hhi, -⟩ := hB1 v ρ ρ (fun s ↦ (hstep s).ge) (fun s ↦ (hstep s).le)
  refine ⟨fun π s₀ ↦ (hA3 ρ (fun s ↦ (hstep s).le) π s₀).2, fun s₀ ↦ ?_, le_antisymm hlo hhi⟩
  have hlow := (hA2 (greedy M 1 v) ρ (fun s ↦ by rw [policyBellman_greedy, hstep s]) s₀).2
  have hup := (hA3 ρ (fun s ↦ (hstep s).le) (HistoryPolicy.ofStationary (greedy M 1 v)) s₀).2
  have hb := meanReward_bounded hM (HistoryPolicy.ofStationary (greedy M 1 v)) s₀
  exact tendsto_of_le_liminf_of_limsup_le hlow hup hb.bddAbove.isBoundedUnder_of_range
    hb.bddBelow.isBoundedUnder_of_range

/-! ### Two alternating states -/

/-- Two states that alternate, with reward `1` in state `0` and `0` in state `1`. -/
def swap : MDP (Fin 2) Unit ℝ :=
  ⟨fun s _ ↦ if s = 0 then 1 else 0, fun s _ y ↦ if y = s then 0 else 1⟩

theorem swap_stochastic : swap.Stochastic :=
  ⟨fun s _ y ↦ by simp only [swap]; split_ifs <;> norm_num,
    fun s _ ↦ by fin_cases s <;> simp [swap, Fin.sum_univ_two]⟩

theorem bellman_swap (h : Fin 2 → ℝ) (s : Fin 2) :
    bellman swap 1 h s = (if s = 0 then 1 else 0) + h (if s = 0 then 1 else 0) := by
  fin_cases s <;> simp [bellman, qValue, swap, Fin.sum_univ_two]

/-- With `h = (1/2, 0)`, `T h - h = 1/2`: the optimal gain is `1/2`, and every mean reward over
`N ≥ 1` steps lies in `[1/2 - 1/(2N), 1/2 + 1/(2N)]`. -/
example : optimalGain swap swap_stochastic = 1 / 2 ∧
    ∀ (π : HistoryPolicy (fun _ : Fin 2 => (Set.univ : Set Unit))) (s₀ : Fin 2) (N : ℕ),
      1 ≤ N → 1 / 2 - (1 / 2) / N ≤ meanReward swap swap_stochastic π s₀ N ∧
        meanReward swap swap_stochastic π s₀ N ≤ 1 / 2 + (1 / 2) / N := by
  set h : Fin 2 → ℝ := ![1 / 2, 0] with hh
  have hstep : ∀ s, bellman swap 1 h s - h s = 1 / 2 := fun s ↦ by
    fin_cases s <;> norm_num [bellman_swap, hh]
  have hspan : univ.sup' univ_nonempty h - univ.inf' univ_nonempty h = 1 / 2 := by
    have e1 : univ.sup' univ_nonempty h = 1 / 2 :=
      le_antisymm (sup'_le _ _ fun s _ ↦ by fin_cases s <;> simp [hh])
        (le_sup' h (mem_univ (0 : Fin 2)))
    have e2 : univ.inf' univ_nonempty h = 0 :=
      le_antisymm (inf'_le h (mem_univ (1 : Fin 2)))
        (le_inf' _ _ fun s _ ↦ by fin_cases s <;> simp [hh])
    rw [e1, e2, sub_zero]
  obtain ⟨hA1, -, hA3⟩ := meanReward_bounds_of_bellman_step swap_stochastic h
  obtain ⟨hB1, -⟩ := optimalGain_bounds_of_bellman_step swap_stochastic
  obtain ⟨hlo, hhi, -⟩ := hB1 h (1 / 2) (1 / 2) (fun s ↦ (hstep s).ge) (fun s ↦ (hstep s).le)
  refine ⟨le_antisymm hhi hlo, fun π s₀ N hN ↦ ⟨?_, ?_⟩⟩
  · have h1 := (hA1 π (1 / 2) (fun t x ↦ ?_) s₀).1 N hN
    · rwa [hspan] at h1
    · have hq : ∀ a, qValue swap 1 h (History.last t x) a = bellman swap 1 h (History.last t x) :=
        fun a ↦ by simp [bellman]
      simp only [hq, ← sum_mul, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one,
        one_mul]
      linarith [hstep (History.last t x)]
  · have h1 := (hA3 (1 / 2) (fun s ↦ (hstep s).le) π s₀).1 N hN
    rwa [hspan] at h1

/-- Value iteration from `0`: the differences are `(1, 0)` and then `(0, 1)`, so their span stays
`1`, and the optimal gain lies between their minimum `0` and maximum `1`. -/
example : (bellman swap 1)^[1] 0 - (bellman swap 1)^[0] 0 = ![1, 0] ∧
    (bellman swap 1)^[2] 0 - (bellman swap 1)^[1] 0 = ![0, 1] ∧
    0 ≤ optimalGain swap swap_stochastic ∧ optimalGain swap swap_stochastic ≤ 1 := by
  have h1 : (bellman swap 1)^[1] 0 = ![1, 0] := by
    funext s
    fin_cases s <;> simp [bellman_swap]
  have h2 : (bellman swap 1)^[2] 0 = ![1, 1] := by
    rw [Function.iterate_succ_apply', h1]
    funext s
    fin_cases s <;> simp [bellman_swap]
  obtain ⟨-, hB2⟩ := optimalGain_bounds_of_bellman_step swap_stochastic
  obtain ⟨-, -, hn⟩ := hB2 0
  obtain ⟨hlo, hhi, -⟩ := hn 0
  have hd : (fun s ↦ (bellman swap 1)^[0 + 1] 0 s - (bellman swap 1)^[0] 0 s) = ![1, 0] := by
    funext s
    rw [h1]
    fin_cases s <;> simp
  have e1 : univ.sup' univ_nonempty (![1, 0] : Fin 2 → ℝ) = 1 :=
    le_antisymm (sup'_le _ _ fun s _ ↦ by fin_cases s <;> simp)
      (le_sup' (![1, 0] : Fin 2 → ℝ) (mem_univ 0))
  have e2 : univ.inf' univ_nonempty (![1, 0] : Fin 2 → ℝ) = 0 :=
    le_antisymm (inf'_le (![1, 0] : Fin 2 → ℝ) (mem_univ 1))
      (le_inf' _ _ fun s _ ↦ by fin_cases s <;> simp)
  simp only [hd, e1, e2] at hlo hhi
  refine ⟨?_, ?_, hlo, hhi⟩
  · rw [h1]
    funext s
    fin_cases s <;> simp
  · rw [h2, h1]
    funext s
    fin_cases s <;> simp

end CSLibExtTest.Algorithms.Lean.MDP.AverageRewardSpanBounds
