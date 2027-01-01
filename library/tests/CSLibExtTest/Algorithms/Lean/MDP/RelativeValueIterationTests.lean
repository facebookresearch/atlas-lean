/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RelativeValueIteration

/-!
# Tests for relative value iteration

* Under the overlap condition with `α < 1`, a policy greedy for the solution `h` reaches the
  optimal gain from every state (`average_reward_verification`).
* Two states with transition rows `(3/4, 1/4)` and `(1/4, 3/4)`, so `α = 1/2`, and rewards `1`
  and `0`: `ρ = 1/2` and `h = (2, 0)`, so the optimal gain is `1/2`. Relative value iteration from
  `0` with `s₀ = 1` gives `(1, 0)` and then `(3/2, 0)`, at distances `1` and `1/2` from
  `h - h(1) = (2, 0)`: the bound `αⁿ⁺¹ sp (w₀ - h)` holds with equality.
* Two states that alternate, with reward `0`: the rows are at total variation distance `1`, so
  the condition holds for no `α < 1`, and the differences of value iteration from `(1, 0)` are
  `-1, 1, -1, …` in state `0`: they do not converge.
-/

open Finset Filter Topology Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.RelativeValueIteration

/-! ### Greedy policies are optimal -/

/-- Under the overlap condition with `α < 1`, there is a solution `(ρ, h)` and the policy greedy
for `h` has upper gain equal to the optimal gain from every state. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {α : ℝ} (hα : α < 1)
    (hP : ∀ s a s' a', s ≠ s' →
      MathlibExt.Probability.MarkovMixing.tvDist (M.prob s a) (M.prob s' a') ≤ α) :
    ∃ h : S → ℝ, ∀ s₀, upperGain M hM (HistoryPolicy.ofStationary (greedy M 1 h)) s₀ =
      optimalGain M hM := by
  obtain ⟨ρ, h, hsol, -⟩ := ((span_contraction_of_overlap hM hP).2 hα).1
  exact ⟨h, (average_reward_verification hM hsol).2.2.2⟩

/-! ### Two states with overlapping rows -/

/-- Two states, one action, reward `1` in state `0`, and rows `(3/4, 1/4)` and `(1/4, 3/4)`. -/
noncomputable def M₂ : MDP (Fin 2) Unit ℝ :=
  ⟨fun s _ ↦ if s = 0 then 1 else 0, fun s _ y ↦ if y = s then 3 / 4 else 1 / 4⟩

theorem M₂_stochastic : M₂.Stochastic :=
  ⟨fun s _ y ↦ by simp only [M₂]; split_ifs <;> norm_num,
    fun s _ ↦ by fin_cases s <;> norm_num [M₂, Fin.sum_univ_two]⟩

theorem bellman_M₂ (V : Fin 2 → ℝ) (s : Fin 2) :
    bellman M₂ 1 V s = qValue M₂ 1 V s () :=
  le_antisymm (sup'_le _ _ fun _ _ ↦ le_of_eq rfl) (le_sup' (qValue M₂ 1 V s) (mem_univ ()))

theorem overlap_M₂ : ∀ s a s' a', s ≠ s' →
    MathlibExt.Probability.MarkovMixing.tvDist (M₂.prob s a) (M₂.prob s' a') ≤ 1 / 2 := by
  intro s a s' a' hss
  fin_cases s <;> fin_cases s' <;>
    simp_all [MathlibExt.Probability.MarkovMixing.tvDist, M₂, Fin.sum_univ_two] <;> norm_num

theorem solution_M₂ : ∀ s, 1 / 2 + (![2, 0] : Fin 2 → ℝ) s = bellman M₂ 1 ![2, 0] s := by
  intro s
  rw [bellman_M₂]
  fin_cases s <;> norm_num [qValue, M₂, Fin.sum_univ_two]

/-- The optimal gain is `1/2`. -/
example : optimalGain M₂ M₂_stochastic = 1 / 2 := by
  obtain ⟨hex, huniq⟩ := (span_contraction_of_overlap M₂_stochastic overlap_M₂).2 (by norm_num)
  obtain ⟨ρ, h, hsol, hρ⟩ := hex
  rw [← hρ]
  exact (huniq _ _ ρ h solution_M₂ hsol).1

/-- Relative value iteration from `0` with `s₀ = 1`. -/
noncomputable def rvi : ℕ → Fin 2 → ℝ
  | 0 => 0
  | n + 1 => fun s ↦ bellman M₂ 1 (rvi n) s - bellman M₂ 1 (rvi n) 1

theorem sup'_inf'_fin_two (f : Fin 2 → ℝ) :
    univ.sup' univ_nonempty f = max (f 0) (f 1) ∧ univ.inf' univ_nonempty f = min (f 0) (f 1) :=
  ⟨le_antisymm (sup'_le _ _ fun s _ ↦ by fin_cases s <;> simp)
      (max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1))),
    le_antisymm (le_min (inf'_le f (mem_univ 0)) (inf'_le f (mem_univ 1)))
      (le_inf' _ _ fun s _ ↦ by fin_cases s <;> simp)⟩

/-- The iterates `(1, 0)` and `(3/2, 0)` are at distances `1 = (1/2) · 2` and
`1/2 = (1/2)² · 2` from `h - h(1) = (2, 0)`, where `2 = sp (w₀ - h)`: the bound is attained. -/
example : rvi 1 = ![1, 0] ∧ rvi 2 = ![3 / 2, 0] ∧
    univ.sup' univ_nonempty (fun s ↦ rvi 0 s - (![2, 0] : Fin 2 → ℝ) s) -
      univ.inf' univ_nonempty (fun s ↦ rvi 0 s - (![2, 0] : Fin 2 → ℝ) s) = 2 ∧
    dist (rvi 1) (fun s ↦ (![2, 0] : Fin 2 → ℝ) s - (![2, 0] : Fin 2 → ℝ) 1) = (1 / 2) ^ 1 * 2 ∧
    dist (rvi 2) (fun s ↦ (![2, 0] : Fin 2 → ℝ) s - (![2, 0] : Fin 2 → ℝ) 1) =
      (1 / 2) ^ 2 * 2 := by
  have h1 : rvi 1 = ![1, 0] := by
    funext s
    change bellman M₂ 1 0 s - bellman M₂ 1 0 1 = _
    rw [bellman_M₂, bellman_M₂]
    fin_cases s <;> norm_num [qValue, M₂, Fin.sum_univ_two]
  have h2 : rvi 2 = ![3 / 2, 0] := by
    funext s
    change bellman M₂ 1 (rvi 1) s - bellman M₂ 1 (rvi 1) 1 = _
    rw [h1, bellman_M₂, bellman_M₂]
    fin_cases s <;> norm_num [qValue, M₂, Fin.sum_univ_two]
  have hsp : univ.sup' univ_nonempty (fun s ↦ rvi 0 s - (![2, 0] : Fin 2 → ℝ) s) -
      univ.inf' univ_nonempty (fun s ↦ rvi 0 s - (![2, 0] : Fin 2 → ℝ) s) = 2 := by
    rw [(sup'_inf'_fin_two _).1, (sup'_inf'_fin_two _).2]
    norm_num [rvi]
  refine ⟨h1, h2, hsp, ?_, ?_⟩
  · rw [h1]
    apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun s ↦ ?_
      fin_cases s <;> norm_num [Real.dist_eq]
    · calc (1 / 2 : ℝ) ^ 1 * 2 = dist ((![1, 0] : Fin 2 → ℝ) 0)
            ((fun s ↦ (![2, 0] : Fin 2 → ℝ) s - (![2, 0] : Fin 2 → ℝ) 1) 0) := by
            norm_num [Real.dist_eq]
        _ ≤ _ := dist_le_pi_dist (![1, 0] : Fin 2 → ℝ)
          (fun s ↦ (![2, 0] : Fin 2 → ℝ) s - (![2, 0] : Fin 2 → ℝ) 1) 0
  · rw [h2]
    apply le_antisymm
    · refine (dist_pi_le_iff (by norm_num)).2 fun s ↦ ?_
      fin_cases s <;> norm_num [Real.dist_eq]
    · calc (1 / 2 : ℝ) ^ 2 * 2 = dist ((![3 / 2, 0] : Fin 2 → ℝ) 0)
            ((fun s ↦ (![2, 0] : Fin 2 → ℝ) s - (![2, 0] : Fin 2 → ℝ) 1) 0) := by
            norm_num [Real.dist_eq]
        _ ≤ _ := dist_le_pi_dist (![3 / 2, 0] : Fin 2 → ℝ)
          (fun s ↦ (![2, 0] : Fin 2 → ℝ) s - (![2, 0] : Fin 2 → ℝ) 1) 0

/-- The bounds of the theorem for this example. -/
example (n : ℕ) :
    dist (rvi (n + 1)) (fun s ↦ (![2, 0] : Fin 2 → ℝ) s - (![2, 0] : Fin 2 → ℝ) 1) ≤
      (1 / 2) ^ (n + 1) * 2 := by
  have h := ((relativeValueIteration_converges M₂_stochastic overlap_M₂ solution_M₂).2 1 rvi
    (fun n s ↦ rfl) n).1
  have hsp : univ.sup' univ_nonempty (fun s ↦ rvi 0 s - (![2, 0] : Fin 2 → ℝ) s) -
      univ.inf' univ_nonempty (fun s ↦ rvi 0 s - (![2, 0] : Fin 2 → ℝ) s) = 2 := by
    rw [(sup'_inf'_fin_two _).1, (sup'_inf'_fin_two _).2]
    norm_num [rvi]
  rwa [hsp] at h

/-! ### Two alternating states: the condition is needed -/

/-- Two states that alternate, with reward `0`. -/
def swap : MDP (Fin 2) Unit ℝ := ⟨fun _ _ ↦ 0, fun s _ y ↦ if y = s then 0 else 1⟩

theorem bellman_swap (V : Fin 2 → ℝ) : bellman swap 1 V = ![V 1, V 0] := by
  funext s
  have : bellman swap 1 V s = qValue swap 1 V s () :=
    le_antisymm (sup'_le _ _ fun _ _ ↦ le_of_eq rfl) (le_sup' (qValue swap 1 V s) (mem_univ ()))
  rw [this]
  fin_cases s <;> simp [qValue, swap, Fin.sum_univ_two]

/-- The two rows are at total variation distance `1`, so the condition fails for every `α < 1`;
and the differences of value iteration from `(1, 0)` in state `0` alternate between `-1` and `1`,
so they do not converge. -/
example :
    (∀ α : ℝ, α < 1 → ¬ ∀ s a s' a', s ≠ s' →
      MathlibExt.Probability.MarkovMixing.tvDist (swap.prob s a) (swap.prob s' a') ≤ α) ∧
    ¬ ∃ L : ℝ, Tendsto (fun n ↦ valueIteration swap 1 (n + 1) ![1, 0] 0 -
      valueIteration swap 1 n ![1, 0] 0) atTop (𝓝 L) := by
  refine ⟨fun α hα h ↦ ?_, ?_⟩
  · have := h 0 () 1 () (by decide)
    norm_num [MathlibExt.Probability.MarkovMixing.tvDist, swap, Fin.sum_univ_two] at this
    linarith
  · have hiter : ∀ k, valueIteration swap 1 (2 * k) ![1, 0] = ![1, 0] ∧
        valueIteration swap 1 (2 * k + 1) ![1, 0] = ![0, 1] := by
      intro k
      induction k with
      | zero =>
        refine ⟨rfl, ?_⟩
        change bellman swap 1 ![1, 0] = ![0, 1]
        rw [bellman_swap]
        simp
      | succ k ih =>
        have e1 : valueIteration swap 1 (2 * (k + 1)) ![1, 0] =
            bellman swap 1 (valueIteration swap 1 (2 * k + 1) ![1, 0]) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
          exact Function.iterate_succ_apply' _ _ _
        have e2 : valueIteration swap 1 (2 * (k + 1) + 1) ![1, 0] =
            bellman swap 1 (valueIteration swap 1 (2 * (k + 1)) ![1, 0]) :=
          Function.iterate_succ_apply' _ _ _
        have h1 : valueIteration swap 1 (2 * (k + 1)) ![1, 0] = ![1, 0] := by
          rw [e1, ih.2, bellman_swap]
          simp
        refine ⟨h1, ?_⟩
        rw [e2, h1, bellman_swap]
        simp
    rintro ⟨L, hL⟩
    have hev : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (by omega : k ≤ 2 * k)) tendsto_id
    have hodd : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (by omega : k ≤ 2 * k + 1)) tendsto_id
    have h1 := hL.comp hev
    have h2 := hL.comp hodd
    have e1 : (fun k : ℕ ↦ valueIteration swap 1 (2 * k + 1) ![1, 0] 0 -
        valueIteration swap 1 (2 * k) ![1, 0] 0) = fun _ ↦ -1 := by
      funext k
      rw [(hiter k).1, (hiter k).2]
      simp
    have e2 : (fun k : ℕ ↦ valueIteration swap 1 (2 * k + 1 + 1) ![1, 0] 0 -
        valueIteration swap 1 (2 * k + 1) ![1, 0] 0) = fun _ ↦ 1 := by
      funext k
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, (hiter (k + 1)).1, (hiter k).2]
      simp
    have h1' : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 L) := by
      rw [← e1]
      exact h1
    have h2' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) := by
      rw [← e2]
      exact h2
    have := tendsto_nhds_unique tendsto_const_nhds h1'
    have := tendsto_nhds_unique tendsto_const_nhds h2'
    linarith

end CSLibExtTest.Algorithms.Lean.MDP.RelativeValueIteration
