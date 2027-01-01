/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.BaselineOnRareActions

/-!
# Tests for keeping a baseline on rarely seen state–action pairs

The example of `exists_loss_without_pooled_condition` with $\gamma = 9/10$: a maximizer of the
estimated value at the state $0$ is $9/2$ below the baseline there. No known pair: a bound for the
baseline alone. Every pair known: the bound of the simulation lemma of the library, and a best
policy that plays one action in every state. One state: equal values. With $\gamma = 9/10$ and
$e = 1/50$: at most $9/5$ below the baseline.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.BaselineOnRareActions

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open StochasticPolicy Cslib.Algorithms.Lean.MarkovDecision.BaselineOnRareActions

/-- `exists_loss_without_pooled_condition` with $\gamma = 9/10$, and a maximizer from item 1 of
`exists_best_in_class`: the estimated process is exact on the known pairs, and the maximizer of the
estimated value at the state $0$ is $9/2$ below the baseline there. -/
example : ∃ hγ0 : (0 : ℝ) ≤ 9 / 10, ∃ (M M' : MDP (Fin 4) Bool ℝ) (hM : M.Stochastic)
      (hM' : M'.Stochastic) (b : StochasticPolicy (Fin 4) Bool) (K : Finset (Fin 4 × Bool)),
      M.reward = M'.reward ∧ (∀ s a, (s, a) ∈ K → ∀ s', M'.prob s a s' = M.prob s a s') ∧
      ∃ ρ ∈ baselineClass b K,
        (∀ π ∈ baselineClass b K, stochValue M' (9 / 10) hM' hγ0 (by norm_num) π 0 ≤
          stochValue M' (9 / 10) hM' hγ0 (by norm_num) ρ 0) ∧
        stochValue M (9 / 10) hM hγ0 (by norm_num) ρ 0 =
          stochValue M (9 / 10) hM hγ0 (by norm_num) b 0 - 9 / 2 := by
  obtain ⟨hγ0, M, M', hM, hM', b, K, hr, -, hK, hloss⟩ :=
    exists_loss_without_pooled_condition (γ := 9 / 10) (by norm_num) (by norm_num)
  obtain ⟨ρ, hρ, hbest, -⟩ := exists_best_in_class hM' hγ0 (by norm_num : (9 / 10 : ℝ) < 1) b K
  refine ⟨hγ0, M, M', hM, hM', b, K, hr, hK, ρ, hρ, fun π hπ => hbest π hπ 0, ?_⟩
  rw [hloss ρ hρ fun π hπ => hbest π hπ 0]
  norm_num

/-- No known pair: item 1 of `value_bounds_in_class` bounds the difference of the true and the
estimated values of the baseline $b$ by $\gamma e / (2 (1 - \gamma)^2)$ when, in every state, the
rows averaged with the weights of $b$ are within $e$ in $\ell^1$. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {M M' : MDP S A ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (b : StochasticPolicy S A) {e : ℝ}
    (hU : ∀ s, ∑ s', |∑ a, b.prob s a * (M'.prob s a s' - M.prob s a s')| ≤ e) (s : S) :
    |stochValue M γ hM hγ0 hγ1 b s - stochValue M' γ hM' hγ0 hγ1 b s| ≤
      γ * e / (2 * (1 - γ) ^ 2) := by
  refine (value_bounds_in_class hM hM' hγ0 hγ1 hr hr01 b ∅ (e := e) (fun s a h => by simp at h)
    (fun s => ?_)).1 b (fun _ _ _ => rfl) s
  simpa [b.sum_prob] using hU s

/-- Every pair known: item 1 of `value_bounds_in_class` gives the bound
$\gamma \varepsilon / (1 - \gamma)^2$ of the simulation lemma of the library for every stationary
policy, when every row is within $\varepsilon$ in $\ell^1$. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {M M' : MDP S A ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {ε : ℝ}
    (hε : ∀ s a, ∑ s', |M.prob s a s' - M'.prob s a s'| ≤ ε) (π : StochasticPolicy S A) (s : S) :
    |stochValue M γ hM hγ0 hγ1 π s - stochValue M' γ hM' hγ0 hγ1 π s| ≤
      γ * ε / (1 - γ) ^ 2 := by
  have hA : Nonempty A := by
    rcases isEmpty_or_nonempty A with h | h
    · have := π.sum_prob s
      simp at this
    · exact h
  obtain ⟨a⟩ := hA
  have hε0 : 0 ≤ ε := (sum_nonneg fun _ _ => abs_nonneg _).trans (hε s a)
  have h := (value_bounds_in_class hM hM' hγ0 hγ1 hr hr01 π univ (e := ε)
    (fun s a _ => by simpa only [abs_sub_comm] using hε s a) (fun s => by simp)).1 π
    (fun _ _ h => absurd (mem_univ _) h) s
  have h1γ : 0 < 1 - γ := by linarith
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hγ0 hε0, pow_pos h1γ 2]

/-- Every pair known: `exists_best_in_class` gives a policy whose estimated value is at least that
of every stationary policy at every state, and which plays one action with probability $1$ in every
state. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {M' : MDP S A ℝ} (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (b : StochasticPolicy S A) :
    ∃ ρ : StochasticPolicy S A, (∀ π s, stochValue M' γ hM' hγ0 hγ1 π s ≤
        stochValue M' γ hM' hγ0 hγ1 ρ s) ∧ ∀ s, ∃ a, ρ.prob s a = 1 := by
  obtain ⟨ρ, -, hbest, hone⟩ := exists_best_in_class hM' hγ0 hγ1 b univ
  refine ⟨ρ, fun π s => hbest π (fun _ _ h => absurd (mem_univ _) h) s, fun s => ?_⟩
  have hA : Nonempty A := by
    rcases isEmpty_or_nonempty A with h | h
    · have := b.sum_prob s
      simp at this
    · exact h
  obtain ⟨a₀⟩ := hA
  obtain ⟨a, -, ha, -⟩ := hone s a₀ (mem_univ _)
  exact ⟨a, by simpa [b.sum_prob] using ha⟩

/-- One state: both conditions hold with $e = 0$, and item 1 of `value_bounds_in_class` gives equal
true and estimated values for every policy of the class. -/
example {A : Type*} [Fintype A] [DecidableEq A] {M M' : MDP Unit A ℝ} (hM : M.Stochastic)
    (hM' : M'.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (b : StochasticPolicy Unit A)
    (K : Finset (Unit × A)) (π : StochasticPolicy Unit A) (hπ : π ∈ baselineClass b K) :
    stochValue M γ hM hγ0 hγ1 π () = stochValue M' γ hM' hγ0 hγ1 π () := by
  have h1 : ∀ s a, M.prob s a () = 1 := fun s a => by simpa using hM.2 s a
  have h2 : ∀ s a, M'.prob s a () = 1 := fun s a => by simpa using hM'.2 s a
  have h := (value_bounds_in_class hM hM' hγ0 hγ1 hr hr01 b K (e := 0)
    (fun s a _ => by simp [h1, h2]) (fun s => by simp [h1, h2])).1 π hπ ()
  simpa [sub_eq_zero] using h

/-- With $\gamma = 9/10$ and $e = 1/50$: a policy from `exists_best_in_class` is at most $9/5$ below
the baseline at every state (item 2 of `value_bounds_in_class`). -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {M M' : MDP S A ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) (b : StochasticPolicy S A)
    (K : Finset (S × A))
    (hK : ∀ s a, (s, a) ∈ K → ∑ s', |M'.prob s a s' - M.prob s a s'| ≤ 1 / 50)
    (hU : ∀ s, ∑ s', |∑ a ∈ univ.filter (fun a => (s, a) ∉ K),
        b.prob s a * (M'.prob s a s' - M.prob s a s')| ≤
      1 / 50 * ∑ a ∈ univ.filter (fun a => (s, a) ∉ K), b.prob s a) :
    ∃ ρ ∈ baselineClass b K, ∀ s,
      stochValue M (9 / 10) hM (by norm_num) (by norm_num) b s - 9 / 5 ≤
        stochValue M (9 / 10) hM (by norm_num) (by norm_num) ρ s := by
  obtain ⟨ρ, hρ, hbest, -⟩ := exists_best_in_class hM' (by norm_num : (0 : ℝ) ≤ 9 / 10)
    (by norm_num : (9 / 10 : ℝ) < 1) b K
  refine ⟨ρ, hρ, fun s => ?_⟩
  have h := (value_bounds_in_class hM hM' (by norm_num : (0 : ℝ) ≤ 9 / 10)
    (by norm_num : (9 / 10 : ℝ) < 1) hr hr01 b K hK hU).2 ρ hρ s (fun π hπ => hbest π hπ s) b
    (fun _ _ _ => rfl)
  norm_num at h ⊢
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.BaselineOnRareActions
