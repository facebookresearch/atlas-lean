/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ClippedRewards

/-!
# Tests for what clipped rewards can cost

The tests use the process with two routes, the process with a prize followed by a loss, and a
process with one state and two actions that pay $1$ and $10$.

* The process with two routes, $M = 1$ and $p = 1/2$: its rewards are at most $1$, and cutting them
  at one changes nothing.
* One state, two actions paying $1$ and $10$, $0 \le \gamma < 1$: the policy that takes the first
  action is optimal for the cut rewards, and it gets $1/(1 - \gamma)$ against the optimum $10/(1 -
  \gamma)$, the share $1/10$.
* The same process with $\gamma = 0$: the values $1$ and $10$.
* Two routes with $M = 10$, $p = 9/10$, $\gamma = 1/2$: the optimal value at the start is $6$, and
  every policy that is optimal there for the cut rewards gets $2/3$.
* A prize followed by a loss $K = 10$, $\gamma = 1/2$: the optimal value at the start is $0$, and
  every policy that is optimal there for the cut rewards gets $-2$.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ClippedRewardsTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.ClippedRewards

/-- **A process with one state and two actions.** The process with one state, in which action $0$
pays $1$, action $1$ pays $B$, and the next state is the same state. -/
def tie (B : ℝ) : MDP Unit (Fin 2) ℝ where
  reward _ a := ![1, B] a
  prob _ _ _ := 1

-- The one-state process has transition probabilities.
theorem tie_stochastic (B : ℝ) : (tie B).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [tie]⟩

-- The largest of the values of two actions.
private theorem sup'_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
  fin_cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

-- Equal processes give equal values.
private theorem stochValue_congr' {M₁ M₂ : MDP Unit (Fin 2) ℝ} (h : M₁ = M₂)
    (h₁ : M₁.Stochastic) (h₂ : M₂.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : StochasticPolicy Unit (Fin 2)) :
    stochValue M₁ γ h₁ hγ0 hγ1 π = stochValue M₂ γ h₂ hγ0 hγ1 π := by
  subst h
  rfl

-- Equal processes give equal optimal values.
private theorem optimalValue_congr' {M₁ M₂ : MDP Unit (Fin 2) ℝ} (h : M₁ = M₂)
    (h₁ : M₁.Stochastic) (h₂ : M₂.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue M₁ γ h₁ hγ0 hγ1 = optimalValue M₂ γ h₂ hγ0 hγ1 := by
  subst h
  rfl

/-- For the process with two routes, $M = 1$ and $p = 1/2$, all rewards are at most $1$ and cutting
them at one gives the same process. -/
theorem bound_one : cutAtOne (twoRoutes 1 (1 / 2)) = twoRoutes 1 (1 / 2) := by
  refine (cut_at_one (twoRoutes_stochastic 1 (by norm_num) (by norm_num)) (γ := 1 / 2)
    (by norm_num) (by norm_num) le_rfl (fun s a => ?_)).2 (fun s a => ?_)
  · fin_cases s <;> norm_num [twoRoutes]
  · fin_cases s <;> norm_num [twoRoutes]

/-- For the process with one state and two actions paying $1$ and $10$, and $0 \le \gamma < 1$, the
policy that takes the first action is optimal for the rewards cut at one, its value is
$1 / (1 - \gamma)$, and the optimal value is $10 / (1 - \gamma)$. -/
theorem tie_after_cut {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    stochValue (cutAtOne (tie 10)) γ (tie_stochastic 10) hγ0 hγ1
        (StochasticPolicy.ofDet fun _ => 0) () =
      optimalValue (cutAtOne (tie 10)) γ (tie_stochastic 10) hγ0 hγ1 () ∧
    stochValue (tie 10) γ (tie_stochastic 10) hγ0 hγ1 (StochasticPolicy.ofDet fun _ => 0) () =
      1 / (1 - γ) ∧
    optimalValue (tie 10) γ (tie_stochastic 10) hγ0 hγ1 () = 10 / (1 - γ) := by
  have hd : 1 - γ ≠ 0 := by linarith
  have hfirst : ∀ B, stochValue (tie B) γ (tie_stochastic B) hγ0 hγ1
      (StochasticPolicy.ofDet fun _ => 0) = fun _ => 1 / (1 - γ) := fun B =>
    (eq_stochValue (tie_stochastic B) hγ0 hγ1 _ fun _ => by
      simp [qValue, tie, StochasticPolicy.ofDet_prob]
      field_simp
      ring).symm
  have hopt : ∀ B, 1 ≤ B → optimalValue (tie B) γ (tie_stochastic B) hγ0 hγ1 =
      fun _ => B / (1 - γ) := fun B hB =>
    (eq_optimalValue_of_bellman_eq (tie_stochastic B) hγ0 hγ1 (by
      funext s
      simp only [bellman, sup'_two]
      simp only [qValue, tie, Finset.univ_unique, Finset.sum_singleton, one_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by linarith)]
      field_simp
      ring)).symm
  have hcut : cutAtOne (tie 10) = tie 1 := by
    simp only [cutAtOne, rewardedBy, OptimalPolicySets.withReward, tie, MDP.mk.injEq, and_true]
    funext s a
    fin_cases a <;> norm_num
  refine ⟨?_, by rw [hfirst], by rw [hopt 10 (by norm_num)]⟩
  rw [stochValue_congr' hcut (tie_stochastic 10) (tie_stochastic 1),
    optimalValue_congr' hcut (tie_stochastic 10) (tie_stochastic 1), hfirst 1, hopt 1 le_rfl]

/-- For the process with one state and two actions paying $1$ and $10$, and $\gamma = 0$, the policy
that takes the first action has value $1$ and the optimal value is $10$. -/
theorem no_discount :
    stochValue (tie 10) 0 (tie_stochastic 10) le_rfl (by norm_num)
        (StochasticPolicy.ofDet fun _ => 0) () = 1 ∧
      optimalValue (tie 10) 0 (tie_stochastic 10) le_rfl (by norm_num) () = 10 := by
  have h := tie_after_cut (γ := 0) le_rfl (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h.2.1]; norm_num
  · rw [h.2.2]; norm_num

/-- For the process with two routes, $M = 10$, $p = 9/10$ and $\gamma = 1/2$, the optimal value at
the start is $6$, and every stationary stochastic policy that is optimal at the start for the
rewards cut at one has the value $2/3$ there. -/
theorem two_routes_numbers (π : StochasticPolicy (Fin 4) (Fin 2))
    (hπ : stochValue (cutAtOne (twoRoutes 10 (9 / 10))) (1 / 2)
        (twoRoutes_stochastic 10 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) π 0 =
      optimalValue (cutAtOne (twoRoutes 10 (9 / 10))) (1 / 2)
        (twoRoutes_stochastic 10 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) 0) :
    optimalValue (twoRoutes 10 (9 / 10)) (1 / 2)
        (twoRoutes_stochastic 10 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) 0 = 6 ∧
      stochValue (twoRoutes 10 (9 / 10)) (1 / 2)
        (twoRoutes_stochastic 10 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) π 0 =
        2 / 3 := by
  have h := two_routes (B := 10) (p := 9 / 10) (γ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hV : optimalValue (twoRoutes 10 (9 / 10)) (1 / 2)
      (twoRoutes_stochastic 10 (by norm_num) (by norm_num)) (by norm_num) (by norm_num) 0 = 6 := by
    rw [h.2.1]
    norm_num
  refine ⟨hV, ?_⟩
  have h4 := h.2.2.2 (by norm_num) (by norm_num) (by norm_num) π hπ
  rw [hV] at h4
  norm_num at h4
  linarith

/-- For the process with a prize followed by a loss $K = 10$ and $\gamma = 1/2$, the optimal value
at the start is $0$, and every stationary stochastic policy that is optimal at the start for the
rewards cut to $[-1, 1]$ has the value $-2$ there. -/
theorem loss_numbers (π : StochasticPolicy (Fin 4) (Fin 2))
    (hπ : stochValue (cutBoth (prizeThenLoss 10)) (1 / 2) (prizeThenLoss_stochastic 10)
        (by norm_num) (by norm_num) π 0 =
      optimalValue (cutBoth (prizeThenLoss 10)) (1 / 2) (prizeThenLoss_stochastic 10)
        (by norm_num) (by norm_num) 0) :
    optimalValue (prizeThenLoss 10) (1 / 2) (prizeThenLoss_stochastic 10) (by norm_num)
        (by norm_num) 0 = 0 ∧
      stochValue (prizeThenLoss 10) (1 / 2) (prizeThenLoss_stochastic 10) (by norm_num)
        (by norm_num) π 0 = -2 := by
  have h := losses_not_kept (K := 10) (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [h.2.1]
    norm_num
  · rw [h.2.2.2.2.1 π hπ]
    norm_num

end Cslib.Algorithms.Lean.MarkovDecision.ClippedRewardsTest
