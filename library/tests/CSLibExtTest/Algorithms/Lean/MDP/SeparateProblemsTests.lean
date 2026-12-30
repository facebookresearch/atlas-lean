/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SeparateProblems

@[expose] public section

/-!
# Tests for two problems that share nothing

The tests use the processes of the module and one-state processes.

* Two one-state problems with one action and rewards $c_1$, $c_2$: the product has optimal value
  $(c_1 + c_2)/(1 - \gamma)$.
* Two jobs with a common limit and discount $1/2$: every limited policy is worth at most $3/2$ from
  the start, and the policy that works on the first job and then on the second respects the limit
  and is worth $3/2$.
* Two jobs without a limit: the optimal value from the start is $2$.
* The jointly rewarded process: $V^*(0, 1) = 1/2$, and the separate policy that moves exactly when
  the first problem is in the state $0$ is not optimal at every state.
-/

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.SeparateProblems

namespace CSLibExtTest.Algorithms.Lean.MDP.SeparateProblems

-- The process with one state, one action and the reward `c` is stochastic.
@[nolint docBlame]
theorem one_state_stochastic (c : ℝ) :
    (⟨fun _ _ => c, fun _ _ _ => 1⟩ : MDP Unit Unit ℝ).Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp⟩

/-- For two one-state problems with one action, rewards $c_1$ and $c_2$ and a discount
$0 \le \gamma < 1$, the product has optimal value $(c_1 + c_2)/(1 - \gamma)$. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c₁ c₂ : ℝ) :
    optimalValue (product ⟨fun _ _ => c₁, fun _ _ _ => 1⟩ ⟨fun _ _ => c₂, fun _ _ _ => 1⟩) γ
      (product_stochastic (one_state_stochastic c₁) (one_state_stochastic c₂)) hγ0 hγ1
      ((), ()) = (c₁ + c₂) / (1 - γ) := by
  have hone : ∀ c : ℝ, optimalValue (⟨fun _ _ => c, fun _ _ _ => 1⟩ : MDP Unit Unit ℝ) γ
      (one_state_stochastic c) hγ0 hγ1 = fun _ => c / (1 - γ) := by
    intro c
    symm
    apply eq_optimalValue_of_bellman_eq (one_state_stochastic c) hγ0 hγ1
    funext s
    have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
    simp only [bellman, qValue, Finset.univ_unique, Finset.sup'_singleton,
      Finset.sum_singleton, one_mul]
    field_simp
    ring
  rw [(values_add _ _ (one_state_stochastic c₁) (one_state_stochastic c₂) hγ0 hγ1).1, hone c₁,
    hone c₂]
  ring

/-- For two jobs that each pay $1$ once, with discount $1/2$, every policy of the product that never
works on both jobs at once is worth at most $3/2$ from the start. -/
example : ∀ π : Fin 2 × Fin 2 → Fin 2 × Fin 2, (∀ s, π s ≠ (1, 1)) →
    policyValue (product job job) (1 / 2) (product_stochastic job_stochastic job_stochastic)
      (by norm_num) (by norm_num) π (0, 0) ≤ 3 / 2 := by
  intro π hπ
  have h := (one_must_wait (γ := 1 / 2) (by norm_num) (by norm_num)).2.1 π hπ
  linarith

/-- For two jobs that each pay $1$ once, with discount $1/2$, the policy that works on the first job
while it is not done and then on the second never works on both jobs at once and is worth $3/2$ from
the start. -/
example :
    (∀ s : Fin 2 × Fin 2, (if s.1 = 0 then ((1, 0) : Fin 2 × Fin 2) else (0, 1)) ≠ (1, 1)) ∧
    policyValue (product job job) (1 / 2) (product_stochastic job_stochastic job_stochastic)
      (by norm_num) (by norm_num) (fun s => if s.1 = 0 then (1, 0) else (0, 1)) (0, 0) =
      3 / 2 := by
  refine ⟨by decide, ?_⟩
  rw [(one_must_wait (γ := 1 / 2) (by norm_num) (by norm_num)).2.2.1]
  norm_num

/-- For two jobs that each pay $1$ once and a discount $0 \le \gamma < 1$, without a limit, the
optimal value of the product from the start is $2$. -/
example {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optimalValue (product job job) γ (product_stochastic job_stochastic job_stochastic) hγ0 hγ1
      (0, 0) = 2 := by
  rw [(values_add job job job_stochastic job_stochastic hγ0 hγ1).1]
  dsimp only
  rw [(one_must_wait hγ0 hγ1).1]
  norm_num

/-- For the jointly rewarded process with discount $1/2$, $V^*(0, 1) = 1/2$, and the separate policy
that moves exactly when the first problem is in the state $0$ is not optimal at every state. -/
example :
    optimalValue jointSuccess (1 / 2) jointSuccess_stochastic (by norm_num) (by norm_num) (0, 1) =
      1 / 2 ∧
    policyValue jointSuccess (1 / 2) jointSuccess_stochastic (by norm_num) (by norm_num)
      (fun s => (if s.1 = 0 then 1 else 0, ())) ≠
      optimalValue jointSuccess (1 / 2) jointSuccess_stochastic (by norm_num) (by norm_num) := by
  obtain ⟨-, -, h01, -, -, hsep⟩ := joint_success
  exact ⟨h01, hsep (fun s => if s = 0 then 1 else 0) (fun _ => ())⟩

end CSLibExtTest.Algorithms.Lean.MDP.SeparateProblems
