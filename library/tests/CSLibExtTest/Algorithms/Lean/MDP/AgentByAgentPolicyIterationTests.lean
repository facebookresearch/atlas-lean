/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AgentByAgentPolicyIteration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for agent-by-agent policy iteration

One state, two agents with two choices each, discount `1/2`.

* Rewards `1` for `(false, false)`, `2` for `(true, true)` and `0` otherwise: the policy
  `(false, false)` has value `2`, no single agent can improve on it, so every agent-by-agent step
  from it stays there, while the optimal value is `4`, the value of `(true, true)`.
* Rewards `0` for `(false, false)` and `(false, true)`, `1` for `(true, false)` and `2` for
  `(true, true)`: one agent-by-agent step from `(false, false)`, of value `0`, changes both
  agents and reaches `(true, true)`, of value `4`.
-/

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.AgentByAgentPolicyIteration

/-- The process with one state and rewards `r` on the actions of two agents. -/
noncomputable def proc (r : (Fin 2 → Bool) → ℝ) : MDP Unit ((_ : Fin 2) → Bool) ℝ :=
  ⟨fun _ a => r a, fun _ _ _ => 1⟩

theorem proc_stochastic (r : (Fin 2 → Bool) → ℝ) : (proc r).Stochastic :=
  ⟨fun _ _ _ => by norm_num [proc], fun _ _ => by simp [proc]⟩

/-- The value of a constant policy is twice its reward. -/
theorem policyValue_const (r : (Fin 2 → Bool) → ℝ) (a : Fin 2 → Bool) :
    policyValue (proc r) (1 / 2) (proc_stochastic r) (by norm_num) (by norm_num) (fun _ => a) =
      fun _ => 2 * r a :=
  (eq_policyValue_of_policyBellman_eq _ _ _ _ (funext fun _ => by
    simp [policyBellman, qValue, proc]; ring)).symm

/-- The action value of a constant policy. -/
theorem qValue_const (r : (Fin 2 → Bool) → ℝ) (a b : Fin 2 → Bool) :
    qValue (proc r) (1 / 2)
      (policyValue (proc r) (1 / 2) (proc_stochastic r) (by norm_num) (by norm_num)
        (fun _ => a)) () b = r b + r a := by
  rw [policyValue_const]
  simp [qValue, proc]

/-! ### A policy that no agent can improve, and is not optimal -/

/-- Rewards `1` for `(false, false)`, `2` for `(true, true)`, `0` otherwise. -/
noncomputable def coord (a : Fin 2 → Bool) : ℝ :=
  if a 0 = false ∧ a 1 = false then 1 else if a 0 = true ∧ a 1 = true then 2 else 0

/-- No single agent can improve on `(false, false)`, of value `2`. -/
theorem noImprove : ∀ s i (b : Bool), qValue (proc coord) (1 / 2)
    (policyValue (proc coord) (1 / 2) (proc_stochastic coord) (by norm_num) (by norm_num)
      (fun _ => ![false, false])) s (Function.update ![false, false] i b) ≤
    policyValue (proc coord) (1 / 2) (proc_stochastic coord) (by norm_num) (by norm_num)
      (fun _ => ![false, false]) s := by
  intro s i b
  rw [qValue_const, policyValue_const]
  fin_cases i <;> cases b <;> norm_num [coord, Function.update]

/-- So every agent-by-agent step from `(false, false)` stays there, with value `2`, while the
optimal value is `4`, attained by `(true, true)`. -/
example (μ' : Unit → (_ : Fin 2) → Bool)
    (hstep : ∀ s (i : Fin 2),
      (∀ b, qValue (proc coord) (1 / 2) (policyValue (proc coord) (1 / 2)
          (proc_stochastic coord) (by norm_num) (by norm_num) (fun _ => ![false, false])) s
          (Function.update (fun j => if j < i then μ' s j else ![false, false] j) i b) ≤
        qValue (proc coord) (1 / 2) (policyValue (proc coord) (1 / 2)
          (proc_stochastic coord) (by norm_num) (by norm_num) (fun _ => ![false, false])) s
          (Function.update (fun j => if j < i then μ' s j else ![false, false] j) i (μ' s i))) ∧
      ((∀ b, qValue (proc coord) (1 / 2) (policyValue (proc coord) (1 / 2)
          (proc_stochastic coord) (by norm_num) (by norm_num) (fun _ => ![false, false])) s
          (Function.update (fun j => if j < i then μ' s j else ![false, false] j) i b) ≤
        qValue (proc coord) (1 / 2) (policyValue (proc coord) (1 / 2)
          (proc_stochastic coord) (by norm_num) (by norm_num) (fun _ => ![false, false])) s
          (Function.update (fun j => if j < i then μ' s j else ![false, false] j) i
            (![false, false] i))) → μ' s i = ![false, false] i)) :
    μ' = (fun _ => ![false, false]) ∧
    policyValue (proc coord) (1 / 2) (proc_stochastic coord) (by norm_num) (by norm_num)
      (fun _ => ![false, false]) = (fun _ => 2) ∧
    optimalValue (proc coord) (1 / 2) (proc_stochastic coord) (by norm_num) (by norm_num) =
      (fun _ => 4) ∧
    policyValue (proc coord) (1 / 2) (proc_stochastic coord) (by norm_num) (by norm_num)
      (fun _ => ![true, true]) = (fun _ => 4) := by
  refine ⟨((agentByAgent_improvement (proc_stochastic coord) (by norm_num) (by norm_num)
    (fun _ => ![false, false]) μ' hstep).2.2.1).2 noImprove, ?_, ?_, ?_⟩
  · rw [policyValue_const]; norm_num [coord]
  · refine (eq_optimalValue_of_bellman_eq _ _ _ (funext fun s => ?_)).symm
    refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
    · simp only [qValue, proc, Finset.univ_unique, Finset.sum_singleton]
      unfold coord
      split_ifs <;> norm_num
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ ![true, true]))
      simp [qValue, proc, coord]
      norm_num
  · rw [policyValue_const]; norm_num [coord]

/-! ### A step that changes both agents -/

/-- Rewards `1` for `(true, false)`, `2` for `(true, true)`, `0` otherwise. -/
noncomputable def chain (a : Fin 2 → Bool) : ℝ :=
  if a 0 = true ∧ a 1 = false then 1 else if a 0 = true ∧ a 1 = true then 2 else 0

/-- The step from `(false, false)` to `(true, true)` is an agent-by-agent step, and it improves
the value from `0` to `4`. -/
example :
    let μ : Unit → (_ : Fin 2) → Bool := fun _ => ![false, false]
    let μ' : Unit → (_ : Fin 2) → Bool := fun _ => ![true, true]
    let Q := qValue (proc chain) (1 / 2)
      (policyValue (proc chain) (1 / 2) (proc_stochastic chain) (by norm_num) (by norm_num) μ)
    let pre : Fin 2 → Unit → (_ : Fin 2) → Bool := fun i s j => if j < i then μ' s j else μ s j
    (∀ s i, (∀ b, Q s (Function.update (pre i s) i b) ≤
        Q s (Function.update (pre i s) i (μ' s i))) ∧
      ((∀ b, Q s (Function.update (pre i s) i b) ≤ Q s (Function.update (pre i s) i (μ s i))) →
        μ' s i = μ s i)) ∧
    policyValue (proc chain) (1 / 2) (proc_stochastic chain) (by norm_num) (by norm_num) μ =
      (fun _ => 0) ∧
    policyValue (proc chain) (1 / 2) (proc_stochastic chain) (by norm_num) (by norm_num) μ' =
      (fun _ => 4) := by
  intro μ μ' Q pre
  have hQ : ∀ s b, Q s b = chain b + chain ![false, false] := fun s b => qValue_const chain _ b
  -- The intermediate actions: first agent `0` chooses, then agent `1` after agent `0` moved.
  have e0 : ∀ b, Function.update (pre 0 ()) 0 b = ![b, false] := fun b => by
    funext j
    fin_cases j <;> simp [pre, μ, Function.update]
  have e1 : ∀ b, Function.update (pre 1 ()) 1 b = ![true, b] := fun b => by
    funext j
    fin_cases j <;> simp [pre, μ, μ', Function.update]
  have hc : ∀ b c : Bool, chain ![b, c] =
      if b = true ∧ c = false then 1 else if b = true ∧ c = true then 2 else 0 := fun b c => rfl
  refine ⟨fun s i => ⟨fun b => ?_, fun h => ?_⟩, by rw [policyValue_const]; norm_num [chain],
    by rw [policyValue_const]; norm_num [chain]⟩
  · rw [hQ, hQ]
    cases s
    fin_cases i
    · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, e0, e0]
      cases b <;> simp [hc, μ']
    · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, e1, e1]
      cases b <;> simp [hc, μ']
  · have := h true
    rw [hQ, hQ] at this
    cases s
    fin_cases i
    · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, e0, e0] at this
      norm_num [hc, μ] at this
    · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, e1, e1] at this
      norm_num [hc, μ] at this

end CSLibExtTest.Algorithms.Lean.MDP.AgentByAgentPolicyIteration
