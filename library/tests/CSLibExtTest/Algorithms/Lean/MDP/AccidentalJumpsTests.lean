/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.AccidentalJumps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for accidental jumps

* One state with rewards `1` and `2`, jumps to the same state, `γ = ε = 1/2`: the optimal value is
  `2 / (1 - 1/4) = 8/3` with discount `1/4` and `8/3 + (1/4)(8/3)/(1/2) = 4` with the jumps.
* `ε = 0`: the jumps change nothing. `ε = 1`: the transitions are the jump law, and the optimal
  policies are those of the process with discount `0`. `γ = 0`: the optimal value is that of the
  process with discount `0`.
* Two states with jump laws that do not depend on the action, `γ = ε = 1/2`: with jumps to the
  trap the optimal value is `(16/3, 0)` and the risky action stays optimal; with jumps to the
  first state it is `(8, 8/3)`.
* The bounds of the second theorem on the example of the third: `(16/3, 0) ≤ (6, 0) ≤ (8, 8/3)`.

Every hypothesis of the statements is proved.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.AccidentalJumps

namespace CSLibExtTest.Algorithms.Lean.MDP.AccidentalJumps

/-! ### One state -/

/-- One state and two actions with rewards `1` and `2`. -/
noncomputable def oneState : MDP (Fin 1) (Fin 2) ℝ where
  reward _ a := if a = 0 then 1 else 2
  prob _ _ _ := 1

/-- The process with one state is stochastic. -/
theorem oneState_stochastic : oneState.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [oneState]⟩

/-- The jumps to the only state are a law. -/
theorem oneState_jumps : (withJumps oneState (1 / 2) fun _ _ => fun _ => 1).Stochastic :=
  (anyJumps oneState oneState_stochastic (γ := 1 / 2) (ε := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1
    _ (by norm_num) (fun _ _ _ => zero_le_one) (fun _ _ => by simp)

/-- **One state.** With discount `1/4` the optimal value is `8/3`, and with jumps of probability
`1/2` to the state and discount `1/2` it is `4`. -/
theorem one_state :
    optimalValue oneState (1 / 2 * (1 - 1 / 2)) oneState_stochastic (by norm_num)
        (by norm_num) = (fun _ => 8 / 3) ∧
      optimalValue (withJumps oneState (1 / 2) fun _ _ => fun _ => 1) (1 / 2) oneState_jumps
        (by norm_num) (by norm_num) = (fun _ => 4) := by
  have hU : optimalValue oneState (1 / 2 * (1 - 1 / 2)) oneState_stochastic (by norm_num)
      (by norm_num) = (fun _ => 8 / 3) := by
    refine (eq_optimalValue_of_bellman_eq oneState_stochastic (by norm_num) (by norm_num)
      ?_).symm
    funext s
    apply le_antisymm
    · exact sup'_le _ _ fun a _ => by fin_cases a <;> norm_num [qValue, oneState]
    · exact le_sup'_of_le _ (mem_univ 1) (by norm_num [qValue, oneState])
  refine ⟨hU, ?_⟩
  rw [(sameJumps oneState oneState_stochastic (γ := 1 / 2) (ε := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) oneState_jumps).2.1, hU]
  funext s
  norm_num

/-! ### Extreme parameters -/

section Extremes

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **`ε = 0`.** Jumps of probability `0` do not change the optimal value. -/
theorem eps_zero (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ν : S → ℝ} (hJ : (withJumps M 0 fun _ _ => ν).Stochastic) :
    optimalValue (withJumps M 0 fun _ _ => ν) γ hJ hγ0 hγ1 =
      optimalValue M (γ * (1 - 0)) hM (by simpa using hγ0) (by simpa using hγ1) := by
  rw [(sameJumps M hM hγ0 hγ1 (by simpa using hγ0) (by simpa using hγ1) hJ).2.1]
  funext s
  simp

/-- **`ε = 1`.** The transitions are the jump law, and a policy is optimal with jumps of one law
exactly when it is optimal with discount `0`. -/
theorem eps_one (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ν : S → ℝ} (hJ : (withJumps M 1 fun _ _ => ν).Stochastic) (π : S → A) :
    (∀ s a s', (withJumps M 1 fun _ _ => ν).prob s a s' = ν s') ∧
      (policyValue (withJumps M 1 fun _ _ => ν) γ hJ hγ0 hγ1 π =
          optimalValue (withJumps M 1 fun _ _ => ν) γ hJ hγ0 hγ1 ↔
        policyValue M (γ * (1 - 1)) hM (by simp) (by simp) π =
          optimalValue M (γ * (1 - 1)) hM (by simp) (by simp)) :=
  ⟨fun s a s' => by simp [withJumps],
    (sameJumps M hM hγ0 hγ1 (by simp) (by simp) hJ).2.2 π⟩

/-- **`γ = 0`.** Without discount the jumps do not change the optimal value. -/
theorem gamma_zero (M : MDP S A ℝ) (hM : M.Stochastic) {ε : ℝ} {ν : S → ℝ}
    (hJ : (withJumps M ε fun _ _ => ν).Stochastic) :
    optimalValue (withJumps M ε fun _ _ => ν) 0 hJ le_rfl zero_lt_one =
      optimalValue M (0 * (1 - ε)) hM (by simp) (by simp) := by
  rw [(sameJumps M hM le_rfl zero_lt_one (by simp) (by simp) hJ).2.1]
  funext s
  simp

end Extremes

/-! ### Two states, jumps that do not depend on the action -/

/-- The optimal value of the example world with discount `1/2 · (1 - 1/2) = 1/4`. -/
theorem exampleWorld_value (hd0 : 0 ≤ (1 / 2 : ℝ) * (1 - 1 / 2))
    (hd1 : (1 / 2 : ℝ) * (1 - 1 / 2) < 1) :
    optimalValue exampleWorld (1 / 2 * (1 - 1 / 2)) exampleWorld_stochastic hd0 hd1 =
      ![16 / 3, 0] := by
  have key : ∀ (d : ℝ) (h : d = 1 / 4) (h0 : 0 ≤ d) (h1 : d < 1),
      optimalValue exampleWorld d exampleWorld_stochastic h0 h1 = ![16 / 3, 0] := by
    rintro d rfl h0 h1
    exact accidents_change_plan.2.2.1
  exact key _ (by norm_num) hd0 hd1

/-- The jumps of one law `ν` give a stochastic process. -/
theorem sameLaw_stochastic (ν : Fin 2 → ℝ) (hν0 : ∀ y, 0 ≤ ν y) (hν1 : ∑ y, ν y = 1) :
    (withJumps exampleWorld (1 / 2) fun _ _ => ν).Stochastic :=
  (anyJumps exampleWorld exampleWorld_stochastic (γ := 1 / 2) (ε := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1 _ (by norm_num) (fun _ _ y => hν0 y)
    (fun _ _ => hν1)

/-- **Jumps to the trap.** With jumps of probability `1/2` to the trap, whatever the action, the
optimal value with discount `1/2` is `(16/3, 0)`, and a policy is optimal exactly when it takes the
risky action, as without jumps. -/
theorem jumps_to_trap :
    optimalValue (withJumps exampleWorld (1 / 2) fun _ _ => ![0, 1]) (1 / 2)
        (sameLaw_stochastic _ (fun y => by fin_cases y <;> norm_num) (by simp)) (by norm_num)
        (by norm_num) = ![16 / 3, 0] ∧
      ∀ π : Fin 2 → Fin 2,
        (policyValue (withJumps exampleWorld (1 / 2) fun _ _ => ![0, 1]) (1 / 2)
            (sameLaw_stochastic _ (fun y => by fin_cases y <;> norm_num) (by simp)) (by norm_num)
            (by norm_num) π =
          optimalValue (withJumps exampleWorld (1 / 2) fun _ _ => ![0, 1]) (1 / 2)
            (sameLaw_stochastic _ (fun y => by fin_cases y <;> norm_num) (by simp)) (by norm_num)
            (by norm_num) ↔ π 0 = 0) := by
  obtain ⟨-, hopt, hiff⟩ := sameJumps exampleWorld exampleWorld_stochastic (γ := 1 / 2)
    (ε := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (sameLaw_stochastic ![0, 1] (fun y => by fin_cases y <;> norm_num) (by simp))
  refine ⟨?_, fun π => ?_⟩
  · rw [hopt, exampleWorld_value]
    funext s
    fin_cases s <;> simp
  · rw [hiff]
    have h := accidents_change_plan.2.2.2.2.1 π
    have key : ∀ (d : ℝ) (h : d = 1 / 4) (h0 : 0 ≤ d) (h1 : d < 1),
        (policyValue exampleWorld d exampleWorld_stochastic h0 h1 π =
          optimalValue exampleWorld d exampleWorld_stochastic h0 h1 ↔ π 0 = 0) := by
      rintro d rfl h0 h1
      exact h
    exact key _ (by norm_num) _ _

/-- **Jumps to the first state.** With jumps of probability `1/2` to the first state, whatever the
action, the optimal value with discount `1/2` is `(8, 8/3)`. -/
theorem jumps_to_first :
    optimalValue (withJumps exampleWorld (1 / 2) fun _ _ => ![1, 0]) (1 / 2)
        (sameLaw_stochastic _ (fun y => by fin_cases y <;> norm_num) (by simp)) (by norm_num)
        (by norm_num) = ![8, 8 / 3] := by
  rw [(sameJumps exampleWorld exampleWorld_stochastic (γ := 1 / 2) (ε := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (sameLaw_stochastic ![1, 0] (fun y => by fin_cases y <;> norm_num)
      (by simp))).2.1, exampleWorld_value]
  funext s
  fin_cases s <;> simp <;> norm_num

/-! ### Bounds for jumps that depend on the action -/

/-- **The bounds on the example.** With the jumps of the example, the optimal value `(6, 0)` lies
between `(16/3, 0)` and `(8, 8/3)`. -/
theorem example_bounds :
    ∀ s, ![(16 / 3 : ℝ), 0] s ≤ ![6, 0] s ∧ ![(6 : ℝ), 0] s ≤ ![8, 8 / 3] s := by
  have hQ0 := accidents_change_plan.1
  have hQ1 := accidents_change_plan.2.1
  obtain ⟨hst, -, hb, -, -⟩ := anyJumps exampleWorld exampleWorld_stochastic (γ := 1 / 2)
    (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ := hst exampleJumps (by norm_num) hQ0 hQ1
  intro s
  have h := hb exampleJumps hJ hQ0 hQ1 1 0 (fun y => by
      rw [exampleWorld_value]; fin_cases y <;> norm_num)
    (fun y => by rw [exampleWorld_value]; fin_cases y <;> norm_num) s
  rw [exampleWorld_value, (accidents_change_plan.2.2.2.2.2 hJ).1] at h
  fin_cases s <;> simp at h ⊢ <;> norm_num at h ⊢

end CSLibExtTest.Algorithms.Lean.MDP.AccidentalJumps
