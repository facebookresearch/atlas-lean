/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.InterruptedOptions

/-!
# Tests for interrupting an option when switching is worth more

Three states $0, 1, 2$ on a line; action $0$ moves right (from $2$ it stays at $2$), action $1$
stays; the reward is $1$ for staying at $1$ and $0$ otherwise. The option walk plays action $0$,
the option earn plays action $1$, neither ends by itself, the rule starts walk at $0$ and $2$ and
earn at $1$, and $\gamma = 1/2$. Without interruption the values are $2$ at the pair
$(1, \mathrm{earn})$ and $0$ elsewhere; ending walk on arrival at $1$ raises the value of the walk
from $0$ to $1$, and the strict gain applies there. With the rule that starts walk everywhere,
ending earn on arrival at $1$, where going on is worth $2$ and the restart $0$, lowers the value of
$(1, \mathrm{earn})$ from $2$ to $1$. Options that end surely everywhere are not changed by an
interruption; with one option the values do not depend on the ending probabilities; for the
discount $0$ the value of a pair is the reward of its first step. With every action as an option,
ending at every step and a policy as the rule, the execution has the value of the policy, which
gives the fact that no policy beats the optimal value.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.MDP.InterruptedOptions

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.InterruptedOptions

-- The next state on the line `0, 1, 2`: action `0` moves right (from `2` it stays), action `1`
-- stays.
@[nolint docBlame]
def step (s : Fin 3) (a : Fin 2) : Fin 3 :=
  if a = 0 then (if s = 0 then 1 else 2) else s

-- The line: reward `1` for staying at `1`, `0` otherwise; deterministic moves.
@[nolint docBlame]
def lineMDP : MDP (Fin 3) (Fin 2) ℝ where
  reward s a := if s = 1 ∧ a = 1 then 1 else 0
  prob s a s' := if s' = step s a then 1 else 0

-- The line is a stochastic process.
@[nolint docBlame]
theorem lineMDP_stochastic : lineMDP.Stochastic :=
  ⟨fun s a s' => by simp only [lineMDP]; split_ifs <;> norm_num,
    fun s a => by simp [lineMDP]⟩

-- Option `0` (walk) moves right, option `1` (earn) stays.
@[nolint docBlame]
def plan : Fin 2 → Fin 3 → Fin 2 := fun o _ => o

-- Neither option ends by itself.
@[nolint docBlame]
def never : Fin 2 → Fin 3 → unitInterval := fun _ _ => 0

-- The rule starts walk at `0` and `2` and earn at `1`.
@[nolint docBlame]
def rule : Fin 3 → Fin 2 := ![0, 1, 0]

/-- Without interruption, the walk from `0` is worth `0`, earn at `1` is worth `2`, and the
values are `2` at the pair (1, earn) and `0` elsewhere. -/
theorem uninterrupted :
    optionValue lineMDP (1 / 2) lineMDP_stochastic (by norm_num) (by norm_num) plan never rule =
      fun p => if p.1 = 1 ∧ p.2 = 1 then 2 else 0 := by
  refine ((optionValue_eq lineMDP_stochastic _ _ plan never rule).2 _ fun s o => ?_).symm
  fin_cases s <;> fin_cases o <;> simp [lineMDP, step, plan, never, rule, one_add_one_eq_two]

/-- Ending walk on arrival at `1` raises the value of the walk from `0` from `0` to `1`. -/
example :
    optionValue lineMDP (1 / 2) lineMDP_stochastic (by norm_num) (by norm_num) plan
      (interruptAt never {((1 : Fin 3), (0 : Fin 2))}) rule (0, 0) = 1 := by
  have h := (optionValue_eq lineMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) plan (interruptAt never {((1 : Fin 3), (0 : Fin 2))}) rule).2
    (fun p => if p.1 = 1 ∧ p.2 = 1 then 2 else if p.1 = 0 ∧ p.2 = 0 then 1 else 0)
    (fun s o => by
      fin_cases s <;> fin_cases o <;>
        simp [lineMDP, step, plan, never, rule, interruptAt, one_add_one_eq_two])
  rw [← h]
  simp

/-- Ending walk on arrival at `1` strictly raises the value of the walk from `0`: its first step
reaches the pair (1, walk), where going on is worth `0` and the restart `2`. -/
example :
    optionValue lineMDP (1 / 2) lineMDP_stochastic (by norm_num) (by norm_num) plan never rule
        (0, 0) <
      optionValue lineMDP (1 / 2) lineMDP_stochastic (by norm_num) (by norm_num) plan
        (interruptAt never {((1 : Fin 3), (0 : Fin 2))}) rule (0, 0) := by
  have hU := uninterrupted
  refine (optionValue_le_interruptAt lineMDP_stochastic _ _ plan never rule _ ?_).2 0 0 1
    (by norm_num) (by simp [lineMDP, step, plan]) rfl ?_ (by simp [never])
  · rintro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [hU]
    simp [rule]
  · rw [hU]
    simp [rule]

-- The rule that starts walk everywhere.
@[nolint docBlame]
def walkRule : Fin 3 → Fin 2 := fun _ => 0

/-- With wrong values an interruption can hurt: when the rule starts walk at `1`, going on with
earn at `1` is worth `2` and the restart `0`, and ending earn on arrival at `1` lowers the value
of the pair (1, earn) from `2` to `1`. -/
example :
    optionValue lineMDP (1 / 2) lineMDP_stochastic (by norm_num) (by norm_num) plan never walkRule
        (1, 1) = 2 ∧
    optionValue lineMDP (1 / 2) lineMDP_stochastic (by norm_num) (by norm_num) plan never walkRule
        (1, 0) = 0 ∧
    optionValue lineMDP (1 / 2) lineMDP_stochastic (by norm_num) (by norm_num) plan
        (interruptAt never {((1 : Fin 3), (1 : Fin 2))}) walkRule (1, 1) = 1 := by
  have hU := (optionValue_eq lineMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) plan never walkRule).2
    (fun p => if p.1 = 1 ∧ p.2 = 1 then 2 else 0)
    (fun s o => by
      fin_cases s <;> fin_cases o <;>
        simp [lineMDP, step, plan, never, walkRule, one_add_one_eq_two])
  have hU' := (optionValue_eq lineMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) plan (interruptAt never {((1 : Fin 3), (1 : Fin 2))})
    walkRule).2
    (fun p => if p.1 = 1 ∧ p.2 = 1 then 1 else 0)
    (fun s o => by
      fin_cases s <;> fin_cases o <;> simp [lineMDP, step, plan, never, walkRule, interruptAt])
  rw [← hU, ← hU']
  simp

/-- Options that already end surely everywhere are not changed by an interruption. -/
example {S O : Type*} (D : Set (S × O)) :
    interruptAt (fun (_ : O) (_ : S) => (1 : unitInterval)) D = fun _ _ => 1 := by
  funext o s
  simp [interruptAt]

/-- With one option, ending and restarting it changes nothing: the values do not depend on the
ending probabilities. -/
example {S A : Type*} [Fintype S] [DecidableEq S] {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : Unit → S → A) (β β' : Unit → S → unitInterval)
    (μ : S → Unit) :
    optionValue M γ hM hγ0 hγ1 π β μ = optionValue M γ hM hγ0 hγ1 π β' μ := by
  refine (optionValue_eq hM hγ0 hγ1 π β' μ).2 _ fun s o => ?_
  rw [(optionValue_eq hM hγ0 hγ1 π β μ).1 s o]
  congr 2
  refine sum_congr rfl fun s' _ => ?_
  have h1 : μ s' = o := Subsingleton.elim _ _
  rw [h1]
  ring

/-- For the discount `0`, the value of a pair is the reward of its first step. -/
example {S A O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    {M : MDP S A ℝ} (hM : M.Stochastic) (π : O → S → A) (β : O → S → unitInterval) (μ : S → O)
    (s : S) (o : O) :
    optionValue M 0 hM le_rfl zero_lt_one π β μ (s, o) = M.reward s (π o s) := by
  rw [(optionValue_eq hM le_rfl zero_lt_one π β μ).1 s o]
  simp

/-- No policy beats the optimal value: with every action as an option, ending at every step and
the policy as the rule, the execution has the value of the policy, which is then at most the
optimal value. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) :
    policyValue M γ hM hγ0 hγ1 σ ≤ optimalValue M γ hM hγ0 hγ1 := by
  set V := policyValue M γ hM hγ0 hγ1 σ
  have hV := policyBellman_policyValue hM hγ0 hγ1 σ
  have hU := (optionValue_eq hM hγ0 hγ1 (fun a _ => a) (fun _ _ => 1) σ).2
    (fun p => qValue M γ V p.1 p.2) (fun s a => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      have : ∀ s', qValue M γ V s' (σ s') = V s' := fun s' => congrFun hV s'
      simp only [this]
      rfl)
  have hO := (optimalValue_restrictMDP_le hM hγ0 hγ1 (fun (a : A) (_ : S) => a)).2.2
    (fun s => ⟨greedy M γ (optimalValue M γ hM hγ0 hγ1) s, by
      rw [qValue_greedy]
      exact congrFun (bellman_optimalValue hM hγ0 hγ1) s⟩)
  intro s
  have h1 := (optionValue_le_optimalValue_restrictMDP hM hγ0 hγ1 (fun (a : A) (_ : S) => a)).1
    (fun _ _ => 1) σ s (σ s)
  rw [← hU, hO] at h1
  calc V s = qValue M γ V s (σ s) := (congrFun hV s).symm
    _ ≤ optimalValue M γ hM hγ0 hγ1 s := h1

end CSLibExtTest.Algorithms.Lean.MDP.InterruptedOptions
