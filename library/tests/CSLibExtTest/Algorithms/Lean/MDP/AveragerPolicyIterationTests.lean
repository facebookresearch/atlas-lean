/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.AveragerPolicyIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.AveragerPolicyIteration` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.AveragerPolicyIteration

open Cslib.Algorithms.Lean.MarkovDecision

/-! ### Special cases -/

section General

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- Test section: with `F` the identity the approximate values are the policy values, and the
-- first theorem gives the termination of policy iteration, `policyValue_policyIteration`.
example [DecidableEq S] (π : S → A) :
    policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 (Fintype.card (S → A)) π) =
      optimalValue M γ hM hγ0 hγ1 := by
  have h := ((averagerPolicyIteration hM hγ0 hγ1 (F := id) monotone_id
    (fun V c _ s => le_rfl)).2.2.2 (fun k => policyIteration hM hγ0 hγ1 k π)
    (fun k => policyValue M γ hM hγ0 hγ1 (policyIteration hM hγ0 hγ1 k π))
    (fun k => policyBellman_policyValue hM hγ0 hγ1 _) (fun k => ?_)).2.2.1
    (Fintype.card (S → A)) (by rw [Fintype.card_fun]; omega)
  · exact eq_optimalValue_of_bellman_eq hM hγ0 hγ1 h
  · change policyBellman M γ ((improve hM hγ0 hγ1)^[k + 1] π) _ = _
    rw [Function.iterate_succ_apply']
    exact policyBellman_greedy _

-- Test section: with no error in the greedy step, the second theorem gives the upper bound of
-- `optimalValue_sub_policyValue_le_of_greedy`.
example {μ : S → A} {J : S → ℝ} {δ : ℝ}
    (hJ : ∀ s, |J s - policyValue M γ hM hγ0 hγ1 μ s| ≤ δ)
    (hμ : policyBellman M γ μ J = bellman M γ J) (s : S) :
    optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 μ s ≤ 2 * γ * δ / (1 - γ) := by
  have h := (optimalValue_sub_policyValue_le_of_approxGreedy hM hγ0 hγ1).1 μ J δ 0 hJ
    (fun s => by rw [hμ]; linarith) s
  simpa using h

end General

/-! ### Two-state processes with exact numbers -/

private theorem hγ0 : (0 : ℝ) ≤ 1 / 2 := by norm_num

private theorem hγ1 : (1 / 2 : ℝ) < 1 := by norm_num

-- A value of the Bellman operator, from an upper bound on all actions attained by one.
private theorem bellman_eq_of {M : MDP (Fin 2) Bool ℝ} {V : Fin 2 → ℝ} {s : Fin 2} {x : ℝ}
    (hle : ∀ a, qValue M (1 / 2) V s a ≤ x) (a₀ : Bool) (h₀ : qValue M (1 / 2) V s a₀ = x) :
    bellman M (1 / 2) V s = x :=
  le_antisymm (Finset.sup'_le _ _ fun a _ => hle a) (h₀ ▸ Finset.le_sup' _ (Finset.mem_univ a₀))

/-! #### Aggregation of two states -/

-- State `0`: action `true` stays with reward `1/2`, action `false` moves to state `1` with
-- reward `0`. State `1` stays with reward `2`.
private def nextA (s : Fin 2) (a : Bool) : Fin 2 := if s = 0 ∧ a = true then 0 else 1

private noncomputable def MA : MDP (Fin 2) Bool ℝ :=
  ⟨fun s a => if s = 0 then (if a then 1 / 2 else 0) else 2,
    fun s a s' => if s' = nextA s a then 1 else 0⟩

private theorem MA_stochastic : MA.Stochastic :=
  ⟨fun s a s' => by simp only [MA]; split_ifs <;> norm_num, fun s a => by simp [MA]⟩

private theorem qValue_MA (V : Fin 2 → ℝ) (s : Fin 2) (a : Bool) :
    qValue MA (1 / 2) V s a =
      (if s = 0 then (if a then 1 / 2 else 0) else 2) + 1 / 2 * V (nextA s a) := by
  simp [qValue, MA]

-- Hard aggregation of both states into one: the average.
private noncomputable def avg (V : Fin 2 → ℝ) : Fin 2 → ℝ := fun _ => (V 0 + V 1) / 2

private theorem avg_mono : Monotone avg := fun U V h s => by
  simp only [avg]
  linarith [h 0, h 1]

private theorem avg_add (V : Fin 2 → ℝ) (c : ℝ) (_ : 0 ≤ c) (s : Fin 2) :
    avg (fun y => V y + c) s ≤ avg V s + c := by
  simp only [avg]
  linarith

-- Test section: policy iteration with the average as approximation, from the policy that always
-- plays `false`. Its approximate value is `2`; the greedy policy plays `true` in state `0`; its
-- approximate value `5/2` is the fixed point of the averaged Bellman operator, so the method
-- stops. The policy found has value `(1, 4)`, while the optimal value is `(2, 4)`.
example :
    avg (policyBellman MA (1 / 2) (fun _ => false) fun _ => 2) = (fun _ => 2) ∧
    policyBellman MA (1 / 2) (fun _ => true) (fun _ => 2) = bellman MA (1 / 2) (fun _ => 2) ∧
    avg (policyBellman MA (1 / 2) (fun _ => true) fun _ => 5 / 2) = (fun _ => 5 / 2) ∧
    avg (bellman MA (1 / 2) fun _ => 5 / 2) = (fun _ => 5 / 2) ∧
    avg (bellman MA (1 / 2) fun _ => 2) ≠ (fun _ => 2) ∧
    policyValue MA (1 / 2) MA_stochastic hγ0 hγ1 (fun _ => true) = ![1, 4] ∧
    optimalValue MA (1 / 2) MA_stochastic hγ0 hγ1 = ![2, 4] := by
  have hT2 : bellman MA (1 / 2) (fun _ => (2 : ℝ)) = ![3 / 2, 3] := by
    funext s
    refine bellman_eq_of (fun a => ?_) true ?_ <;> fin_cases s <;>
      (try cases a) <;> (simp only [qValue_MA]; simp) <;> norm_num
  have hT52 : bellman MA (1 / 2) (fun _ => (5 / 2 : ℝ)) = ![7 / 4, 13 / 4] := by
    funext s
    refine bellman_eq_of (fun a => ?_) true ?_ <;> fin_cases s <;>
      (try cases a) <;> (simp only [qValue_MA]; simp) <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext s
    simp only [avg, policyBellman, qValue_MA]
    simp
    norm_num
  · rw [hT2]
    funext s
    fin_cases s <;> (simp only [policyBellman, qValue_MA]; simp) <;> norm_num
  · funext s
    simp only [avg, policyBellman, qValue_MA]
    simp
    norm_num
  · rw [hT52]
    funext s
    simp [avg]
    norm_num
  · rw [hT2]
    intro h
    have := congrFun h 0
    simp [avg] at this
    norm_num at this
  · refine (eq_policyValue_of_policyBellman_eq MA_stochastic hγ0 hγ1 _ ?_).symm
    funext s
    fin_cases s <;> (simp only [policyBellman, qValue_MA]; simp [nextA]) <;> norm_num
  · refine (eq_optimalValue_of_bellman_eq MA_stochastic hγ0 hγ1 ?_).symm
    funext s
    refine bellman_eq_of (fun a => ?_) false ?_ <;> fin_cases s <;>
      (try cases a) <;> (simp only [qValue_MA]; simp [nextA]) <;> norm_num

/-! #### The bound of the second theorem is attained -/

-- State `0`: action `true` stays with reward `3/2`, action `false` moves to state `1` with
-- reward `0`. State `1` stays with reward `0`.
private def nextB (s : Fin 2) (a : Bool) : Fin 2 := if s = 0 ∧ a = true then 0 else 1

private noncomputable def MB : MDP (Fin 2) Bool ℝ :=
  ⟨fun s a => if s = 0 ∧ a = true then 3 / 2 else 0,
    fun s a s' => if s' = nextB s a then 1 else 0⟩

private theorem MB_stochastic : MB.Stochastic :=
  ⟨fun s a s' => by simp only [MB]; split_ifs <;> norm_num, fun s a => by simp [MB]⟩

private theorem qValue_MB (V : Fin 2 → ℝ) (s : Fin 2) (a : Bool) :
    qValue MB (1 / 2) V s a =
      (if s = 0 ∧ a = true then 3 / 2 else 0) + 1 / 2 * V (nextB s a) := by
  simp [qValue, MB]

-- Test section: with `γ = 1/2`, the policy that always plays `false` has value `0`. The estimate
-- `J = (-1, 1)` is within `ε = 1` of it, and the policy is greedy for `J` within `ε' = 1/2`. The
-- optimal value is `(3, 0)`, so the loss in state `0` is `3 = (2 γ ε + ε') / (1 - γ)`.
example :
    policyValue MB (1 / 2) MB_stochastic hγ0 hγ1 (fun _ => false) = 0 ∧
    (∀ s, |(![-1, 1] : Fin 2 → ℝ) s - policyValue MB (1 / 2) MB_stochastic hγ0 hγ1
      (fun _ => false) s| ≤ 1) ∧
    (∀ s, bellman MB (1 / 2) ![-1, 1] s - 1 / 2 ≤
      policyBellman MB (1 / 2) (fun _ => false) ![-1, 1] s) ∧
    optimalValue MB (1 / 2) MB_stochastic hγ0 hγ1 0 -
        policyValue MB (1 / 2) MB_stochastic hγ0 hγ1 (fun _ => false) 0 =
      (2 * (1 / 2) * 1 + 1 / 2) / (1 - 1 / 2) := by
  have hV : policyValue MB (1 / 2) MB_stochastic hγ0 hγ1 (fun _ => false) = 0 := by
    refine (eq_policyValue_of_policyBellman_eq MB_stochastic hγ0 hγ1 _ ?_).symm
    funext s
    fin_cases s <;> (simp only [policyBellman, qValue_MB]; simp)
  have hJ : bellman MB (1 / 2) ![-1, 1] = ![1, 1 / 2] := by
    funext s
    fin_cases s
    · refine bellman_eq_of (fun a => ?_) true ?_
      · cases a <;> (simp only [qValue_MB]; simp [nextB]) <;> norm_num
      · simp only [qValue_MB]; simp [nextB]; norm_num
    · refine bellman_eq_of (fun a => ?_) true ?_
      · cases a <;> (simp only [qValue_MB]; simp [nextB])
      · simp only [qValue_MB]; simp [nextB]
  have hstar : optimalValue MB (1 / 2) MB_stochastic hγ0 hγ1 = ![3, 0] := by
    refine (eq_optimalValue_of_bellman_eq MB_stochastic hγ0 hγ1 ?_).symm
    funext s
    fin_cases s
    · refine bellman_eq_of (fun a => ?_) true ?_
      · cases a <;> (simp only [qValue_MB]; simp [nextB]); norm_num
      · simp only [qValue_MB]; simp [nextB]; norm_num
    · refine bellman_eq_of (fun a => ?_) true ?_
      · cases a <;> (simp only [qValue_MB]; simp [nextB])
      · simp only [qValue_MB]; simp [nextB]
  refine ⟨hV, fun s => ?_, fun s => ?_, ?_⟩
  · rw [hV]
    fin_cases s <;> norm_num
  · rw [hJ]
    fin_cases s <;> (simp only [policyBellman, qValue_MB]; simp [nextB]); norm_num
  · rw [hstar, hV]
    norm_num

/-! #### With tied actions the policies need not settle -/

-- One state and two actions with reward `0`.
private def MT : MDP (Fin 1) Bool ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1⟩

-- Test section: with `F` the identity and the two actions tied, the policies that alternate
-- between them meet the hypotheses of policy iteration at every step, with approximate values
-- `0`, yet two successive policies always differ.
example :
    (∀ k : ℕ, id (policyBellman MT (1 / 2) (fun _ => Nat.bodd k) fun _ => 0) = fun _ => 0) ∧
    (∀ k : ℕ, policyBellman MT (1 / 2) (fun _ => Nat.bodd (k + 1)) (fun _ => 0) =
      bellman MT (1 / 2) fun _ => 0) ∧
    ∀ k : ℕ, (fun _ : Fin 1 => Nat.bodd (k + 1)) ≠ fun _ => Nat.bodd k := by
  refine ⟨fun k => ?_, fun k => ?_, fun k h => ?_⟩
  · funext s
    simp [policyBellman, qValue, MT]
  · funext s
    simp [policyBellman, bellman, qValue, MT]
  · have := congrFun h 0
    simp [Nat.bodd_succ] at this

end CSLibExtTest.Algorithms.Lean.MDP.AveragerPolicyIteration
