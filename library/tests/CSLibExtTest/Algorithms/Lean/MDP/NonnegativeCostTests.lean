/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.NonnegativeCost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for dynamic programming with nonnegative costs

* A state `0` with a free loop and an exit of cost `1` to an absorbing state `1` without cost.
  The optimal cost is `0`, attained by looping for ever, a policy that never reaches the
  absorbing state. Every `J = (v, 0)` with `v ≤ 1` solves Bellman's equation, so the solution is
  not unique, and value iteration from `(1, 0)` stays there. The exit policy attains the minimum
  in Bellman's equation at `(1, 0)` but not at the optimal cost, and is not optimal.
* With infinitely many actions value iteration from `0` can stop below the optimal cost: from a
  start state the action `n` leads, at no cost, into a chain that pays `1` after `n` more steps.
  Value iteration from `0` stays at `0` in the start state, while its limit `J*` does not solve
  Bellman's equation there: `(T J*)(start) = 1`.
-/

open Cslib.Algorithms.Lean.MarkovDecision
open scoped ENNReal

namespace CSLibExtTest.Algorithms.Lean.MDP.NonnegativeCost

/-- The sum against a point mass. -/
theorem tsum_pure_mul {S : Type} (z : S) (J : S → ℝ≥0∞) :
    ∑' y, PMF.pure z y * J y = J z := by
  rw [tsum_eq_single z fun y hy => by simp [PMF.pure_apply, hy]]
  simp [PMF.pure_apply]

/-- The minimum over two actions. -/
theorem inf'_bool (f : Bool → ℝ≥0∞) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f false) (f true) :=
  le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ _)) (Finset.inf'_le f (Finset.mem_univ _)))
    (Finset.le_inf' _ _ fun a _ => by cases a <;> simp)

/-! ### A free loop and an exit -/

/-- The cost: `1` for exiting from state `0`, `0` otherwise. -/
noncomputable def cost (s : Fin 2) (a : Bool) : ℝ≥0∞ := if s = 0 ∧ a = true then 1 else 0

/-- The transitions: from state `0` the action `false` loops and `true` exits to state `1`,
which is absorbing. -/
noncomputable def trans (s : Fin 2) (a : Bool) : PMF (Fin 2) :=
  PMF.pure (if s = 0 ∧ a = false then 0 else 1)

/-- The Bellman operator of the example. -/
noncomputable def bel (J : Fin 2 → ℝ≥0∞) (s : Fin 2) : ℝ≥0∞ :=
  Finset.univ.inf' Finset.univ_nonempty fun a => cost s a + ∑' y, trans s a y * J y

theorem bel_apply (J : Fin 2 → ℝ≥0∞) :
    bel J 0 = min (J 0) (1 + J 1) ∧ bel J 1 = J 1 := by
  constructor
  · simp [bel, cost, trans]
    exact min_comm _ _
  · simp [bel, cost, trans]

/-- Every `J = (v, 0)` with `v ≤ 1` solves Bellman's equation. -/
theorem bel_fixed (v : ℝ≥0∞) (hv : v ≤ 1) : bel ![v, 0] = ![v, 0] := by
  funext s
  fin_cases s
  · simp [(bel_apply _).1, hv]
  · simp [(bel_apply _).2]

/-- The optimal cost is `0`. -/
theorem optimal_zero : (fun s => ⨆ k, bel^[k] 0 s) = 0 := by
  have h : bel 0 = 0 := by
    have e : (0 : Fin 2 → ℝ≥0∞) = ![0, 0] := funext fun s => by fin_cases s <;> rfl
    rw [e]
    exact bel_fixed 0 zero_le
  funext s
  simp [Function.iterate_fixed h]

/-- The first theorem applies: the optimal cost `0` is the least solution, below `(1, 0)`. -/
example : (fun s => ⨆ k, bel^[k] 0 s) ≤ ![1, 0] :=
  (nonnegativeCost_optimal cost trans).2.1 _ (bel_fixed 1 le_rfl).le

/-- Value iteration from `(1, 0)` stays at `(1, 0)`, above the optimal cost `0`. -/
example (k : ℕ) : bel^[k] ![1, 0] = ![1, 0] ∧ ![(1 : ℝ≥0∞), 0] ≠ 0 :=
  ⟨Function.iterate_fixed (bel_fixed 1 le_rfl) k, fun h => by simpa using congrFun h 0⟩

/-- The exit policy attains the minimum in Bellman's equation at `(1, 0)` but not at the optimal
cost `0`, so it is not optimal; the loop attains it at `0`, so it is optimal. -/
example :
    (fun s => cost s true + ∑' y, trans s true y * (![1, 0] : Fin 2 → ℝ≥0∞) y) = bel ![1, 0] ∧
    (fun s => ⨆ k, (fun J s => cost s true + ∑' y, trans s true y * J y)^[k] 0 s) ≠
      (fun s => ⨆ k, bel^[k] 0 s) ∧
    (fun s => ⨆ k, (fun J s => cost s false + ∑' y, trans s false y * J y)^[k] 0 s) =
      (fun s => ⨆ k, bel^[k] 0 s) := by
  refine ⟨funext fun s => ?_, fun h => ?_, ?_⟩
  · rw [bel_fixed 1 le_rfl]
    fin_cases s <;> simp [cost, trans]
  · have h2 := congrFun ((nonnegativeCost_stationary cost trans fun _ => true).2.1 h) 0
    change cost 0 true + ∑' y, trans 0 true y * (fun s => ⨆ k, bel^[k] 0 s) y =
      bel (fun s => ⨆ k, bel^[k] 0 s) 0 at h2
    rw [optimal_zero] at h2
    simp [bel_apply, cost, trans] at h2
  · refine (nonnegativeCost_stationary cost trans fun _ => false).2.2 ?_
    change (fun s => cost s false + ∑' y, trans s false y * (fun s => ⨆ k, bel^[k] 0 s) y) =
      bel (fun s => ⨆ k, bel^[k] 0 s)
    rw [optimal_zero]
    funext s
    fin_cases s <;> simp [bel_apply, cost, trans]

/-! ### Infinitely many actions -/

/-- The next state: `0` is absorbing, `1` is the start, and `j + 2` is a chain state with `j`
steps left before the cost; from the start the action `n` leads to `n + 2`. -/
def nextState : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, n => n + 2
  | 2, _ => 0
  | j + 3, _ => j + 2

/-- The cost: `1` at the end of the chain, `0` elsewhere. -/
noncomputable def chainCost (s : ℕ) (_ : ℕ) : ℝ≥0∞ := if s = 2 then 1 else 0

/-- The Bellman operator with infinitely many actions. -/
noncomputable def belInf (J : ℕ → ℝ≥0∞) (s : ℕ) : ℝ≥0∞ := ⨅ n, chainCost s n + J (nextState s n)

theorem belInf_iterate (k : ℕ) :
    belInf^[k] 0 0 = 0 ∧ ∀ j, belInf^[k] 0 (j + 2) = if j < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨by simp [belInf, nextState, chainCost, ih.1], fun j => ?_⟩
    rcases j with _ | j
    · simp [belInf, nextState, chainCost, ih.1]
    · have e : ∀ n, nextState (j + 1 + 2) n = j + 2 := fun n => rfl
      simp only [belInf, chainCost, e, show j + 1 + 2 ≠ 2 by omega, ↓reduceIte, zero_add,
        iInf_const, ih.2 j]
      split_ifs <;> first | rfl | omega

/-- Value iteration from `0` stays at `0` in the start state, but `T J* = 1` there. -/
example : (∀ k, belInf^[k] 0 1 = 0) ∧ belInf (fun s => ⨆ k, belInf^[k] 0 s) 1 = 1 := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases k with _ | k
    · simp
    · rw [Function.iterate_succ_apply']
      refine le_antisymm (iInf_le_of_le k ?_) zero_le
      simp [chainCost, nextState, (belInf_iterate k).2 k]
  · have h : ∀ j, (⨆ k, belInf^[k] 0 (j + 2)) = 1 := fun j =>
      le_antisymm (iSup_le fun k => by rw [(belInf_iterate k).2 j]; split_ifs <;> simp)
        (le_iSup_of_le (j + 1) (by simp [(belInf_iterate (j + 1)).2 j]))
    simp [belInf, chainCost, nextState, h]

end CSLibExtTest.Algorithms.Lean.MDP.NonnegativeCost
