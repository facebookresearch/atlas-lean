/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PointBasedValueIteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for `CSLibExt.Algorithms.Lean.MDP.PointBasedValueIteration` -/

namespace CSLibExtTest.Algorithms.Lean.MDP.PointBasedValueIteration

open Cslib.Algorithms.Lean.MarkovDecision Finset

/-! ### A fully observed process: value iteration at the vertices -/

section FullyObserved

variable {S A : Type} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S]

-- The fully observed process: the observation is the next state.
private def fullyObserved (M : MDP S A ℝ) : POMDP S A S ℝ :=
  { M with obs := fun _ y o => if o = y then 1 else 0 }

omit [Fintype A] [Nonempty A] in
private theorem fullyObserved_stochastic {M : MDP S A ℝ} (hM : M.Stochastic) :
    (fullyObserved M).Stochastic :=
  ⟨hM, fun _ _ _ => by simp only [fullyObserved]; split_ifs <;> norm_num,
    fun _ y => by simp [fullyObserved]⟩

-- Test section: with every vertex of the belief simplex among the beliefs and the state observed,
-- value iteration on beliefs from the zero vector is `valueIteration` at the vertices.
example (M : MDP S A ℝ) (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (n : ℕ) (s : S) :
    (beliefBellman (fullyObserved M) γ)^[n] (alphaValue {0}) (Pi.single s 1) =
      valueIteration M γ n 0 s := by
  have h := beliefBellman_alphaValue (fullyObserved M) (fullyObserved_stochastic hM) hγ0
  induction n generalizing s with
  | zero => simp [alphaValue, valueIteration]
  | succ n ih =>
    rw [Function.iterate_succ_apply', valueIteration, Function.iterate_succ_apply']
    change _ = bellman M γ (valueIteration M γ n 0) s
    simp only [beliefBellman, bellman, qValue]
    congr 1
    funext a
    -- the next belief after `a` and `o` is `p(o | s, a)` times the vertex at `o`
    have hτ : ∀ o, (fun y => (fullyObserved M).obs a y o *
        ∑ s', (Pi.single s 1 : S → ℝ) s' * (fullyObserved M).prob s' a y) =
          M.prob s a o • (Pi.single o 1 : S → ℝ) := fun o => by
      funext y
      by_cases hy : o = y
      · subst hy
        simp [fullyObserved, Pi.single_apply]
      · simp [fullyObserved, Pi.single_apply, hy, Ne.symm hy]
    simp only [hτ]
    rw [h.2.1 {0} (singleton_nonempty 0) n]
    simp only [h.2.2.1 _ _ _ (hM.1 s a _)]
    rw [← h.2.1 {0} (singleton_nonempty 0) n]
    simp only [ih]
    simp [fullyObserved, Pi.single_apply, qValue]

end FullyObserved

/-! ### Two states observed through noise: one exact backup -/

-- Two states that never change, no reward, one action, and an observation that tells the state
-- right with probability `3/4`.
private noncomputable def MN : POMDP (Fin 2) Unit Bool ℝ :=
  { reward := fun _ _ => 0
    prob := fun s _ y => if y = s then 1 else 0
    obs := fun _ y o => if o = (y = 1) then 3 / 4 else 1 / 4 }

-- The vectors `(1, 0)` and `(0, 1)`.
private noncomputable def Γ₂ : Finset (Fin 2 → ℝ) := {![1, 0], ![0, 1]}

private theorem Γ₂_nonempty : Γ₂.Nonempty := ⟨![1, 0], by simp [Γ₂]⟩

-- Test section: with `γ = 1/2` and the uniform belief, one exact backup of `{(1, 0), (0, 1)}` has
-- the value `3/8`, attained by the vector `(3/8, 3/8)` of the backup. Without the observation the
-- value would be `γ · 1/2 = 1/4`.
example :
    beliefBellman MN (1 / 2) (alphaValue Γ₂) ![1 / 2, 1 / 2] = 3 / 8 ∧
    (![3 / 8, 3 / 8] : Fin 2 → ℝ) ∈ exactBackup MN (1 / 2) Γ₂ ∧
    ∑ s, (![3 / 8, 3 / 8] : Fin 2 → ℝ) s * (![1 / 2, 1 / 2] : Fin 2 → ℝ) s = 3 / 8 := by
  have hval : ∀ o : Bool, alphaValue Γ₂ (fun y => MN.obs () y o *
      ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * MN.prob s () y) = 3 / 8 := by
    intro o
    have hpair : ∀ α : Fin 2 → ℝ, ∑ y, α y * (MN.obs () y o *
        ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s * MN.prob s () y) =
          α 0 * MN.obs () 0 o / 2 + α 1 * MN.obs () 1 o / 2 := fun α => by
      cases o <;> simp [Fin.sum_univ_two, MN] <;> ring
    have hne : Γ₂.Nonempty := Γ₂_nonempty
    simp only [alphaValue, hne, ↓reduceDIte, hpair]
    cases o <;> simp [Γ₂, MN] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [beliefBellman, hval]
    simp [MN]
  · classical
    unfold exactBackup
    rw [mem_image]
    refine ⟨((), fun o => if o then ⟨![0, 1], by simp [Γ₂]⟩ else ⟨![1, 0], by simp [Γ₂]⟩),
      mem_univ _, ?_⟩
    funext s
    fin_cases s <;> simp [MN, Fin.sum_univ_two] <;> norm_num
  · simp [Fin.sum_univ_two]
    norm_num

end CSLibExtTest.Algorithms.Lean.MDP.PointBasedValueIteration
