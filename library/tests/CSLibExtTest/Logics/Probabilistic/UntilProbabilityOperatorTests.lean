/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Probabilistic.UntilProbabilityOperator
import Mathlib.Probability.ProbabilityMassFunction.Monad

open Cslib.Probabilistic Cslib.Modal.ProbabilisticMuCalculus
open scoped ENNReal

example {S AP : Type*} [Countable S] (D : DTMC S AP) (A B : Set S) :
    Monotone (D.untilOperator A B) :=
  (D.untilOperator A B).monotone

-- On an infinite chain the only successor of n is n + 1. The target takes priority
-- at the overlap, and even a constant one input cannot rescue a state outside both sets.
example (f : ℕ → Degree) :
    let D : DTMC ℕ Empty := ⟨0, fun n ↦ PMF.pure (n + 1), fun _ ↦ ∅⟩
    let F := D.untilOperator {0, 1} {1, 2}
    F ⊥ 1 = ⊤ ∧ F ⊥ 2 = ⊤ ∧ F ⊤ 3 = ⊥ ∧ F f 0 = f 1 := by
  intro D F
  have hfin : ∀ s, (D.transition s).support.Finite := by simp [D]
  have hsucc : (hfin 0).toFinset = {1} := by ext t; simp [D]
  refine ⟨D.untilOperator_of_mem _ _ _ (by simp), D.untilOperator_of_mem _ _ _ (by simp),
    D.untilOperator_of_notMem_union _ _ _ (by simp), Subtype.ext ?_⟩
  dsimp only [F]
  rw [D.untilOperator_apply _ _ _ hfin, hsucc]
  simp [D]

-- Both successor values contribute with their own weights, including when one weight vanishes.
example (D : DTMC Bool Unit) (f : Bool → Degree) :
    (D.untilOperator Set.univ {true} f false : ℝ≥0∞) =
      D.transition false true * (f true : ℝ≥0∞) + D.transition false false * (f false : ℝ≥0∞) := by
  rw [D.untilOperator_of_mem_sdiff _ _ _ (by simp)]
  change (∑' b, D.transition false b * (f b : ℝ≥0∞)) = _
  rw [tsum_fintype, Fintype.sum_bool]
