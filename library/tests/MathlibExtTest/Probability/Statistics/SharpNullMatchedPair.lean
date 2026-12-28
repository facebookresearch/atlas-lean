/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SharpNullMatchedPair
import Mathlib.Tactic.NormNum

/-! # Checks for a matched pair under the sharp null -/

open MathlibExt.Probability.Causality

-- The assignment reverses the sign. Squaring the magnitude gives the same score.
example :
    let r : Fin 2 → ℝ := fun j => if j = 0 then 2 else 7
    diffInMeans r r {0} = -5 ∧ diffInMeans r r {1} = 5 ∧
      |diffInMeans r r {0}| = 5 ∧ |diffInMeans r r {0}| ^ 2 = |diffInMeans r r {1}| ^ 2 := by
  intro r
  have h₀ := diffInMeans_matched_pair_of_sharp_null r r (fun _ => rfl) {0} (by decide)
  have h₁ := diffInMeans_matched_pair_of_sharp_null r r (fun _ => rfl) {1} (by decide)
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  refine ⟨h₀.1.trans ?_, h₁.1.trans ?_, h₀.2.1.trans ?_, ?_⟩
  · norm_num [r]
  · norm_num [r]
  · norm_num [r]
  · rw [← hc]
    exact h₀.2.2 (fun x => x ^ 2)

-- A tie has zero observed difference for either assignment, at any common outcome.
example (x : ℝ) (S : Finset (Fin 2)) (hS : S.card = 1) :
    diffInMeans (fun _ => x) (fun _ => x) S = 0 := by
  have h := diffInMeans_matched_pair_of_sharp_null (fun _ => x) (fun _ => x) (fun _ => rfl) S hS
  exact abs_eq_zero.mp (h.2.1.trans (by simp))
