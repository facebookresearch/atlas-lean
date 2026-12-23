/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OptimalAtomicCdfApproximation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (F : ℝ → ℝ) (inc : StrictMono F) (r : Set.range F = Set.Ioo 0 1)
    (t : ℝ) (fit : (∀ z≤t, |F z|≤1/2) ∧ (∀ z≥t, |F z-1|≤1/2)) : F t=1/2 := by
  let x := fun _ : ℕ => t; let c := fun j : ℕ => (j:ℝ)
  have valid : (∀ i j : ℕ,i<j → j<1 → x i<x j) ∧ c 0=0 ∧ c 1=1 ∧ ∀ i<1,c i<c (i+1) := by
    refine ⟨by intros; omega,by simp [c],by simp [c],?_⟩; intro i _; simp [c]
  have best := ((optimal_atomic_cdf_approximation 1 (by decide) F inc r).2.2 x c valid).2
  have good : ∀ j≤1,∀ z : ℝ,(0<j → x (j-1)≤z) → (j<1 → z≤x j) → |F z-c j|≤1/(2*((1:ℕ):ℝ)) := by
    intro j hj z lo hi; rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · simpa [c] using fit.1 z (hi (by decide))
    · simpa [c] using fit.2 z (lo (by decide))
  simpa [x] using (best.mp good 0 (by decide)).2
