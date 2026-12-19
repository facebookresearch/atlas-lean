/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorParityCorrelations

open Filter MathlibExt.NumberTheory.DivisorParityCorrelationsAIMAnalyticNumberTheoryProblem40Wanted
open scoped Topology

-- The same set works, in particular, for the one-point correlation at shift zero.
example : ∃ A : Set ℕ, (∀ p ∈ A, 2 ≤ p) ∧ A.Pairwise Nat.Coprime ∧
    Tendsto (fun X : ℕ => ((∑ n ∈ Finset.Icc 1 X, divisorParity A n : ℤ) : ℝ) / X)
      atTop (𝓝 0) := by
  obtain ⟨A, hp, hc, h⟩ := existsCoprimeSetWithVanishingCorrelations_holds
  refine ⟨A, hp, hc, ?_⟩
  simpa using h 1 (fun _ => 0) (by decide) (fun _ _ _ => Subsingleton.elim ..)
