/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.MarkovChain.EquilibriumCoarseRate
import Mathlib.Tactic.NormNum

/-! # Checks for source-weighted coarse rates -/

@[expose] public section

open FiniteKinetics

-- The target contains the middle of two unequally weighted source states and one outsider.
example : coarseRate (fun i : ℕ => (i : ℝ) + 1) (fun i j => if i = j then 9 else 0)
    {0, 1} {1, 2} = 6 := by
  rw [coarseRate_diagonal]
  norm_num [Finset.inter_comm]

-- Zero total weight is a genuine case for signed inputs.
example : conditionalWeight (fun i : Bool => if i then 1 else -1) {true, false} true = 0 := by
  norm_num [conditionalWeight]

example (w : ℕ → ℝ) (k : ℕ → Bool → ℝ) (s : Finset ℕ) : coarseRate w k s ∅ = 0 := by
  simp [coarseRate]
