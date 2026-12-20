/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseHashCoverage
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity.AffineHash

-- Every target in the four-element output space has the claimed coverage at the sparsity boundary.
example {n : ℕ} [NeZero n] (x z : Bits n) (hxz : x ≠ z) (y : Bits 2) :
    (3 / 8 : ℚ) ≤ hitProbability eval {x, z} y := by
  classical
  have hc : Fintype.card (Bits 2) = 4 := by simp [Bits, ZMod.card]
  have h := sparse_hitProbability (eval (n := n) (m := 2)) (isPairwiseIndependent_eval _ _)
    {x, z} (by simp [hxz, hc]) y
  norm_num [hxz, hc] at h
  exact h
-- Empty input sets never hit anything.
example {K X Y : Type*} [Fintype K] [DecidableEq Y] (f : K → X → Y) (y : Y) :
    hitProbability f ∅ y = 0 := by simp [hitProbability]

-- Pairwise uniformity at distinct inputs alone is vacuous on a singleton domain.
-- Its one input can miss a fixed target on *all* seeds, even at load one half.
example : let f := fun (_ : Unit) (_ : Unit) ↦ false
    IsPairwiseIndependent f ∧ hitProbability f {()} true = 0 := by
  refine ⟨fun {_ _} h ↦ (h (Subsingleton.elim _ _)).elim, ?_⟩
  simp [hitProbability]
