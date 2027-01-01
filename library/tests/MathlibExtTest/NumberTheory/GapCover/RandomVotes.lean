/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.RandomVotes
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover
open scoped BigOperators

-- Without sieving, the vote is the original weight.
example (w k p n : ℕ) (b : ℕ → ℕ → ℝ) (a : Draw ∅) :
    vote w k b a p n = b p n := by
  simp [vote, avoids, survival]

example {P Q S : Finset ℕ} {w k y p : ℕ} {b : ℕ → ℕ → ℝ} {B T δ : ℝ}
    (H : JointLaw S k y (1 / 100)) (hs : BoxShape P Q w k y)
    (hb : WeightedBox P Q (offsets w k) y B T δ b)
    (hsmall : k ^ 2 * B ≤ 1 / 100 * (survival S ^ k) ^ 2) (hp : p ∈ P) :
    𝔼 a : Draw S, max ((∑ n ∈ Icc 1 y, vote w k b a p n) - 1) 0 ≤ 1 / 50 := by
  exact (expected_row_excess H hs hb hsmall hp).trans_eq (by norm_num)
