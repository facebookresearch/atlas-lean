/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.SampleMrcaDepth
import Mathlib.Tactic.NormNum

/-! # Small splits and sample depths under beta splitting -/

open Biology.Phylogenetics.SampleMrca Finset

-- The critical law puts mass 3/11, not 1/3, on a balanced split of four leaves.
example : splitMass (-1) 4 2 = 3 / 11 := by
  have hi : Ioo 0 4 = ({1, 2, 3} : Finset ℕ) := by decide
  have h3 := Real.Gamma_nat_eq_factorial 2
  norm_num [Nat.factorial] at h3
  norm_num [splitMass, hi, Nat.factorial, Real.Gamma_one, h3]

-- A uniformly drawn pair from three leaves is either split at the root or together
-- on the two-leaf side, one edge below it.
example : depthMass (-1) 2 3 0 = 2 / 3 ∧ depthMass (-1) 2 3 1 = 1 / 3 := by
  have h1 : Ioo 0 1 = (∅ : Finset ℕ) := by decide
  have h2 : Ioo 0 2 = ({1} : Finset ℕ) := by decide
  have h3 : Ioo 0 3 = ({1, 2} : Finset ℕ) := by decide
  norm_num [depthMass, splitMass, h1, h2, h3, Nat.choose, Nat.factorial,
    Real.Gamma_one]
