/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.BlockMass
import Mathlib.Tactic

open MathlibExt.NumberTheory.PrimeClosure Real

-- The bound is uniform over all subfamilies of a shell.
example : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ √Y < (p : ℝ) ∧ (p : ℝ) ≤ Y) →
    exp (-2 * C) ≤ (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) := by
  obtain ⟨C, _, h⟩ := prime_block_mass
  refine ⟨C, fun Y hy S hs => le_trans ?_ (survival_bounds S fun p hp => (hs p hp).1).1⟩
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h Y hy S hs) (by norm_num))
