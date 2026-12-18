/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PositiveDensityLcmTriple

open MathlibExt.NumberTheory.LcmTripleDenseSetErdosProblem487Wanted

-- Check the witness gives three distinct members, not just a comparable pair.
example {A : Set ℕ} (h : A.HasPosDensity) : ∃ a ∈ A, ∃ b ∈ A,
    a ≠ b ∧ a.lcm b ∈ A ∧ a.lcm b ≠ a ∧ a.lcm b ≠ b := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, he⟩ := positiveDensityHasLcmTriple_holds A h
  exact ⟨a, ha, b, hb, hab, he ▸ hc, he ▸ hac.symm, he ▸ hbc.symm⟩
