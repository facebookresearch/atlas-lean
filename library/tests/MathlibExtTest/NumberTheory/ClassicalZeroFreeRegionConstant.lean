/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstant

/-! # Boundary cases and consequences for the classical zero-free region constant -/

open MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

-- `R = 0`, where `1 / (R log t)` is `0` by convention, is not admissible.
example : ¬ IsAdmissibleConstant 0 := fun h => lt_irrefl _ h.1

-- The guard `2 ≤ |t|` keeps lower ordinates out of the region, whatever the real part.
example (R σ : ℝ) : ¬ InClassicalZeroFreeRegion R ⟨σ, 1⟩ := by
  rintro ⟨h, -⟩
  norm_num at h

-- The ordinate of the lowest zero is unique.
example {γ γ' : ℝ} (h : IsLowestPositiveZetaZeroOrdinate γ)
    (h' : IsLowestPositiveZetaZeroOrdinate γ') : γ = γ' :=
  le_antisymm (h.2.2 _ h'.2.1 (zero_lt_two.trans_le h'.1))
    (h'.2.2 _ h.2.1 (zero_lt_two.trans_le h.1))

-- The constant is positive: the infimum is not the value `0` that `sInf` takes on the empty set.
example : 0 < classicalZeroFreeRegionConstant := by
  obtain ⟨γ, h, hle⟩ := lowerBound_lowestZero_unconditional_holds
  exact (div_pos two_pos (Real.log_pos (by linarith [h.1]))).trans_le hle

-- `ζ` has no zero with ordinate strictly between `0` and `2`.
example (s : ℂ) (h0 : 0 < s.im) (h2 : s.im < 2) : riemannZeta s ≠ 0 := fun hs => by
  obtain ⟨γ, h, -⟩ := lowerBound_lowestZero_unconditional_holds
  linarith [h.1, h.2.2 s hs h0]
