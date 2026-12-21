/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts

/-! # Tests for the cosine formulas for unrestricted linear and circular compositions -/

namespace MathlibExtTest.CompositionsOddParts

open MetaMathlibExt

-- Of the compositions of 4, exactly the three placements of the part 2 have three parts.
example : compositionCountMod (setMultiplicity Set.univ) 3 0 4 = 3 := by
  rw [compositionCountMod_univ_succ_eq_sum_choose (r := 3) (by decide)]
  decide

-- For modulus four and residue zero, the only composition of 4 counted is 1+1+1+1.
example : compositionCountMod (setMultiplicity Set.univ) 4 0 4 = 1 := by
  rw [compositionCountMod_univ_succ_eq_sum_choose (r := 3) (by decide)]
  decide

-- Modulus one counts all eight ways to cut the three gaps between the four units.
example : compositionCountMod (setMultiplicity Set.univ) 1 0 4 = 8 := by
  rw [compositionCountMod_univ_succ_eq_sum_choose (r := 3) (by decide)]
  decide

-- The only composition of 1 is the one-part composition. This also checks both residues
-- when modulus two gives a counterexample to the formula without its size hypothesis.
example : compositionCountMod (setMultiplicity Set.univ) 3 1 1 = 1 ∧
    compositionCountMod (setMultiplicity Set.univ) 2 0 1 = 0 := by
  constructor <;> rw [compositionCountMod_univ_succ_eq_sum_choose (r := 0) (by decide)] <;> decide

-- Evaluate the single pair of nonzero frequencies; the phase is 5π/3, not π/3 by definition.
example : (compositionCountMod (setMultiplicity Set.univ) 3 0 4 : ℝ) = 3 := by
  rw [compositionCountMod_univ_eq_cos_sum (m := 3) (q := 0) (n := 4)
    (by decide) (Or.inl (by decide)),
    show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide, Finset.sum_singleton]
  rw [show Real.pi * ((1 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) + 1 - 2 * ((0 : ℕ) : ℝ)) /
      ((3 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_two_pi_sub]
  norm_num [Real.cos_pi_div_three]

-- At the odd-modulus size-one boundary the pair of nonzero frequencies must still contribute.
example : (compositionCountMod (setMultiplicity Set.univ) 3 1 1 : ℝ) = 1 := by
  rw [compositionCountMod_univ_eq_cos_sum (m := 3) (q := 1) (n := 1)
    (by decide) (Or.inr ⟨by decide, ⟨1, rfl⟩⟩),
    show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide, Finset.sum_singleton]
  norm_num

-- When m = 2, the midpoint contributes zero for n ≥ 2 and no pair remains.
example : (compositionCountMod (setMultiplicity Set.univ) 2 0 2 : ℝ) = 1 := by
  rw [compositionCountMod_univ_eq_cos_sum (m := 2) (q := 0) (n := 2)
    (by decide) (Or.inl (by decide)),
    show Finset.Icc 1 ((2 - 1) / 2) = ∅ by decide, Finset.sum_empty]
  norm_num

-- Of the three circular cut sets for size two, only the double cut has even size.
example : circularCompositionCountMod (setMultiplicity Set.univ) 2 0 2 = 1 := by
  have hb : compositionCountMod (setMultiplicity Set.univ) 2 1 3 = 2 := by
    rw [compositionCountMod_univ_succ_eq_sum_choose (r := 2) (by decide)]
    decide
  have h := compositionCountMod_univ_eq_circular_pred (m := 2) (q := 1) (n := 3)
    (by decide) (by decide) (by decide)
  norm_num [hb] at h
  omega

-- Either individual cut gives one circular part at size two.
example : circularCompositionCountMod (setMultiplicity Set.univ) 3 1 2 = 2 := by
  have hb : compositionCountMod (setMultiplicity Set.univ) 3 2 3 = 2 := by
    rw [compositionCountMod_univ_succ_eq_sum_choose (r := 2) (by decide)]
    decide
  simpa [hb] using
    (compositionCountMod_univ_eq_circular_pred (m := 3) (q := 2) (n := 3)
      (by decide) (by decide) (by decide)).symm

-- Modulo one all three nonempty cut sets contribute.
example : circularCompositionCountMod (setMultiplicity Set.univ) 1 0 2 = 3 := by
  norm_num [circularCompositionCountMod_univ_one]

-- For size four modulo three, residue two counts the six possible pairs of cuts. The
-- predecessor identity uses linear residue zero, so this also checks the wrapped phase.
example : circularCompositionCountMod (setMultiplicity Set.univ) 3 2 4 = 6 := by
  have hb : compositionCountMod (setMultiplicity Set.univ) 3 0 5 = 6 := by
    rw [compositionCountMod_univ_succ_eq_sum_choose (r := 4) (by decide)]
    decide
  simpa [hb] using
    (compositionCountMod_univ_eq_circular_pred (m := 3) (q := 0) (n := 5)
      (by decide) (by decide) (by decide)).symm

example : (circularCompositionCountMod (setMultiplicity Set.univ) 3 2 4 : ℝ) = 6 := by
  rw [circularCompositionCountMod_univ_eq_cos_sum (m := 3) (q := 2) (n := 4)
    (by decide) (by decide),
    show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide, Finset.sum_singleton]
  norm_num [Real.cos_pi_div_three]

end MathlibExtTest.CompositionsOddParts
