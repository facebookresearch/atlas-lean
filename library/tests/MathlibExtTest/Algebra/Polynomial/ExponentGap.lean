/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Polynomial.ExponentGap
import Mathlib.Tactic.NormNum

open ExponentGap Finset

-- With two exponents the only index is 2, and both cutoffs are fractional.
example : cut 1 2 = (1 : ℝ) / 9 ∧ 2 * (1 : ℝ) / 3 ^ 2 < 1 - 0 := by
  obtain ⟨j, hj, _, _, _, hsep, _⟩ := gap {0, 1} 2 1 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have := mem_Icc.mp hj
  have h : j = 2 := by omega
  subst j
  refine ⟨by norm_num [cut], ?_⟩
  simpa using hsep 0 (by decide) 1 (by decide) (by norm_num [cut]) (by norm_num [cut])

-- For maximum 9 the exponent 1 is small at index 2, but blocks index 3.
example : |(0 : ℝ) - 1| ≤ cut 9 2 := by
  obtain ⟨j, hj, hempty, _, _, _, hsmall⟩ := gap {0, 1, 9} 3 9 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have := mem_Icc.mp hj
  rcases show j = 2 ∨ j = 3 by omega with rfl | rfl
  · simpa using hsmall 1 (by decide) 0 (by decide) (by norm_num [cut]) (by norm_num [cut])
  · have h := hempty 1 (by decide)
    norm_num [cut] at h

-- The exponent 3 rules out the shell with index 2 when the maximum is 9.
example : ∀ u ∈ ({0, 3, 9} : Finset ℕ), (u : ℝ) ≤ cut 9 3 ∨ cut 9 2 < u := by
  obtain ⟨j, hj, hempty, _⟩ := gap {0, 3, 9} 3 9 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have := mem_Icc.mp hj
  rcases show j = 2 ∨ j = 3 by omega with rfl | rfl
  · have h := hempty 3 (by decide)
    norm_num [cut] at h
  · exact hempty
