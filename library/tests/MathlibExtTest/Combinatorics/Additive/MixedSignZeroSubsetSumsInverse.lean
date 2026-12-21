/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.MixedSignZeroSubsetSumsInverse

/-! # Tests for the mixed-sign inverse theorem with zero -/

namespace MathlibExtTest.MixedSignZeroSubsetSumsInverse

open MetaMathlibExt Finset
open scoped Pointwise

-- At size three the second copy of zero forces the two gaps to be equal.
example : boundedSubsetSums 1 1 ({-2, 0, 2} : Finset ℤ) = {-2, 0, 2} := by decide
example : boundedSubsetSums 1 1 ({-1, 0, 2} : Finset ℤ) = {-1, 0, 1, 2} := by decide

-- Equal outer gaps at size four do not suffice. The missing middle-gap equality costs one sum.
example : boundedSubsetSums 2 1 ({-2, 0, 3, 5} : Finset ℤ) = {-2, 1, 3, 5, 6, 8} := by decide
example : mixedSignZeroSubsetSumBound 1 2 2 1 = 5 := by decide

-- The converse applies to nontrivial dilations, including the untruncated upper end β = 0.
example (d : ℤ) (hd : 0 < d) (A : Finset ℤ) (zero : 0 ∈ A)
    (neg : (A.filter (· < 0)).card = 1) (pos : (A.filter (0 < ·)).card = 2)
    (eqn : A = d • Icc (-1) (2 : ℤ)) :
    ((boundedSubsetSums 2 0 A).card : ℤ) = mixedSignZeroSubsetSumBound 1 2 2 0 :=
  (boundedSubsetSums_inverse_mixedSign_zero A 1 2 2 0 zero neg pos (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mpr ⟨d, hd, eqn⟩

example (A : Finset ℤ) (zero : 0 ∈ A) (neg : (A.filter (· < 0)).card = 1)
    (pos : (A.filter (0 < ·)).card = 2) (size : (boundedSubsetSums 2 1 A).card = 5) :
    ∃ d : ℤ, 0 < d ∧ A = d • Icc (-1) (2 : ℤ) := by
  apply (boundedSubsetSums_inverse_mixedSign_zero A 1 2 2 1 zero neg pos (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).mp
  rw [size]; decide

-- The lower cutoff cannot be raised to k−1 in the inverse theorem: these three elements
-- attain the bound at (2,0), even though no positive dilation of {-1,0,1} has this shape.
example : (boundedSubsetSums 2 0 ({-1, 0, 2} : Finset ℤ)).card = 3 ∧
    mixedSignZeroSubsetSumBound 1 1 2 0 = 3 ∧
    ¬ ∃ d : ℤ, 0 < d ∧ ({-1, 0, 2} : Finset ℤ) = d • Icc (-1) (1 : ℤ) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨d, hd, eqn⟩
  have contains (x : ℤ) (hx : x ∈ ({-1, 0, 2} : Finset ℤ)) :
      ∃ i : ℤ, i ∈ Icc (-1) 1 ∧ d * i = x := by
    rwa [eqn, smul_finset_def, mem_image] at hx
  obtain ⟨i, hi, one⟩ := contains (-1) (by decide)
  obtain ⟨j, hj, two⟩ := contains 2 (by decide)
  rw [mem_Icc] at hi hj
  have ic : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases ic with rfl | rfl | rfl <;> simp_all

end MathlibExtTest.MixedSignZeroSubsetSumsInverse
