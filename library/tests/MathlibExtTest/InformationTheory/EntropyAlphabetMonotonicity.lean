/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EntropyAlphabetMonotonicity

open Real Set InformationTheory.EntropyAlphabet

-- The binary upper endpoint has zero initial size derivative but strict decrease to size 3.
-- This is not a power-alphabet comparison (2 < 3 < 2²).
example : qaryEntropy 3 (1 / 2) / log 3 < qaryEntropy 2 (1 / 2) / log 2 := by
  have h := strict_compare (q := (2 : ℕ)) (Q := (3 : ℕ)) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc _ = normalized (3 : ℕ) (1 / 2) := (normalized_nat 3 _).symm
       _ < normalized (2 : ℕ) (1 / 2) := h
       _ = _ := normalized_nat 2 _

-- The branch restriction matters. At p=3/4 the size turning point is four, so increasing
-- from binary to ternary instead gives strict growth, followed by strict decay past four.
example : normalized 2 (3 / 4) < normalized 3 (3 / 4) ∧
    normalized 5 (3 / 4) < normalized 4 (3 / 4) := by
  obtain ⟨inc, dec, _, _⟩ := turning_point (p := 3 / 4) (by constructor <;> norm_num)
  norm_num at inc dec
  exact ⟨inc (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num),
    dec (by norm_num) (by norm_num) (by norm_num)⟩

-- For the maximum normalized level the two inverse radii differ: 1/2 and 2/3.
example : branchInverse 2 1 (by norm_num) (by constructor <;> norm_num) = 1 / 2 ∧
    branchInverse 3 1 (by norm_num) (by constructor <;> norm_num) = 2 / 3 := by
  rw [(inverse_endpoints (q := 2) (by norm_num)).2,
    (inverse_endpoints (q := 3) (by norm_num)).2]; norm_num
