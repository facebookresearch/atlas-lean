/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Signatures.MLDSA.DecompositionProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Reconstruction and uniqueness of the ML-DSA decompositions (tests)

Most tests use the modulus `17` and the radix `4 = 2 * 2`, which gives four buckets. They cover the
two ends of the range in the uniqueness statement, the one residue outside it, and the strictness of
the assumption on the low part. The modulus `5` with radix `4` has a single bucket, so `2 * α < q`
fails there.
-/

namespace Cslib.Crypto.Signatures.MLDSA

-- 7 = 2 * 4 - 1, and 6 = 1 * 4 + 2 is a positive tie.
private lemma decompose_seven : decompose 4 (7 : ZMod 17) = (2, -1) :=
  decompose_eq_of_intCast_eq (γ₂ := 2) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide)

private lemma decompose_six : decompose 4 (6 : ZMod 17) = (1, 2) :=
  decompose_eq_of_intCast_eq (γ₂ := 2) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide)

-- The largest representable number is 14 = 3 * 4 + 2. The smallest is -1, whose least nonnegative
-- representative 16 wraps around.
example : decompose 4 (14 : ZMod 17) = (3, 2) :=
  decompose_eq_of_intCast_eq (γ₂ := 2) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide)

example : decompose 4 (16 : ZMod 17) = (0, -1) :=
  decompose_eq_of_intCast_eq (γ₂ := 2) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide)

-- The remaining residue 15 has no representation in the half-open range. Its low part is -2, so the
-- closed bound on the low part is attained.
example (a b : ℤ) (ha0 : 0 ≤ a) (ha1 : a < 4) (hb : b ∈ Set.Ioc (-2) 2) :
    ((a * 4 + b : ℤ) : ZMod 17) ≠ 15 := by
  obtain ⟨hb0, hb1⟩ := hb
  interval_cases a <;> interval_cases b <;> decide

example : (decompose 4 (15 : ZMod 17)).2 = -2 := by
  rw [decompose_eq_of_parts (hi := 4) (lo := -1)] <;>
    norm_num [Set.mem_Ioc, show (15 : ZMod 17).val = 15 by decide]

-- 8 = 2 * 4 has low part 0, so adding -1, 0 or 1 keeps its high part.
example (s : ZMod 17) (hs : |s.valMinAbs| ≤ 1) : (decompose 4 (8 + s)).1 = 2 := by
  have h : decompose 4 (8 : ZMod 17) = (2, 0) :=
    decompose_eq_of_intCast_eq (γ₂ := 2) rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
  rw [decompose_add_fst_eq (γ₂ := 2) rfl (by decide) (by rw [h]; decide) hs, h]

-- The low part must be strictly below `γ₂ - β`: at 7 it is -1, and 1 = 2 - 1, but adding -1 changes
-- the high part from 2 to 1.
example : |(decompose 4 (7 : ZMod 17)).2| = 2 - 1 ∧ |(-1 : ZMod 17).valMinAbs| ≤ 1 ∧
    (decompose 4 (7 + -1 : ZMod 17)).1 ≠ (decompose 4 (7 : ZMod 17)).1 := by
  rw [show (7 + -1 : ZMod 17) = 6 by decide, decompose_seven, decompose_six]
  decide

-- With modulus 5 and radix 4 there is a single bucket, a case outside `decompose_spec`.
example : ¬ 2 * 4 < 5 ∧ decompose 4 (2 : ZMod 5) = (0, 2) ∧ decompose 4 (4 : ZMod 5) = (0, -1) :=
  ⟨by decide,
    (power2Round_decompose_reconstruction_unique 2 rfl (by decide) 2).2.2.1 0 2 (by decide)
      (by decide) (by decide) (by decide),
    (power2Round_decompose_reconstruction_unique 2 rfl (by decide) 4).2.2.1 0 (-1) (by decide)
      (by decide) (by decide) (by decide)⟩

-- Client use at the modulus of ML-DSA and the radix 2 * 261888, which gives 16 buckets.
example (r s : ZMod 8380417) (β : ℤ) (hr : |(decompose 523776 r).2| < 261888 - β)
    (hs : |s.valMinAbs| ≤ β) :
    (((power2Round 13 r).1 * 8192 + (power2Round 13 r).2 : ℤ) : ZMod 8380417) = r ∧
      (decompose 523776 (r + s)).1 = (decompose 523776 r).1 := by
  have h := power2Round_decompose_reconstruction_unique (α := 523776) 261888 rfl (by decide) r
  exact ⟨by simpa using h.1 13, h.2.2.2 β s hr hs⟩

end Cslib.Crypto.Signatures.MLDSA
