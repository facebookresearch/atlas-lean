/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.DekkerTwoProduct
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Floor

/-! # Kernel-checked examples of Dekker's error-free product -/

namespace Cslib.Algorithms.Lean.FloatingPoint

/-- TWO-PRODUCT over `ℚ` at precision `p`, rounding to nearest with ties to even. -/
abbrev twoProductEven (p : ℕ) (a b : ℚ) : ℚ × ℚ :=
  dekkerTwoProduct (fl p) (veltkampSplit p ((p + 1) / 2)) a b

example : twoProductEven 6 1 1 = (1, 0) := by decide +kernel
example : twoProductEven 6 0 (-5) = (0, 0) := by decide +kernel

-- Zero overlaps no floating-point number.
example {p : ℕ} {x : ℚ} (hx : IsFloat p x) : Nonoverlapping x 0 := by
  obtain ⟨m, e, -, rfl⟩ := hx
  exact Or.inl ⟨m, e, rfl, by simpa using two_zpow_pos (K := ℚ) e⟩

-- The largest six-bit significands, and factors of other signs and scales.
example : twoProductEven 6 63 63 = (3968, 1) := by decide +kernel
example : twoProductEven 6 (-63 / 8) 252 = (-1984, -1 / 2) := by decide +kernel

-- An odd precision, split at `4 = ⌈7 / 2⌉`, and the precision of binary64.
example : twoProductEven 7 73 (-91) = (-6656, 13) := by decide +kernel
example : twoProductEven 53 (2 ^ 53 - 1) (2 ^ 53 - 1) = ((2 ^ 53 - 2) * 2 ^ 53, 1) := by
  decide +kernel

-- The two results have the exact sum `a * b` for all floats of precision 53.
example {a b : ℚ} (ha : IsFloat 53 a) (hb : IsFloat 53 b) :
    a * b = (twoProductEven 53 a b).1 + (twoProductEven 53 a b).2 :=
  (dekkerTwoProduct_spec (by decide) ha hb).2.2.2.1

/-! The product `40 * 42 = 1680` is halfway between the six-bit floats `52 * 32` and `53 * 32`.
Ties to even give `52 * 32`, a multiple of `64`. -/

example : twoProductEven 6 40 42 = (1664, 16) := by decide +kernel

/-- Rounding to nearest at precision 6 with ties to even, except that `1680` is rounded up. -/
def flUp1680 (z : ℚ) : ℚ := if z = 1680 then 1696 else fl 6 z

theorem isNearestRounding_flUp1680 : IsNearestRounding 6 flUp1680 := by
  intro z
  unfold flUp1680
  split_ifs with hz
  · subst hz
    refine ⟨⟨53, 5, by decide, by norm_num⟩, fun f hf => ?_⟩
    have h := abs_fl_sub_le_of_isFloat (by decide) (1680 : ℚ) hf
    rwa [show fl 6 (1680 : ℚ) = 1664 by decide +kernel,
      show |(1664 : ℚ) - 1680| = |1696 - 1680| by decide +kernel] at h
  · exact isNearestRounding_fl (by decide) z

-- With this rule for ties the sum is still exact and the results still do not overlap.
example : dekkerTwoProduct flUp1680 (veltkampSplitWith flUp1680 3) 40 42 = (1696, -16) := by
  decide +kernel

example : Nonoverlapping (1696 : ℚ) (-16) := by
  have h := ((dekkerTwoProduct_spec (a := (40 : ℚ)) (b := 42) (p := 6) (by decide)
    ⟨40, 0, by decide, by norm_num⟩ ⟨42, 0, by decide, by norm_num⟩).2.2.2.2.2.2.2.2.2
    flUp1680 isNearestRounding_flUp1680).2.2
  rwa [show dekkerTwoProduct flUp1680 (veltkampSplitWith flUp1680 ((6 + 1) / 2)) 40 42 =
    (1696, -16) by decide +kernel] at h

-- They are adjacent, though: nonadjacency needs ties to even.
example : ¬ Nonoverlapping (1696 : ℚ) (2 * -16) := by
  -- A multiple of a power of two above `2 ^ k` is divisible by `2 ^ (k + 1)`.
  have hdvd {N n t : ℤ} (k : ℕ) (h : (2 : ℚ) ^ (k : ℤ) < 2 ^ t) (hN : (N : ℚ) = n * 2 ^ t) :
      (2 : ℤ) ^ (k + 1) ∣ N := by
    have ht : (k : ℤ) < t := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp h
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, t = (k + 1 + j : ℕ) := ⟨(t - (k + 1)).toNat, by omega⟩
    refine Dvd.intro_left (n * 2 ^ j) ?_
    rw [zpow_natCast, pow_add] at hN
    have h' : (N : ℚ) = ((n * 2 ^ j * 2 ^ (k + 1) : ℤ) : ℚ) := by
      rw [hN]
      push_cast
      ring
    exact_mod_cast h'.symm
  rintro (⟨n, t, hn, ht⟩ | ⟨n, t, hn, ht⟩)
  · exact absurd (hdvd (N := 1696) 5 (lt_of_eq_of_lt (by norm_num) ht) (by exact_mod_cast hn))
      (by decide)
  · exact absurd (hdvd (N := -32) 10 (lt_trans (by norm_num) ht) (by rw [← hn]; norm_num))
      (by decide)

end Cslib.Algorithms.Lean.FloatingPoint
