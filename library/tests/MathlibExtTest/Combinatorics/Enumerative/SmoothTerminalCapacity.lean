/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SmoothTerminalCapacity

/-! # Capacity at terminal height two

Below height two a nonempty gap consists entirely of ones, so a gap of length `m` holds exactly
`m` cells. This gives the capacity histogram for length five without enumerating the words.
-/

namespace MetaMathlibExt.SmoothTerminalTest

open Finset Polynomial LaurentPolynomial

private noncomputable abbrev s (n : ℕ) := toLaurent (smoothMaxEndCapacityDist n 2)

private lemma two (n : ℕ) (hn : 2 < n) : s n = s (n - 1) + 1 +
    ∑ m ∈ Icc 1 (n - 2 - 1), T (m : ℤ) * s (n - m - 1) := by
  rw [s, smoothMaxEndCapacityDist_recurrence n 2 (by decide) hn]
  rw [(smoothCapacityDist_boundary (n - 1) (by omega)).2.2.1, map_one]
  congr 1
  apply sum_congr rfl; intro m hm
  rw [(smoothPlateauAreaDist_recurrence 2 2 (by decide) (by decide)).2 m (mem_Icc.mp hm).1 |>.1,
    toLaurent_X_pow, invert_T, mul_right_comm, ← T_add]
  congr 2; omega

example : s 5 = 4 + 3 * T 1 + T 2 := by
  have h2 : s 2 = 1 := by rw [s, (smoothCapacityDist_boundary 2 (by decide)).2.1, map_one]
  have h3 := two 3 (by decide)
  have h4 := two 4 (by decide)
  have h5 := two 5 (by decide)
  norm_num [show Icc 1 2 = ({1, 2} : Finset ℕ) by decide, h2] at h3 h4 h5
  linear_combination h5 + h4 + (1 + T 1) * h3

end MetaMathlibExt.SmoothTerminalTest
