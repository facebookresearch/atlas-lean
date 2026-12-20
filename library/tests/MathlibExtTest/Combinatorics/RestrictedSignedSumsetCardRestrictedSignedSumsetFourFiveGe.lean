/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RestrictedSignedSumsetCardRestrictedSignedSumsetFourFiveGe
import Mathlib.Tactic.NormNum

/-!
# Tests for restricted signed fourfold sumsets of five positive integers

The equality characterization gives cardinality 25 for a dilation by two, while the
lower bound and inverse implication apply to five distinct positive powers of two.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 10.
-/

namespace MathlibExtTest.Combinatorics.RestrictedSignedSumsetCardRestrictedSignedSumsetFourFiveGe

open MetaMathlibExt

example : ((restrictedSignedSumset 4 {2, 6, 10, 14, 18}).card : ℤ) = 25 := by
  have h := card_restrictedSignedSumset_four_five_ge {2, 6, 10, 14, 18}
    (by norm_num) (by norm_num)
  apply h.2.mpr
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  norm_num [scaleFinset, oddProgression, Finset.range_add_one]
  decide

example : ((restrictedSignedSumset 4 {1, 2, 4, 8, 16}).card : ℤ) ≥ 25 := by
  exact (card_restrictedSignedSumset_four_five_ge {1, 2, 4, 8, 16}
    (by norm_num) (by norm_num)).1

example : ((restrictedSignedSumset 4 {1, 2, 4, 8, 16}).card : ℤ) ≠ 25 := by
  intro hc
  obtain ⟨m, hm, hmin, hform⟩ :=
    (card_restrictedSignedSumset_four_five_ge {1, 2, 4, 8, 16}
      (by norm_num) (by norm_num)).2.mp hc
  have hp : 0 < m := by
    norm_num only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hle : m ≤ 1 := hmin 1 (by norm_num)
  have he : m = 1 := by omega
  subst m
  have htwo : (2 : ℤ) ∈ scaleFinset 1 (oddProgression 5) := by
    rw [← hform]
    norm_num
  norm_num [scaleFinset, oddProgression, Finset.range_add_one] at htwo

end MathlibExtTest.Combinatorics.RestrictedSignedSumsetCardRestrictedSignedSumsetFourFiveGe
