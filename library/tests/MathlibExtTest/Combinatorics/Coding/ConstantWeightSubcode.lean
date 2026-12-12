/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ConstantWeightSubcode
import Mathlib.Algebra.Field.ZMod

open Finset MathlibExt.Combinatorics.Coding.ListDecoding

namespace MathlibExtTest.Combinatorics.Coding.ConstantWeightSubcode

private abbrev Word := Fin 4 → ZMod 2
private def C : Finset Word := univ.filter fun x ↦ x 0 = x 1

-- This eight-word code has at most three codewords at distance ≤ 1 from any center.
-- Its weight-two layer has only two words before translation. The theorem forces at
-- least three words after translation, but never the entire six-word sphere.
example : #{u ∈ C | hammingNorm u = 2} = 2 ∧
    ∃ s : Word, let D := (C.image (fun x ↦ x + s)).filter (fun u ↦ hammingNorm u = 2)
      3 ≤ D.card ∧ D.card < 6 ∧ IsListDecodable D 1 3 := by
  constructor
  · decide +kernel
  obtain ⟨s, hsize, hlist⟩ := exists_constantWeight_slice C 2
  refine ⟨s, ?_, ?_, hlist 1 3 ?_⟩
  · have hC : C.card = 8 := by decide +kernel
    rw [hC, ZMod.card] at hsize
    exact Nat.le_of_mul_le_mul_right (show 3 * 16 ≤ _ * 16 from hsize) (by decide)
  · have h (s : Word) : ((C.image (fun x ↦ x + s)).filter fun u ↦ hammingNorm u = 2).card < 6 := by
      revert s
      decide +kernel
    exact h s
  · unfold IsListDecodable
    decide +kernel

-- At relative weight 1/2 the normalized binary entropy is one, hence the sole rate
-- loss for this slice is bounded by log₂(5)/4.
example : ∃ s : Word, let D := (C.image (fun x ↦ x + s)).filter (fun u ↦ hammingNorm u = 2)
    D.Nonempty ∧ 3 / 4 - Real.logb 2 5 / 4 ≤ Real.logb 2 D.card / 4 := by
  have hC : C.Nonempty := ⟨0, by decide⟩
  obtain ⟨s, hD, hr, -⟩ := exists_constantWeight_slice_rate C hC (by decide) (by decide) (w := 2)
    (by decide)
  refine ⟨s, hD, ?_⟩
  have h8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [ZMod.card, show C.card = 8 by decide +kernel, Real.qaryEntropy_two] at hr
  simpa only [Nat.cast_ofNat, h8, show (2 : ℝ) / 4 = 2⁻¹ by norm_num,
    Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne', add_sub_cancel_right,
    show (4 : ℝ) + 1 = 5 by norm_num] using hr

end MathlibExtTest.Combinatorics.Coding.ConstantWeightSubcode
