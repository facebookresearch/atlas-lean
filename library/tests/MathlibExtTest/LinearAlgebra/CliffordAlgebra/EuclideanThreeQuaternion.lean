/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.EuclideanThreeQuaternion

/-! Tests of the center, the orientation signs and the reversion norm in dimension three. -/

noncomputable section
open CliffordAlgebra

private abbrev Q := QuadraticMap.weightedSumSquares ℝ (1 : Fin 3 → ℝ)
private abbrev A := CliffordAlgebra Q
private abbrev e (i : Fin 3) := ι Q (Pi.single i 1)
private abbrev w := e 0 * e 1 * e 2

-- The only central square roots of -1 are the two orientations of the unit volume element.
example (x : Subalgebra.center ℝ A) : x ^ 2 = -1 ↔ x.val = w ∨ x.val = -w := by
  obtain ⟨-, -, -, -, -, -, hw, ⟨Z, hZ⟩, -⟩ := euclideanThree_even_quaternion
  have hI : (Z Complex.I).val = w := by simpa using hZ Complex.I
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := Z.surjective x
    have hz : z ^ 2 = Complex.I ^ 2 := by
      apply Z.injective; simpa [Complex.I_sq, map_pow] using hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
    · exact Or.inl (h ▸ hI)
    · right; rw [h, map_neg]; exact congrArg Neg.neg hI
  · rintro (hx | hx) <;> apply Subtype.ext <;>
      simpa only [Subalgebra.coe_pow, Subalgebra.coe_neg, Subalgebra.coe_one, hx, neg_sq] using hw

-- A nonunit-length even element checks both the sign of the e₂e₃ coordinate and the scale
-- of the scalar product with its reverse.
example : let b := e 1 * e 2
          let x := (1 : A) + (2 : ℝ) • b
          reverse x = 1 - (2 : ℝ) • b ∧ x * reverse x = algebraMap ℝ A 5 := by
  intro b x
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, H, hi, -, -, hr⟩ :=
    euclideanThree_even_quaternion
  let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let q := (1 : Quaternion ℝ) - (2 : ℝ) • i
  have hi' : (H i).val = -b := hi
  have he : (H q).val = x := by
    simp only [q, map_sub, map_one, map_smul, Subalgebra.coe_sub, Subalgebra.coe_one,
      Subalgebra.coe_smul, hi', smul_neg, sub_neg_eq_add, x]
  have hq : star q = 1 + (2 : ℝ) • i := by ext <;> norm_num [q, i]
  have hc : (H (star q)).val = 1 - (2 : ℝ) • b := by
    simp only [hq, map_add, map_one, map_smul, Subalgebra.coe_add, Subalgebra.coe_one,
      Subalgebra.coe_smul, hi', smul_neg, sub_eq_add_neg]
  have hn : ‖q‖ ^ 2 = 5 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; norm_num [q, i]
  exact ⟨he ▸ (hr q).1.trans hc, he ▸ hn ▸ (hr q).2⟩
