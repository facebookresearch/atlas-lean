/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqOddMemIntegerGroupDeterminantsC4Sq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Tests for odd integer group determinants of `C₄ × C₄`

The ordinary family is tested at 17 and the exceptional branch at −375.
-/

namespace MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqOddMemIntegerGroupDeterminantsC4Sq

open MetaMathlibExt Matrix

example : ∃ m : ℤ, (17 : ℤ) = 16 * m + 1 ∧ m ≠ 0 := by
  have hz : (17 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
    simpa using (c4Sq_integerGroupDeterminants_basic_members 1).1
  rcases odd_mem_integerGroupDeterminants_c4Sq hz (by decide) with ⟨m, hm⟩ | h
  · exact ⟨m, hm, by omega⟩
  · obtain ⟨k, l, m, n, _, _, _, hp, heq⟩ := h
    have hf (t : ℤ) : 8 * t - 3 ≡ 8 * (t % 2) - 3 [ZMOD 16] :=
      ((Int.mod_modEq t 2).symm.mul_left' (c := 8)).sub Int.ModEq.rfl
    have hprod := (((hf k).mul (hf l)).mul (hf m)).mul (hf n)
    rw [← heq] at hprod
    have hpar : (k % 2 + l % 2) % 2 ≠ (m % 2 + n % 2) % 2 := by
      simpa only [Int.ModEq, Int.add_emod, Int.emod_emod] using hp
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;>
      rcases Int.emod_two_eq_zero_or_one l with hl | hl <;>
      rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
    all_goals norm_num [hk, hl, hm, hn] at hpar
    all_goals norm_num [Int.ModEq, hk, hl, hm, hn] at hprod

private def coefficients (p : Fin 4 × Fin 4) : ℤ :=
  ![![-1, 0, 0, 0], ![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]] p.1 p.2

private theorem exceptional_determinant : (circulant coefficients).det = -375 := by
  apply Int.cast_injective (α := ℂ)
  change Int.castRingHom ℂ (circulant coefficients).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant,
    c4Sq_groupDet_eq_prod_circulantDetFour]
  have hf (k : Fin 4) :
      (fun r : Fin 4 => ∑ s : Fin 4,
        Complex.I ^ (k.val * s.val) * (coefficients (r, s) : ℂ)) =
          ![-1, -1, -Complex.I ^ k.val, 0] := by
    funext r
    fin_cases r <;> simp [coefficients, Fin.sum_univ_four]
  change (∏ k : Fin 4, circulantDetFour (fun r : Fin 4 => ∑ s : Fin 4,
    Complex.I ^ (k.val * s.val) * (coefficients (r, s) : ℂ))) = _
  simp only [hf]
  simp only [Fin.prod_univ_four, circulantDetFour_eq]
  norm_num
  ring_nf
  norm_num

example : (-375 : ℤ) ∈ c4SqExceptionalSet := by
  have hz : (-375 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) :=
    ⟨coefficients, exceptional_determinant⟩
  rcases odd_mem_integerGroupDeterminants_c4Sq hz (by decide) with ⟨m, hm⟩ | h
  · omega
  · exact h

end MathlibExtTest.Algebra.IntegerGroupDeterminantsC4SqOddMemIntegerGroupDeterminantsC4Sq
