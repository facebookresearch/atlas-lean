/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KingPermutationsComplete

/-!
# Tests for `MathlibExt.Combinatorics.Enumerative.KingPermutationsComplete`

Positive nonzero tests for every public theorem promoted from
`WantedExt/Combinatorics/Enumerative/KingPermutationsWanted.lean`, together with genuine negative
boundary tests.
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace KingPermutationsComplete

open MetaMathlibExt

-- Positive test for `permStats_one_fin_three` (nonzero ascent count `2` and lmax `3`).
example :
    permAscentCount (1 : Equiv.Perm (Fin 3)) = 2 ∧
      permLeftToRightMaxCount (1 : Equiv.Perm (Fin 3)) = 3 :=
  ⟨permStats_one_fin_three.1, permStats_one_fin_three.2.2.1⟩

-- Positive test for `permStats_revPerm_fin_three` (nonzero descent count `2` and rmax `3`).
example :
    permDescentCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 2 ∧
      permRightToLeftMaxCount (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 :=
  ⟨permStats_revPerm_fin_three.2.1, permStats_revPerm_fin_three.2.2.2.1⟩

-- Positive test for `four_le_of_containsFlatPOPBelow` on the identity of length 4.
example : 4 ≤ (4 : ℕ) := by
  have h : ContainsFlatPOPBelow (1 : Equiv.Perm (Fin 4)) 0 := by
    refine ⟨OrderEmbedding.ofStrictMono id strictMono_id, fun m hm => ?_⟩
    fin_cases m
    · exact absurd rfl hm
    · decide
    · decide
    · decide
  exact four_le_of_containsFlatPOPBelow h

-- Positive test for `four_le_of_containsFlatPOPAbove` on the reverse permutation of length 4.
example : 4 ≤ (4 : ℕ) := by
  have h : ContainsFlatPOPAbove (Fin.revPerm : Equiv.Perm (Fin 4)) 0 := by
    refine ⟨OrderEmbedding.ofStrictMono id strictMono_id, fun m hm => ?_⟩
    fin_cases m
    · exact absurd rfl hm
    · decide
    · decide
    · decide
  exact four_le_of_containsFlatPOPAbove h

-- Positive tests for `constantCoeff_kingFlatPOPBelowGF` (nonzero constant term `1`).
example : PowerSeries.constantCoeff (kingFlatPOPBelowGF 0) = 1 :=
  constantCoeff_kingFlatPOPBelowGF 0

example : PowerSeries.constantCoeff (kingFlatPOPBelowGF 1) = 1 :=
  constantCoeff_kingFlatPOPBelowGF 1

-- Positive tests for `constantCoeff_kingFlatPOPAboveGF` (nonzero constant term `1`).
example : PowerSeries.constantCoeff (kingFlatPOPAboveGF 1) = 1 :=
  constantCoeff_kingFlatPOPAboveGF 1

example : PowerSeries.constantCoeff (kingFlatPOPAboveGF 2) = 1 :=
  constantCoeff_kingFlatPOPAboveGF 2

private theorem coeff_X_pow_mul_eq (k n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => simp
    | succ n => simp [ih]

private theorem coeff_C_mul_X_pow_mul_eq (c : ℤ) (k n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (PowerSeries.C c * (PowerSeries.X ^ k * f)) =
      if k ≤ n then c * PowerSeries.coeff (n - k) f else 0 := by
  rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]; split_ifs <;> ring

private theorem eval_all_ones_kingFlatPOPBelowGF_zero_coeff_four :
    MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
      (PowerSeries.coeff 4 (kingFlatPOPBelowGF 0)) = 2 := by
  set ev : MvPolynomial (Fin 4) ℤ →+* ℤ := MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
  have h := congrArg (PowerSeries.map ev) kingFlatPOPBelowGF_zero_eq
  set f := PowerSeries.map ev (kingFlatPOPBelowGF 0)
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, PowerSeries.map_C,
    PowerSeries.map_X, ev, MvPolynomial.eval_X, map_ofNat] at h
  have h' : -f + PowerSeries.X ^ 2 * f + PowerSeries.X ^ 3 * f +
      PowerSeries.C 2 * (PowerSeries.X ^ 4 * f) + PowerSeries.C 4 * (PowerSeries.X ^ 5 * f) +
      PowerSeries.C 3 * (PowerSeries.X ^ 6 * f) + PowerSeries.X ^ 7 * f =
      -1 - PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C 2 * PowerSeries.X ^ 3 +
      PowerSeries.X ^ 4 := by
    simp only [map_ofNat]
    calc _ = (-1 + 1 * 1 * 1 * PowerSeries.X ^ 2 + 1 * 1 ^ 2 * 1 * PowerSeries.X ^ 3 +
          (1 ^ 2 * 1 ^ 2 * 1 ^ 2 + 1 * 1 ^ 3 * 1 ^ 2) * PowerSeries.X ^ 4 +
          (1 ^ 2 * 1 ^ 3 * 1 ^ 2 + 2 * 1 ^ 2 * 1 ^ 3 * 1 ^ 3 + 1 * 1 ^ 4 * 1 ^ 3) *
            PowerSeries.X ^ 5 +
          (2 * 1 ^ 2 * 1 ^ 4 * 1 ^ 3 + 1 ^ 2 * 1 ^ 4 * 1 ^ 4) * PowerSeries.X ^ 6 +
          1 ^ 2 * 1 ^ 5 * 1 ^ 4 * PowerSeries.X ^ 7) * f := by ring
      _ = _ := h
      _ = _ := by ring
  have h0 : PowerSeries.coeff 0 f = 1 := by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_kingFlatPOPBelowGF, map_one]
  have h1 : PowerSeries.coeff 1 f = 1 := by
    have c1 := congrArg (PowerSeries.coeff 1) h'
    simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul_X_pow] at c1
    norm_num at c1
    omega
  have h2 : PowerSeries.coeff 2 f = 0 := by
    have c2 := congrArg (PowerSeries.coeff 2) h'
    simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul_X_pow] at c2
    norm_num [h0] at c2
    omega
  have h3 : PowerSeries.coeff 3 f = 0 := by
    have c3 := congrArg (PowerSeries.coeff 3) h'
    simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul_X_pow] at c3
    norm_num [h0, h1] at c3
    omega
  have c4 := congrArg (PowerSeries.coeff 4) h'
  simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
    PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul_X_pow] at c4
  norm_num [h0, h1, h2] at c4
  change PowerSeries.coeff 4 f = 2
  omega

private theorem eval_all_ones_kingFlatPOPBelowGF_one_coeff_four :
    MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
      (PowerSeries.coeff 4 (kingFlatPOPBelowGF 1)) = 1 := by
  set ev : MvPolynomial (Fin 4) ℤ →+* ℤ := MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
  have h := congrArg (PowerSeries.map ev) kingFlatPOPBelowGF_one_eq
  set f := PowerSeries.map ev (kingFlatPOPBelowGF 1)
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, PowerSeries.map_C,
    PowerSeries.map_X, ev, MvPolynomial.eval_X] at h
  have h' : -f + PowerSeries.C 2 * (PowerSeries.X ^ 2 * f) + PowerSeries.X ^ 3 * f +
      PowerSeries.C 2 * (PowerSeries.X ^ 4 * f) + PowerSeries.C 3 * (PowerSeries.X ^ 5 * f) +
      PowerSeries.X ^ 6 * f =
      -1 - PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 +
      PowerSeries.C 3 * PowerSeries.X ^ 3 + PowerSeries.C 2 * PowerSeries.X ^ 4 +
      PowerSeries.C 2 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 := by
    simp only [map_ofNat]
    calc _ = (-1 + (1 * 1 * 1 + 1 * 1 * 1 * 1) * PowerSeries.X ^ 2 +
          1 ^ 2 * 1 * 1 * 1 * PowerSeries.X ^ 3 +
          (1 ^ 2 * 1 ^ 2 * 1 * 1 + 1 ^ 3 * 1 * 1 ^ 2 * 1 - 1 ^ 2 * 1 ^ 2 * 1 ^ 2 * 1 +
            1 ^ 2 * 1 ^ 2 * 1 * 1 ^ 2) * PowerSeries.X ^ 4 +
          (1 ^ 3 * 1 ^ 2 * 1 ^ 2 * 1 + 1 ^ 2 * 1 ^ 3 * 1 * 1 ^ 2 +
            1 ^ 3 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2) * PowerSeries.X ^ 5 +
          1 ^ 3 * 1 ^ 3 * 1 ^ 2 * 1 ^ 2 * PowerSeries.X ^ 6) * f := by ring
      _ = _ := h
      _ = _ := by ring
  have h0 : PowerSeries.coeff 0 f = 1 := by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_kingFlatPOPBelowGF, map_one]
  have h1 : PowerSeries.coeff 1 f = 1 := by
    have c1 := congrArg (PowerSeries.coeff 1) h'
    simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul_X_pow] at c1
    norm_num at c1
    omega
  have h2 : PowerSeries.coeff 2 f = 0 := by
    have c2 := congrArg (PowerSeries.coeff 2) h'
    simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul_X_pow] at c2
    norm_num [h0] at c2
    omega
  have h3 : PowerSeries.coeff 3 f = 0 := by
    have c3 := congrArg (PowerSeries.coeff 3) h'
    simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul_X_pow] at c3
    norm_num [h0, h1] at c3
    omega
  have c4 := congrArg (PowerSeries.coeff 4) h'
  simp only [map_add, map_sub, map_neg, coeff_X_pow_mul_eq, coeff_C_mul_X_pow_mul_eq,
    PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_C_mul_X_pow] at c4
  norm_num [h0, h1, h2] at c4
  change PowerSeries.coeff 4 f = 1
  omega

-- Positive nonzero test for `kingFlatPOPBelowGF_zero_eq`: 2 king permutations
-- of length 4 avoid P_1.
example :
    MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
      (PowerSeries.coeff 4 (kingFlatPOPBelowGF 0)) = 2 :=
  eval_all_ones_kingFlatPOPBelowGF_zero_coeff_four

-- Positive nonzero test for `kingFlatPOPBelowGF_one_eq`: 1 king permutation of length 4 avoids P_2.
example :
    MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
      (PowerSeries.coeff 4 (kingFlatPOPBelowGF 1)) = 1 :=
  eval_all_ones_kingFlatPOPBelowGF_one_coeff_four

-- Positive nonzero test for `kingFlatPOPAboveGF_one_eq_rename`: 1 length-4 king perm avoids Q_2.
example :
    MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
      (PowerSeries.coeff 4 (kingFlatPOPAboveGF 1)) = 1 := by
  have h := congrArg (PowerSeries.coeff 4) kingFlatPOPAboveGF_one_eq_rename
  rw [PowerSeries.coeff_map] at h
  rw [h, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_rename]
  exact eval_all_ones_kingFlatPOPBelowGF_one_coeff_four

-- Positive nonzero test for `kingFlatPOPAboveGF_two_eq_rename`: 1 length-4 king perm avoids Q_3.
example :
    MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
      (PowerSeries.coeff 4 (kingFlatPOPAboveGF 2)) = 1 := by
  have h := congrArg (PowerSeries.coeff 4) kingFlatPOPAboveGF_two_eq_rename
  rw [PowerSeries.coeff_map] at h
  rw [h, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_rename]
  exact eval_all_ones_kingFlatPOPBelowGF_one_coeff_four

-- Genuine negative boundary test 1: `kingFlatPOPBelowGF 0` does NOT equal `kingFlatPOPBelowGF 1`
-- (at length 4, `3142` avoids P_1 but contains P_2, so the total counts are 2 ≠ 1).
example : kingFlatPOPBelowGF 0 ≠ kingFlatPOPBelowGF 1 := by
  intro h
  have h4 := congrArg (fun f => MvPolynomial.eval (fun _ : Fin 4 => (1 : ℤ))
    (PowerSeries.coeff 4 f)) h
  rw [eval_all_ones_kingFlatPOPBelowGF_zero_coeff_four,
    eval_all_ones_kingFlatPOPBelowGF_one_coeff_four] at h4
  omega

-- Genuine negative boundary test 2: no permutation of length 3 can contain a length-4 flat POP.
example : ¬ ContainsFlatPOPBelow (1 : Equiv.Perm (Fin 3)) 0 := fun h => by
  have := four_le_of_containsFlatPOPBelow h
  omega

end KingPermutationsComplete

end MathlibExtTest.Combinatorics.Enumerative
