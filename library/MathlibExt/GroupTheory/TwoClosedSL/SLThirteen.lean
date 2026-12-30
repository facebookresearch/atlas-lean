/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The special linear group in dimension two over the field of thirteen elements

We use the order formula and the commutator calculation for special linear groups. The
explicit inverse in dimension two singles out the central involution. In particular a point
moved by this involution has a stabilizer of odd order.
-/

open Matrix Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "S" => SL(2, ZMod 13)

/-- Primality of thirteen for the field and Sylow instances in this namespace. -/
public scoped instance primeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The group `SL(2, ZMod 13)` has order `2184` by `Matrix.card_SL_field`. -/
public theorem card_sl : Nat.card S = 2184 := by
  rw [Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  rfl

/-- The negative identity is nontrivial in `SL(2, ZMod 13)`. -/
public theorem neg_one_ne : (-1 : S) ≠ 1 := by decide

/-- The negative identity is central in `SL(2, ZMod 13)` by `Commute.neg_one_right`. -/
public theorem neg_one_mem_center : (-1 : S) ∈ center S :=
  mem_center_iff.mpr fun g => (Commute.neg_one_right g).eq

/-- The commutator calculation `Matrix.SL2.commutator_eq_top` rules out solvability of
`SL(2, ZMod 13)`. -/
public theorem not_solvable : ¬Group.IsSolvable S := by
  intro h
  have : Nontrivial S := ⟨-1, 1, neg_one_ne⟩
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial S).ne
    (Matrix.SL2.commutator_eq_top (a := (2 : ZMod 13)) (by decide) (by decide))

/-- Every element of `SL(2, ZMod 13)` whose square is the identity is the identity or its
negative. -/
private theorem eq_one_or_neg_one_of_sq {g : S} (hg : g ^ 2 = 1) : g = 1 ∨ g = -1 := by
  have h : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  rw [SpecialLinearGroup.SL2_inv_expl] at h
  have ha : g 1 1 = g 0 0 := congrArg (fun m : S => m 0 0) h
  have hb : -g 0 1 = g 0 1 := congrArg (fun m : S => m 0 1) h
  have hc : -g 1 0 = g 1 0 := congrArg (fun m : S => m 1 0) h
  have zero : ∀ x : ZMod 13, -x = x → x = 0 := by decide
  have hd : g 0 0 ^ 2 = 1 := by
    simpa only [det_fin_two, ha, zero _ hb, zero _ hc, mul_zero, sub_zero, sq] using g.det_coe
  rcases sq_eq_one_iff.mp hd with e | e
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, zero _ hb, zero _ hc, e]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, zero _ hb, zero _ hc, e]

/-- Every subgroup of even order in `SL(2, ZMod 13)` contains the negative identity, by
Cauchy's theorem `exists_prime_orderOf_dvd_card'` and uniqueness of the involution. -/
public theorem neg_one_mem_of_two_dvd {H : Subgroup S} (hh : 2 ∣ Nat.card H) : (-1 : S) ∈ H := by
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 hh
  have he : (g : S) ^ 2 = 1 := congrArg H.subtype (show g ^ 2 = 1 by
    simpa only [hg] using pow_orderOf_eq_one g)
  rcases eq_one_or_neg_one_of_sq he with h | h
  · have hg' : g = 1 := Subtype.ext h
    simp [hg'] at hg
  · exact h ▸ g.property

end MathlibExt.GroupTheory.TwoClosedSL
