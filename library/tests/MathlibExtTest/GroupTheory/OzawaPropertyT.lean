/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OzawaPropertyT

/-! Tests for the two directions of Ozawa's characterization. -/

namespace MathlibExtTest.GroupTheory.OzawaPropertyT

open scoped Pointwise
open MathlibExt.GroupTheory.OnPropertyTWanted
open MathlibExt.GroupTheory.OzawaPropertyTWanted.OzawaPropertyT

-- A single involutory generator gives an empty-square certificate at gap two.
example {G : Type*} [Group G] (hFG : Group.FG G) (s : G) (hs : s * s = 1)
    (hgen : Subgroup.closure ({s} : Set G) = ⊤) : KazhdanPropertyT G := by
  classical
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
  apply (ozawa_propertyT_iff_sum_of_squares hFG {s} (by simp [hinv]) (by simpa using hgen)).mpr
  refine ⟨2, by norm_num, ∅, ?_⟩
  let a := MonoidAlgebra.of ℝ G s
  have ha : a * a = 1 := by simp only [a, ← map_mul, hs, map_one]
  have hΔ : OnPropertyT.Laplacian {s} = 1 - a := by
    simp only [OnPropertyT.Laplacian, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, a]
  rw [hΔ, Finset.sum_empty, two_smul, sq]
  simp only [sub_mul, mul_sub, one_mul, mul_one, ha]
  abel

-- For the trivial group the empty set generates; the forward implication must allow Δ = 0.
example : ∃ Λ : ℝ, Λ > 0 ∧ ∃ ξ : Finset (MonoidAlgebra ℝ Unit),
    (0 : MonoidAlgebra ℝ Unit) = ∑ x ∈ ξ, OnPropertyT.groupRingInvolution x * x := by
  have hT : KazhdanPropertyT.{0, 0} Unit := by
    refine ⟨∅, 1, zero_lt_one, ?_⟩
    rintro E _ _ _ ρ ⟨v, hv, _⟩
    exact ⟨v, fun h => by simp [h] at hv, fun g => by rw [Subsingleton.elim g 1, map_one]; rfl⟩
  have h := (ozawa_propertyT_iff_sum_of_squares (inferInstance : Group.FG Unit) ∅ (by simp)
    (by ext g; simp)).mp hT
  simpa [OnPropertyT.Laplacian] using h

end MathlibExtTest.GroupTheory.OzawaPropertyT
