/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.PerfectPairing.TorsionQuotient
import Mathlib.Algebra.Field.ZMod

/-! # A pairing with torsion on both sides and its integral value ideal -/

open LinearMap Submodule LinearMap.PairingModTorsion Function

namespace PairingModTorsionTest

private abbrev M := ℤ × ZMod 4
private abbrev T := torsion ℤ M
private abbrev pr := LinearMap.fst ℤ ℤ (ZMod 4)
private def B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ := (lsmul ℤ ℤ).compl₁₂ pr pr
private lemma value (x y : M) : B x y = x.1 * y.1 := rfl
private lemma flip_eq : B.flip = B := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; exact mul_comm y.1 x.1

private lemma memT (x : M) : x ∈ T ↔ x.1 = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    have e : (a : ℤ) * x.1 = 0 := congrArg Prod.fst ha
    exact (mem_nonZeroDivisors_iff_left.mp a.property) _ e
  · intro hx; refine ⟨⟨4, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    change (4 : ℤ) • x = 0
    apply Prod.ext
    · change 4 * x.1 = 0; simp [hx]
    · change (4 : ℤ) • x.2 = 0; rw [zsmul_eq_mul]; change (4 : ZMod 4) * x.2 = 0
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul]

private lemma radical : ker B = T := by
  ext x; rw [memT]
  constructor
  · intro hx; exact (mul_one x.1).symm.trans (LinearMap.congr_fun hx (1, 0))
  · intro hx; apply LinearMap.ext; intro y; change x.1 * y.1 = 0; simp [hx]

-- The integral dual kills exactly the finite direction; it still sees the free coordinate.
private lemma dual_value (f : M →ₗ[ℤ] ℤ) (x : M) : f x = x.1 * f (1, 0) := by
  have hz : f (0, x.2) = 0 := by
    obtain ⟨a, ha⟩ := (memT (0, x.2)).mpr rfl
    apply (mem_nonZeroDivisors_iff_left.mp a.property) _
    change (a : ℤ) • f (0, x.2) = 0
    rw [← map_smul, ← Submonoid.smul_def, ha, map_zero]
  have h : x = x.1 • ((1, 0) : M) + (0, x.2) := by
    apply Prod.ext <;> simp
  calc f x = f (x.1 • (1, 0) + (0, x.2)) := congrArg f h
    _ = _ := by rw [map_add, map_smul, hz, add_zero, zsmul_eq_mul, Int.cast_id]

private lemma onto : Surjective B := by
  intro f; refine ⟨(f (1, 0), 0), ?_⟩; apply LinearMap.ext; intro x
  exact (mul_comm _ _).trans (dual_value f x).symm

private lemma perfect : (induced B).IsPerfPair :=
  (isPerfPair_iff B).mpr ⟨⟨radical, onto⟩, flip_eq ▸ ⟨radical, onto⟩⟩

private lemma cyclic : ℤ ∙ T.mkQ (1, (2 : ZMod 4)) = ⊤ := by
  apply (span_singleton_eq_top_iff ℤ _).mpr; intro z
  obtain ⟨x, rfl⟩ := T.mkQ_surjective z
  refine ⟨x.1, ?_⟩; rw [← map_smul]
  apply (Submodule.Quotient.eq _).mpr
  exact (memT _).mpr (by simp [zsmul_eq_mul])

-- Adding torsion to either representative does not change the value ideal. For (-1,1)
-- the chosen complementary generator gives -1, not +1, but still detects a direct summand.
example : (induced B).IsPerfPair ∧
    (∃ K : Submodule ℤ M, IsCompl (ℤ ∙ ((-1, 1) : M)) K) ∧
    B (-1, 1) (1, 2) = -1 ∧ range (B (6, 3)) = Ideal.span ({6} : Set ℤ) := by
  have h := (summand_iff_pair_isUnit B (flip_eq ▸ onto) (-1, 1) (1, 2) cyclic).mpr
    (by rw [value]; change IsUnit ((-1 : ℤ) * 1); simp)
  exact ⟨perfect, h.2, by decide, range_of_cyclic_quotient B (6, 3) (1, 2) cyclic⟩

-- (2,1) has infinite order, but its values are even and its cyclic subgroup does not split.
example : Injective (fun k : ℤ => k • ((2, 1) : M)) ∧
    ¬∃ K : Submodule ℤ M, IsCompl (ℤ ∙ ((2, 1) : M)) K := by
  have hi : Injective (fun k : ℤ => k • ((2, 1) : M)) := by
    intro a b e; have h : a * 2 = b * 2 := congrArg Prod.fst e; omega
  refine ⟨hi, fun hk => ?_⟩
  obtain ⟨y, h | h⟩ := (integral_summand_iff B perfect (2, 1)).mp ⟨hi, hk⟩
  · change 2 * y.1 = 1 at h; omega
  · change 2 * y.1 = -1 at h; omega

-- Multiplying this pairing by two preserves its radical but destroys perfectness on the quotients.
example : ker ((2 : ℤ) • B) = T ∧ ¬(induced ((2 : ℤ) • B)).IsPerfPair := by
  constructor
  · rw [← radical]; ext x; constructor
    · intro h; apply LinearMap.ext; intro y
      have e : 2 * (B x y) = 0 := LinearMap.congr_fun h y
      exact (mul_eq_zero.mp e).resolve_left (by decide)
    · intro h; apply LinearMap.ext; intro y; change 2 * B x y = 0
      rw [show B x = 0 from h]; simp
  · intro h
    obtain ⟨x, hx⟩ := ((isPerfPair_iff _).mp h).1.2 pr
    have e : 2 * B x (1, 0) = 1 := LinearMap.congr_fun hx (1, 0)
    omega

-- A primitive vector need not have a unit coordinate: -2+3=1 supplies an explicit partner.
example :
    let p := LinearMap.fst ℤ ℤ ℤ
    let q := LinearMap.snd ℤ ℤ ℤ
    let D := (lsmul ℤ ℤ).compl₁₂ p p + (lsmul ℤ ℤ).compl₁₂ q q
    IsCompl (ℤ ∙ ((2, 3) : ℤ × ℤ)) (ker (D.flip (-1, 1))) ∧
      ¬IsUnit (2 : ℤ) ∧ ¬IsUnit (3 : ℤ) := by
  intro p q D
  refine ⟨(complement_of_pair_eq_one D (x := (2, 3)) (y := (-1, 1)) ?_).2, ?_, ?_⟩
  · change (2 : ℤ) * (-1) + 3 * 1 = 1; decide
  · rw [Int.isUnit_iff]; decide
  · rw [Int.isUnit_iff]; decide

private instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Over the field of five elements the nonzero scalar 2 has a normalized partner. The
-- corresponding assertion for nonzero elements over Z/4 fails even for multiplication.
example : (∃ y : ZMod 5, (2 : ZMod 5) * y = 1) ∧
    (2 : ZMod 4) ≠ 0 ∧ ¬∃ y : ZMod 4, (2 : ZMod 4) * y = 1 := by
  let P : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 := lsmul (ZMod 5) (ZMod 5)
  have hi : Injective P := fun x y h => by simpa [P] using LinearMap.congr_fun h 1
  have hn := (field_exists_pair_eq_one_iff (F := ZMod 5) (V := ZMod 5) (W := ZMod 5)
    P hi (2 : ZMod 5)).mpr (by decide : (2 : ZMod 5) ≠ 0)
  exact ⟨hn, by decide, by decide⟩

end PairingModTorsionTest
