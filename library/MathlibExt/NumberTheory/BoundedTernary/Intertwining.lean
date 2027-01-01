/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinearGroupLe
import Mathlib.Tactic.NoncommRing

/-!
# Simultaneous integral intertwiners

Consider two ordered pairs of two by two integral matrices. All four matrices square to
the same nonzero scalar, and the two anticommutators equal a common scalar. When the
square of the latter differs from four times the square of the former and the first
matrices do not sum to zero, we construct a primitive simultaneous intertwiner with
nonzero determinant.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2)

private lemma project_intertwiner {R : Type*} [Ring R] {X X' Z Z' c : R}
    (hc : ∀ z, c * z = z * c) (hz : Z * Z = c) (hz' : Z' * Z' = c)
    (ha : X * Z = -(Z * X)) (ha' : X' * Z' = -(Z' * X')) {T : R}
    (hX : X' * T = T * X) :
    X' * (c * T + Z' * T * Z) = (c * T + Z' * T * Z) * X ∧
    Z' * (c * T + Z' * T * Z) = (c * T + Z' * T * Z) * Z := by
  constructor
  · rw [mul_add, add_mul, ← mul_assoc, ← hc X', mul_assoc, hX, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ha', neg_mul, neg_mul, mul_assoc Z', hX, mul_assoc Z', mul_assoc T, ha]
    noncomm_ring
  · rw [mul_add, add_mul, ← mul_assoc, ← hc Z', ← mul_assoc, ← mul_assoc, hz',
      mul_assoc (Z' * T) Z, hz, ← hc (Z' * T)]
    noncomm_ring

variable {X Y X' Y' T : M₂ ℤ} {n k : ℤ}

private lemma commutator_relations (hx : X * X = n • (1 : M₂ ℤ))
    (hy : Y * Y = n • (1 : M₂ ℤ)) (hk : X * Y + Y * X = k • (1 : M₂ ℤ)) :
    let Z := X * Y - Y * X
    X * Z = -(Z * X) ∧ Z * Z = (k ^ 2 - 4 * n ^ 2) • (1 : M₂ ℤ) := by
  have h (A B : M₂ ℤ) (ha : A * A = n • (1 : M₂ ℤ)) (hb : B * B = n • (1 : M₂ ℤ)) :
      A * B * (B * A) = n ^ 2 • (1 : M₂ ℤ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc A B, hb, Matrix.mul_smul, mul_one,
      Matrix.smul_mul, ha, smul_smul, sq]
  dsimp only
  constructor
  · rw [mul_sub, sub_mul, ← Matrix.mul_assoc, hx, Matrix.smul_mul, one_mul,
      Matrix.mul_assoc Y, hx, Matrix.mul_smul, mul_one]
    noncomm_ring
  calc
    _ = (X * Y + Y * X) * (X * Y + Y * X) -
        2 * (X * Y * (Y * X) + Y * X * (X * Y)) := by noncomm_ring
    _ = _ := by
      rw [hk, h X Y hx hy, h Y X hy hx, Matrix.smul_mul, one_mul, smul_smul, two_mul,
        ← add_smul, ← add_smul, ← sub_smul]
      congr 1
      ring

private lemma det_ne_zero_of_intertwines (ht : T ≠ 0)
    (hx : X' * T = T * X) (hy : Y' * T = T * Y) (hd : (X * Y - Y * X).det ≠ 0) :
    T.det ≠ 0 := by
  let f := Int.castRingHom ℚ
  have hT : f.mapMatrix T ≠ 0 := by
    rw [← _root_.map_zero f.mapMatrix]
    exact (Matrix.map_injective (f := f) Int.cast_injective).ne ht
  intro he
  have hz : (f.mapMatrix T).det = 0 := by rw [← f.map_det, he, _root_.map_zero]
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have line (A B : M₂ ℤ) (hab : B * T = T * A) :
      ∃ r : ℚ, f.mapMatrix A *ᵥ v = r • v := by
    apply Matrix.GeneralLinearGroup.exists_eq_smul_of_mulVec_eq_zero hT hv h
    rw [mulVec_mulVec, ← map_mul, ← hab, map_mul, ← mulVec_mulVec, h, mulVec_zero]
  obtain ⟨r, hr⟩ := line X X' hx
  obtain ⟨s, hs⟩ := line Y Y' hy
  have hc : (f.mapMatrix (X * Y - Y * X)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [map_sub, map_mul, map_mul, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hr, hs, mulVec_smul, mulVec_smul, hr, hs, smul_comm, sub_self]
  rw [← f.map_det] at hc
  exact hd (Int.cast_injective (α := ℚ) (hc.trans (Int.cast_zero.symm)))

private lemma exists_primitive (hx : X' * T = T * X) (hy : Y' * T = T * Y)
    (hd : T.det ≠ 0) :
    ∃ A : M₂ ℤ, A.det ≠ 0 ∧ (∀ p : ℕ, p.Prime → ∃ i j, ¬(p : ℤ) ∣ A i j) ∧
      X' * A = A * X ∧ Y' * A = A * Y := by
  classical
  have hex : ∃ d : ℕ, ∃ A : M₂ ℤ, A.det.natAbs = d ∧ A.det ≠ 0 ∧
      X' * A = A * X ∧ Y' * A = A * Y := ⟨_, T, rfl, hd, hx, hy⟩
  obtain ⟨A, ha, hdA, hX, hY⟩ := Nat.find_spec hex
  refine ⟨A, hdA, ?_, hX, hY⟩
  intro p hp
  by_contra! h
  let B := Matrix.of fun i j => A i j / (p : ℤ)
  have hb : (p : ℤ) • B = A := Matrix.ext fun i j => Int.mul_ediv_cancel' (h i j)
  have hdet : A.det = (p : ℤ) ^ 2 * B.det := by
    rw [← hb, det_smul, Fintype.card_fin]
  have hne : B.det ≠ 0 := fun he => hdA (by rw [hdet, he, mul_zero])
  have hl : B.det.natAbs < Nat.find hex := by
    rw [← ha, hdet, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact lt_mul_of_one_lt_left (Int.natAbs_ne_zero.mpr hne).bot_lt
      (one_lt_pow₀ hp.one_lt (by decide))
  have cancel (U V : M₂ ℤ) (hu : U * A = A * V) : U * B = B * V := by
    apply (IsRegular.of_ne_zero (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).left.matrix
    change (p : ℤ) • (U * B) = (p : ℤ) • (B * V)
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, hb, hu]
  exact Nat.find_min hex hl ⟨B, rfl, hne, cancel _ _ hX, cancel _ _ hY⟩

/-- Suppose two ordered pairs `X,Y` and `X',Y'` of integral two by two matrices
have all four squares equal to `nI`, and both anticommutators equal to `kI`.
If `n ≠ 0`, `k² ≠ 4n²`, and `X' + X ≠ 0`, then there is an integral matrix `T` with
nonzero determinant and no prime dividing all entries such that `X'T = TX` and
`Y'T = TY`. -/
public theorem exists_primitive_intertwiner
    (hx : X * X = n • (1 : M₂ ℤ)) (hy : Y * Y = n • (1 : M₂ ℤ))
    (hk : X * Y + Y * X = k • (1 : M₂ ℤ))
    (hx' : X' * X' = n • (1 : M₂ ℤ)) (hy' : Y' * Y' = n • (1 : M₂ ℤ))
    (hk' : X' * Y' + Y' * X' = k • (1 : M₂ ℤ))
    (hn : n ≠ 0) (hkn : k ^ 2 ≠ 4 * n ^ 2) (hs : X' + X ≠ 0) :
    ∃ T : M₂ ℤ, T.det ≠ 0 ∧ (∀ p : ℕ, p.Prime → ∃ i j, ¬(p : ℤ) ∣ T i j) ∧
      X' * T = T * X ∧ Y' * T = T * Y := by
  let Z := X * Y - Y * X
  let Z' := X' * Y' - Y' * X'
  let c := k ^ 2 - 4 * n ^ 2
  let C := c • (1 : M₂ ℤ)
  have hc : c ≠ 0 := sub_ne_zero.mpr hkn
  have central (U : M₂ ℤ) : C * U = U * C := by
    rw [show C = c • (1 : M₂ ℤ) from rfl, Matrix.smul_mul, one_mul, Matrix.mul_smul,
      mul_one]
  obtain ⟨ha, hz⟩ := commutator_relations hx hy hk
  obtain ⟨ha', hz'⟩ := commutator_relations hx' hy' hk'
  have regular (A : M₂ ℤ) (a : ℤ) (h : A * A = a • (1 : M₂ ℤ)) (h0 : a ≠ 0) :
      A.det ≠ 0 := by
    intro he
    have hm := congrArg Matrix.det h
    rw [det_mul, he, zero_mul, det_smul, det_one, mul_one] at hm
    exact pow_ne_zero _ h0 hm.symm
  have hd : Z.det ≠ 0 := regular Z c hz hc
  have rx := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero (regular X n hx hn)).left
  have rx' := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero (regular X' n hx' hn)).left
  let A := X' + X
  have hA : X' * A = A * X := by
    dsimp [A]
    rw [mul_add, add_mul, hx, hx', add_comm]
  let P := fun U : M₂ ℤ => C * U + Z' * U * Z
  obtain ⟨U, hu, hpu⟩ : ∃ U : M₂ ℤ, X' * U = U * X ∧ P U ≠ 0 := by
    by_cases he : P A = 0
    · refine ⟨A * X, by rw [← mul_assoc, hA], ?_⟩
      have ht : P (A * X) = (C * A + C * A) * X := by
        change C * A + Z' * A * Z = 0 at he
        change X * Z = -(Z * X) at ha
        dsimp only [P]
        rw [← mul_assoc, ← mul_assoc Z', mul_assoc (Z' * A), ha, mul_neg, ← mul_assoc,
          eq_neg_of_add_eq_zero_right he]
        noncomm_ring
      rw [ht, ← zero_mul X, ne_eq, rx.right.eq_iff]
      change c • (1 : M₂ ℤ) * A + c • (1 : M₂ ℤ) * A ≠ 0
      rw [Matrix.smul_mul, one_mul, ← add_smul]
      intro he'
      apply hs
      apply (IsRegular.of_ne_zero (show c + c ≠ 0 by omega)).left.matrix
      change (c + c) • A = (c + c) • (0 : M₂ ℤ)
      rw [he', smul_zero]
    · exact ⟨A, hA, he⟩
  obtain ⟨hX, hZ⟩ := project_intertwiner central hz hz' ha ha' hu
  change X' * P U = P U * X at hX
  change Z' * P U = P U * Z at hZ
  have hY : Y' * P U = P U * Y := by
    have hf : (Z' + k • (1 : M₂ ℤ)) * P U = P U * (Z + k • (1 : M₂ ℤ)) := by
      rw [add_mul, mul_add (P U) Z, hZ, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one]
    have h1 : Z + k • (1 : M₂ ℤ) = X * Y + X * Y := by
      dsimp only [Z]
      rw [← hk]
      abel
    have h2 : Z' + k • (1 : M₂ ℤ) = X' * Y' + X' * Y' := by
      dsimp only [Z']
      rw [← hk']
      abel
    rw [h1, h2, add_mul, mul_add (P U) (X * Y), ← Matrix.mul_assoc (P U), ← hX,
      Matrix.mul_assoc, Matrix.mul_assoc X' (P U)] at hf
    apply rx'.left
    apply Matrix.ext
    intro i j
    have hij := congrArg (fun V : M₂ ℤ => V i j) hf
    simp only [Matrix.add_apply] at hij
    change (X' * (Y' * P U)) i j = (X' * (P U * Y)) i j
    omega
  exact exists_primitive hX hY (det_ne_zero_of_intertwines hpu hX hY hd)

end MathlibExt.NumberTheory.BoundedTernary
