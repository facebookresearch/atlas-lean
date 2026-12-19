/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.EllipticCurveDiscreteLog
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace MathlibExtTest.ComputerScience.EllipticCurveDiscreteLog

open Cslib.Crypto.PublicKey.EllipticCurveDiscreteLog

/-- The prime `5` as a `Fact`, for the field structure on `ZMod 5`. -/
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The elliptic curve `y² = x³ + x + 1` over `F₅`. -/
private def W : WeierstrassCurve (ZMod 5) := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 1, a₆ := 1 }

/-- `W` is elliptic: its discriminant is nonzero. -/
private instance : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by decide : W.Δ ≠ 0)⟩

/-- The affine point `(0, 1)` on `W`. -/
private def P : W.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (x := 0) (y := 1) (by
    rw [WeierstrassCurve.Affine.equation_iff]
    decide)

/-- `(0, 1)` is not the point at infinity. -/
example : P ≠ 0 := by decide

/-- The order of `P` is not one: the modulus in the main theorem is non-degenerate. -/
example : addOrderOf P ≠ 1 := by
  intro hcon
  have h := addOrderOf_nsmul_eq_zero P
  rw [hcon, one_nsmul] at h
  exact absurd h (by decide)

/-- On `W`, the solutions of `Q = [m]P` for `Q = [2]P` form one residue class. -/
example : ∃ k : ℕ, k < addOrderOf P ∧
    ∀ m : ℤ, m • P = (2 : ℤ) • P ↔ m ≡ k [ZMOD addOrderOf P] :=
  exists_lt_addOrderOf_zsmul_eq_iff_modEq W P ((2 : ℤ) • P)
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨2, rfl⟩)

/-- Every solution is congruent to `2` modulo the order of `P`. -/
example (m : ℤ) (hm : m • P = (2 : ℤ) • P) : m ≡ 2 [ZMOD (addOrderOf P : ℤ)] := by
  obtain ⟨k, -, hiff⟩ := exists_lt_addOrderOf_zsmul_eq_iff_modEq W P ((2 : ℤ) • P)
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨2, rfl⟩)
  exact ((hiff m).mp hm).trans ((hiff 2).mp rfl).symm

/-- `2 + n` is also a solution: the reverse direction on a larger representative. -/
example : ((2 : ℤ) + (addOrderOf P : ℤ)) • P = (2 : ℤ) • P := by
  obtain ⟨k, -, hiff⟩ := exists_lt_addOrderOf_zsmul_eq_iff_modEq W P ((2 : ℤ) • P)
    (AddSubgroup.mem_zmultiples_iff.mpr ⟨2, rfl⟩)
  apply (hiff _).mpr
  have h2 : (2 : ℤ) ≡ (k : ℤ) [ZMOD (addOrderOf P : ℤ)] := (hiff 2).mp rfl
  have hn0 : ((addOrderOf P : ℕ) : ℤ) ≡ 0 [ZMOD (addOrderOf P : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  simpa using h2.add hn0

/-- Any two solutions of an ECDLP instance are congruent modulo the order of `P`. -/
example {F : Type*} [Field F] [Finite F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (P Q : W.toAffine.Point) (hQ : Q ∈ AddSubgroup.zmultiples P) (a b : ℤ)
    (ha : a • P = Q) (hb : b • P = Q) : a ≡ b [ZMOD (addOrderOf P : ℤ)] := by
  obtain ⟨k, -, hiff⟩ := exists_lt_addOrderOf_zsmul_eq_iff_modEq W P Q hQ
  exact ((hiff a).mp ha).trans ((hiff b).mp hb).symm

end MathlibExtTest.ComputerScience.EllipticCurveDiscreteLog

end
