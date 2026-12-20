/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorQuotientCharts
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Data.ZMod.Basic

/-!
# The original integer extension and its order-two Bockstein

Use ℤ --four→ ℤ --mod 4→ ℤ/4. The scalar 2 annihilator of its final group contains
the residue 2. Its original middle lift is integer 2 and its first primitive is
integer 1. The scalar Bockstein sends this torsion class to the nonzero class of 1
in ℤ/2ℤ. The calculation uses the original integer extension, rather than a row
obtained by applying coefficients to an already split finite row.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace IntegerModFourBocksteinControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.ScalarTorsion

/-- Both original nonfinal objects are the integer additive group. -/
abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- The final object is the actual residue group modulo 4. -/
abbrev Q : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 4)

/-- The original first map is integer multiplication by 4. -/
def inclusion : A ⟶ A := (4 : ℤ) • 𝟙 A

/-- The original last map is the native integer residue projection. -/
def projection : A ⟶ Q := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 4))

/-- The original first and last maps compose to zero. -/
theorem inclusion_projection : inclusion ≫ projection = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change projection.hom ((4 : ℤ) • x) = 0
  rw [map_zsmul]
  exact (by decide : ∀ y : ZMod 4, (4 : ℤ) • y = 0) (projection.hom x)

/-- The original integer extension is the displayed short complex. -/
def row : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk inclusion projection inclusion_projection

/-- Integer multiplication by 4 is injective before passing to residues. -/
instance inclusion_mono : Mono inclusion := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  intro x y h
  change (4 : ℤ) * x = (4 : ℤ) * y at h
  exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) h

/-- Every final residue has an original integer representative. -/
instance projection_epi : Epi projection := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact ZMod.intCast_surjective

/-- Native divisibility by 4 gives exactness of the original integer extension. -/
theorem row_shortExact : row.ShortExact where
  exact := by
    apply row.ab_exact_iff.mpr
    intro x hx
    change (x : ZMod 4) = 0 at hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).1 hx
    refine ⟨y, ?_⟩
    change (4 : ℤ) * y = x
    exact hy.symm
  mono_f := inclusion_mono
  epi_g := projection_epi

/-- Integer doubling is an original middle lift of the final torsion generator. -/
def middlePrimitive : A ⟶ row.X₂ := (2 : ℤ) • 𝟙 A

/-- Its projection is retained as an element of the final scalar 2 annihilator. -/
def torsionPrimitive : A ⟶ annihilatorGroup row.X₃ 2 :=
  AddCommGrpCat.ofHom
    ((projection.hom.comp middlePrimitive.hom).codRestrict _ (by
      intro x
      change (2 : ℤ) • projection.hom ((2 : ℤ) • x) = 0
      rw [map_zsmul]
      exact (by decide : ∀ y : ZMod 4, (2 : ℤ) • ((2 : ℤ) • y) = 0)
        (projection.hom x)))

/-- The identity of the first integer group is the first primitive. -/
def firstPrimitive : A ⟶ row.X₁ := 𝟙 A

/-- The original middle lift projects to the declared annihilator primitive. -/
theorem primitive_projection :
    middlePrimitive ≫ row.g =
      torsionPrimitive ≫ AddCommGrpCat.ofHom (groupScalar row.X₃ 2).hom.ker.subtype := by
  rfl

/-- Scalar 2 of the original doubled lift is exactly the first inclusion of integer 1. -/
theorem primitive_scalar : firstPrimitive ≫ row.f = middlePrimitive ≫ groupScalar row.X₂ 2 := by
  simp [firstPrimitive, row, inclusion, middlePrimitive, groupScalar,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]

/-- The original residue 2 is the torsion primitive obtained from the integer unit. -/
def torsionUnit : annihilatorGroup row.X₃ 2 := torsionPrimitive.hom 1

/-- The first mod-scalar primitive is the class of the original integer unit. -/
def quotientUnit : scalarQuotientGroup row.X₁ 2 := QuotientAddGroup.mk (1 : ℤ)

/-- The original integer unit has nonzero class modulo the scalar 2 image. -/
theorem quotientUnit_nonzero : quotientUnit ≠ 0 := by
  intro h
  change (QuotientAddGroup.mk (1 : ℤ) : ℤ ⧸ (groupScalar A 2).hom.range) = 0 at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨x, hx⟩ := h
  change (2 : ℤ) • x = 1 at hx
  have hc := congrArg (Int.castAddHom (ZMod 2)) hx
  rw [map_zsmul] at hc
  change (2 : ℤ) • (x : ZMod 2) = (1 : ZMod 2) at hc
  rw [(by decide : ∀ y : ZMod 2, (2 : ℤ) • y = 0) (x : ZMod 2)] at hc
  exact (by decide : (0 : ZMod 2) ≠ 1) hc

/-- The scalar Bockstein of the original integer extension sends residue 2 to the unit class. -/
theorem bockstein_unit_value :
    annihilatorBockstein row row_shortExact 2 torsionUnit = quotientUnit := by
  have h := annihilatorBockstein_primitive row row_shortExact 2
    torsionPrimitive middlePrimitive firstPrimitive primitive_projection primitive_scalar
  exact congrArg (fun f : A ⟶ scalarQuotientGroup row.X₁ 2 => f.hom 1) h

/-- The scalar Bockstein is nonzero on the original integer residue 2 class. -/
theorem bockstein_unit_nonzero :
    annihilatorBockstein row row_shortExact 2 torsionUnit ≠ 0 := by
  rw [bockstein_unit_value]
  exact quotientUnit_nonzero

end IntegerModFourBocksteinControls
