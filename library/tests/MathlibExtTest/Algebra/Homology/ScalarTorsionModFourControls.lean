/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorQuotientCharts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# The nonsplit Mod 4 row and its nonzero scalar Bockstein

Use the additive maps ℤ/2 --two→ ℤ/4 --mod2→ ℤ/2. This row is short exact
and nonsplit. For scalar 2, the final annihilator is all ℤ/2 and the first scalar
quotient is ℤ/2. The original identity of the middle group lifts the final unit,
and its scalar image is the inclusion of the first unit. The native Bockstein
therefore sends the annihilator unit to the nonzero quotient unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ScalarTorsionModFourControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.ScalarTorsion

/-- The first and final groups are ℤ/2. -/
abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

/-- The middle group is ℤ/4. -/
abbrev B : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 4)

/-- Inclusion into the even residue subgroup is the additive two map. -/
def inclusion : A ⟶ B := AddCommGrpCat.ofHom
  { toFun := fun x => 2 * (x.val : ZMod 4)
    map_zero' := by decide
    map_add' := by decide }

/-- The quotient is the native residue reduction ring homomorphism. -/
def projection : B ⟶ A :=
  AddCommGrpCat.ofHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- The displayed maps compose to zero on every residue. -/
theorem inclusion_projection : inclusion ≫ projection = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  exact (by decide : ∀ x : ZMod 2, projection.hom (inclusion.hom x) = 0)

/-- The Mod 4 short complex retains these two native additive maps. -/
def row : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk inclusion projection inclusion_projection

/-- The inclusion is injective. -/
instance inclusion_mono : Mono inclusion := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  exact (by decide : Function.Injective inclusion)

/-- The residue projection is surjective. -/
instance projection_epi : Epi projection := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact (by decide : Function.Surjective projection)

/-- The displayed short complex is exact on its residues. -/
theorem row_exact : row.Exact := by
  apply row.ab_exact_iff.mpr
  exact (by decide : ∀ x : ZMod 4, projection.hom x = 0 →
    ∃ y : ZMod 2, inclusion.hom y = x)

/-- The Mod 4 row is short exact. -/
theorem row_shortExact : row.ShortExact where
  exact := row_exact
  mono_f := inclusion_mono
  epi_g := projection_epi

/-- No actual section of the residue projection can be additive. -/
theorem row_nonsplit : ¬ ∃ t : A ⟶ B, t ≫ projection = 𝟙 A := by
  rintro ⟨t, ht⟩
  have hq := congrArg (fun f : A ⟶ A => f.hom (1 : ZMod 2)) ht
  change projection.hom (t.hom (1 : ZMod 2)) = (1 : ZMod 2) at hq
  have htwo : t.hom (1 : ZMod 2) + t.hom (1 : ZMod 2) = 0 := by
    rw [← map_add]
    exact congrArg t.hom (by decide : (1 : ZMod 2) + 1 = 0) |>.trans (map_zero _)
  exact (by decide : ∀ x : ZMod 4, projection.hom x = 1 → x + x ≠ 0)
    (t.hom (1 : ZMod 2)) hq htwo

/-- The residue unit in ℤ/2 is nonzero. -/
theorem endpoint_one_nonzero : (1 : ZMod 2) ≠ 0 := by decide

/-- Every actual ℤ/2 element is killed by scalar 2. -/
theorem endpoint_two_zero (x : ZMod 2) : (2 : ℤ) • x = 0 := by
  exact (by decide : ∀ x : ZMod 2, (2 : ℤ) • x = 0) x

/-- Project to the endpoint and retain it as a scalar-annihilator element. -/
def torsionPrimitive : B ⟶ annihilatorGroup row.X₃ 2 :=
  AddCommGrpCat.ofHom (projection.hom.codRestrict _ (by
    intro x
    change (2 : ℤ) • projection.hom x = 0
    exact endpoint_two_zero _))

/-- The middle identity is an original lift of the annihilator primitive. -/
def middlePrimitive : B ⟶ row.X₂ := 𝟙 B

/-- The original first primitive is the residue projection. -/
def firstPrimitive : B ⟶ row.X₁ := projection

/-- The annihilator primitive has exactly the projected value. -/
theorem torsionPrimitive_subtype :
    torsionPrimitive ≫ AddCommGrpCat.ofHom (groupScalar row.X₃ 2).hom.ker.subtype =
      middlePrimitive ≫ row.g := by
  rfl

/-- The scalar image of the middle identity is the inclusion of the first primitive. -/
theorem firstPrimitive_scalar :
    firstPrimitive ≫ row.f = middlePrimitive ≫ groupScalar row.X₂ 2 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  exact (by decide : ∀ x : ZMod 4, inclusion.hom (projection.hom x) = (2 : ℤ) • x)

/-- The annihilator unit is the image of the original middle unit. -/
def annihilatorUnit : annihilatorGroup row.X₃ 2 := torsionPrimitive.hom (1 : ZMod 4)

/-- The first quotient unit is the quotient class of the residue unit. -/
def quotientUnit : scalarQuotientGroup row.X₁ 2 := QuotientAddGroup.mk (1 : ZMod 2)

/-- The quotient unit is nonzero because scalar 2 has zero image on the first group. -/
theorem quotientUnit_nonzero : quotientUnit ≠ 0 := by
  intro h
  change (QuotientAddGroup.mk (1 : ZMod 2) :
    (ZMod 2) ⧸ (groupScalar A 2).hom.range) = 0 at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨x, hx⟩ := h
  change (2 : ℤ) • x = (1 : ZMod 2) at hx
  rw [endpoint_two_zero] at hx
  exact endpoint_one_nonzero hx.symm

/-- The native annihilator Bockstein is computed by the original three primitives. -/
theorem bockstein_primitive_square :
    torsionPrimitive ≫ annihilatorBockstein row row_shortExact 2 =
      firstPrimitive ≫ AddCommGrpCat.ofHom
        (QuotientAddGroup.mk' (groupScalar row.X₁ 2).hom.range) := by
  exact annihilatorBockstein_primitive row row_shortExact 2
    torsionPrimitive middlePrimitive firstPrimitive torsionPrimitive_subtype.symm
    firstPrimitive_scalar

/-- The scalar Bockstein sends the annihilator unit to the first quotient unit. -/
theorem bockstein_unit_value :
    (annihilatorBockstein row row_shortExact 2).hom annihilatorUnit = quotientUnit := by
  have h := congrArg (fun f : B ⟶ scalarQuotientGroup row.X₁ 2 =>
    f.hom (1 : ZMod 4)) bockstein_primitive_square
  change (annihilatorBockstein row row_shortExact 2).hom annihilatorUnit =
    QuotientAddGroup.mk (projection.hom (1 : ZMod 4)) at h
  have hp : projection.hom (1 : ZMod 4) = (1 : ZMod 2) := by decide
  rw [hp] at h
  exact h

/-- The Bockstein value is nonzero. -/
theorem bockstein_unit_nonzero :
    (annihilatorBockstein row row_shortExact 2).hom annihilatorUnit ≠ 0 := by
  rw [bockstein_unit_value]
  exact quotientUnit_nonzero

/-- The native scalar Bockstein morphism is nonzero. -/
theorem bockstein_nonzero : annihilatorBockstein row row_shortExact 2 ≠ 0 := by
  intro h
  apply bockstein_unit_nonzero
  rw [h]
  rfl

/-- The map out of middle scalar 2 torsion is zero on its elements. -/
theorem middle_annihilator_map_zero : annihilatorMap 2 projection = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change projection.hom x.val = 0
  have hx : (2 : ℤ) • x.val = 0 := x.property
  exact (by decide : ∀ x : ZMod 4, (2 : ℤ) • x = 0 → projection.hom x = 0) x.val hx

/-- The map into the middle scalar 2 quotient is zero on every representative. -/
theorem middle_quotient_map_zero : scalarQuotientMap 2 inclusion = 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  change (QuotientAddGroup.mk (inclusion.hom x) :
    (ZMod 4) ⧸ (groupScalar B 2).hom.range) = 0
  apply QuotientAddGroup.eq_zero_iff.mpr
  refine ⟨(x.val : ZMod 4), ?_⟩
  exact (by decide : ∀ x : ZMod 2,
    (2 : ℤ) • (x.val : ZMod 4) = inclusion.hom x) x

/-- The middle torsion object has the nonzero element 2, despite its zero last map. -/
theorem middle_annihilator_nonzero : ∃ x : annihilatorGroup B 2, x ≠ 0 := by
  refine ⟨⟨(2 : ZMod 4), by decide⟩, ?_⟩
  intro h
  have hv := congrArg Subtype.val h
  exact (by decide : (2 : ZMod 4) ≠ 0) hv

/-- The middle quotient object has a nonzero unit, despite its zero first map. -/
theorem middle_quotient_nonzero :
    (QuotientAddGroup.mk (1 : ZMod 4) : scalarQuotientGroup B 2) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨x, hx⟩ := h
  change (2 : ℤ) • x = (1 : ZMod 4) at hx
  exact (by decide : ∀ x : ZMod 4, (2 : ℤ) • x ≠ 1) x hx

/-- The scalar-torsion/mod-scalar native sequence for this nonsplit row is exact. -/
example : (snakeInput row row_shortExact 2).composableArrows.Exact :=
  scalar_sequence_exact row row_shortExact 2

end ScalarTorsionModFourControls
