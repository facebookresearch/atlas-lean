/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.ScalarTorsionModFourControls
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorTransport

/-!
# Wrong-order integer maps invisible to the scalar 2 sequence

Use the componentwise nonsplit row (ℤ/2)² → (ℤ/4)² → (ℤ/2)². The middle shear
(a,b)↦(a+b,b) and integer-three dilation (a,b)↦(3a,b) extend to original row maps.
Their endpoint maps commute, but the middle routes differ by (2b,0), nonzero at
(0,1). This difference vanishes on the scalar 2 annihilator and in the scalar 2
quotient. Thus all six concrete scalar-sequence component maps agree although
the original row maps do not commute. The scalar Bockstein is still nonzero,
as detected by the first-coordinate map to the rank-one nonsplit row.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ScalarTorsionModFourWrongOrderControls

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open CategoryTheory.ShortComplex.ScalarTorsion

/-- The first and final groups are actual pairs of Mod 2 residues. -/
abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2 × ZMod 2)

/-- The middle group is the pair of Mod 4 residues. -/
abbrev B : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 4 × ZMod 4)

/-- Include both endpoint coordinates into the even residue subgroups. -/
def inclusion : A ⟶ B := AddCommGrpCat.ofHom
  { toFun := fun x => (ScalarTorsionModFourControls.inclusion.hom x.1,
      ScalarTorsionModFourControls.inclusion.hom x.2)
    map_zero' := by decide
    map_add' := by decide }

/-- Reduce both original middle coordinates modulo2. -/
def projection : B ⟶ A := AddCommGrpCat.ofHom
  { toFun := fun x => (ScalarTorsionModFourControls.projection.hom x.1,
      ScalarTorsionModFourControls.projection.hom x.2)
    map_zero' := by decide
    map_add' := by decide }

/-- The displayed componentwise maps form the rank-two short complex. -/
def row : ShortComplex AddCommGrpCat.{0} := ShortComplex.mk inclusion projection (by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  exact (by decide : ∀ x : ZMod 2 × ZMod 2, projection.hom (inclusion.hom x) = 0))

/-- The componentwise even inclusion is injective. -/
instance inclusion_mono : Mono inclusion := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  exact (by decide : Function.Injective inclusion)

/-- The componentwise residue projection is surjective. -/
instance projection_epi : Epi projection := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact (by decide : Function.Surjective projection)

/-- The original rank-two row is short exact on its residue groups. -/
theorem row_shortExact : row.ShortExact where
  exact := by
    apply row.ab_exact_iff.mpr
    exact (by decide : ∀ x : ZMod 4 × ZMod 4, projection.hom x = 0 →
      ∃ y : ZMod 2 × ZMod 2, inclusion.hom y = x)
  mono_f := inclusion_mono
  epi_g := projection_epi

/-- Shear the endpoint pair by adding its second coordinate to its first. -/
def shearA : A ⟶ A := AddCommGrpCat.ofHom
  { toFun := fun x => (x.1 + x.2, x.2)
    map_zero' := by decide
    map_add' := by decide }

/-- Use the same shear on the middle Mod 4 pair. -/
def shearB : B ⟶ B := AddCommGrpCat.ofHom
  { toFun := fun x => (x.1 + x.2, x.2)
    map_zero' := by decide
    map_add' := by decide }

/-- Integer3 dilates the first original middle coordinate and fixes the second. -/
def dilationB : B ⟶ B := AddCommGrpCat.ofHom
  { toFun := fun x => ((3 : ℤ) • x.1, x.2)
    map_zero' := by decide
    map_add' := by decide }

/-- The shear is an original row endomorphism. -/
def shear : row ⟶ row where
  τ₁ := shearA
  τ₂ := shearB
  τ₃ := shearA
  comm₁₂ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact (by decide : ∀ x : ZMod 2 × ZMod 2,
      inclusion.hom (shearA.hom x) = shearB.hom (inclusion.hom x))
  comm₂₃ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact (by decide : ∀ x : ZMod 4 × ZMod 4,
      projection.hom (shearB.hom x) = shearA.hom (projection.hom x))

/-- Integer3 acts as identity on the two endpoint groups, giving a second row map. -/
def dilation : row ⟶ row where
  τ₁ := 𝟙 A
  τ₂ := dilationB
  τ₃ := 𝟙 A
  comm₁₂ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact (by decide : ∀ x : ZMod 2 × ZMod 2,
      inclusion.hom x = dilationB.hom (inclusion.hom x))
  comm₂₃ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    exact (by decide : ∀ x : ZMod 4 × ZMod 4,
      projection.hom (dilationB.hom x) = projection.hom x)

/-- The two first-component routes commute. -/
theorem first_routes_equal : (shear ≫ dilation).τ₁ = (dilation ≫ shear).τ₁ := by
  change shearA ≫ 𝟙 A = 𝟙 A ≫ shearA
  rw [Category.comp_id, Category.id_comp]

/-- The two final-component routes commute. -/
theorem final_routes_equal : (shear ≫ dilation).τ₃ = (dilation ≫ shear).τ₃ := by
  change shearA ≫ 𝟙 A = 𝟙 A ≫ shearA
  rw [Category.comp_id, Category.id_comp]

/-- The original middle routes have the nonzero ordered values (3,1) and (1,1). -/
theorem original_routes_ne : shear ≫ dilation ≠ dilation ≫ shear := by
  intro h
  have hv := congrArg (fun f : row ⟶ row => f.τ₂.hom (0, 1)) h
  change ((3, 1) : ZMod 4 × ZMod 4) = (1, 1) at hv
  exact (by decide : ((3, 1) : ZMod 4 × ZMod 4) ≠ (1, 1)) hv

/-- On every original middle pair the ordered route difference is (2b,0). -/
theorem middle_route_difference (x : ZMod 4 × ZMod 4) :
    dilationB.hom (shearB.hom x) - shearB.hom (dilationB.hom x) =
      ((2 : ℤ) • x.2, 0) := by
  exact (by decide : ∀ x : ZMod 4 × ZMod 4,
    dilationB.hom (shearB.hom x) - shearB.hom (dilationB.hom x) =
      ((2 : ℤ) • x.2, 0)) x

/-- Scalar2 annihilator transport loses the original order difference on the middle group. -/
theorem annihilator_middle_routes_equal :
    annihilatorMap 2 (shearB ≫ dilationB) = annihilatorMap 2 (dilationB ≫ shearB) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change dilationB.hom (shearB.hom x.val) = shearB.hom (dilationB.hom x.val)
  have hx : (2 : ℤ) • x.val = 0 := x.property
  exact (by decide : ∀ x : ZMod 4 × ZMod 4, (2 : ℤ) • x = 0 →
    dilationB.hom (shearB.hom x) = shearB.hom (dilationB.hom x)) x.val hx

/-- Scalar2 quotient transport also loses the original order difference on the middle group. -/
theorem quotient_middle_routes_equal :
    scalarQuotientMap 2 (shearB ≫ dilationB) =
      scalarQuotientMap 2 (dilationB ≫ shearB) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro x
  change (QuotientAddGroup.mk (dilationB.hom (shearB.hom x)) :
    (ZMod 4 × ZMod 4) ⧸ (groupScalar B 2).hom.range) =
      QuotientAddGroup.mk (shearB.hom (dilationB.hom x))
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨(x.2, 0), ?_⟩
  change ((2 : ℤ) • x.2, 0) =
    dilationB.hom (shearB.hom x) - shearB.hom (dilationB.hom x)
  exact (middle_route_difference x).symm

/-- All six annihilator/mod-scalar component maps agree despite noncommuting original rows. -/
theorem scalar_six_component_routes_equal :
    annihilatorMap 2 (shear ≫ dilation).τ₁ = annihilatorMap 2 (dilation ≫ shear).τ₁ ∧
    annihilatorMap 2 (shear ≫ dilation).τ₂ = annihilatorMap 2 (dilation ≫ shear).τ₂ ∧
    annihilatorMap 2 (shear ≫ dilation).τ₃ = annihilatorMap 2 (dilation ≫ shear).τ₃ ∧
    scalarQuotientMap 2 (shear ≫ dilation).τ₁ = scalarQuotientMap 2 (dilation ≫ shear).τ₁ ∧
    scalarQuotientMap 2 (shear ≫ dilation).τ₂ = scalarQuotientMap 2 (dilation ≫ shear).τ₂ ∧
    scalarQuotientMap 2 (shear ≫ dilation).τ₃ = scalarQuotientMap 2 (dilation ≫ shear).τ₃ := by
  exact ⟨congrArg _ first_routes_equal, annihilator_middle_routes_equal,
    congrArg _ final_routes_equal, congrArg _ first_routes_equal,
    quotient_middle_routes_equal, congrArg _ final_routes_equal⟩

/-- First-coordinate projection is an original row map to the rank-one nonsplit row. -/
def firstCoordinate : row ⟶ ScalarTorsionModFourControls.row where
  τ₁ := AddCommGrpCat.ofHom
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
  τ₂ := AddCommGrpCat.ofHom
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
  τ₃ := AddCommGrpCat.ofHom
    { toFun := Prod.fst, map_zero' := rfl, map_add' := fun _ _ => rfl }
  comm₁₂ := rfl
  comm₂₃ := rfl

/-- The first endpoint unit is a scalar 2 annihilator element. -/
def annihilatorUnit : annihilatorGroup row.X₃ 2 :=
  ⟨((1, 0) : ZMod 2 × ZMod 2), by decide⟩

/-- Its first-coordinate image is the rank-one annihilator unit. -/
theorem annihilatorUnit_firstCoordinate :
    annihilatorMap 2 firstCoordinate.τ₃ annihilatorUnit =
      ScalarTorsionModFourControls.annihilatorUnit := by
  apply Subtype.ext
  exact (by decide : (1 : ZMod 2) =
    ScalarTorsionModFourControls.projection.hom (1 : ZMod 4))

/-- The rank-two Bockstein has a nonzero value, detected by the original first coordinate. -/
theorem bockstein_unit_nonzero : annihilatorBockstein row row_shortExact 2 annihilatorUnit ≠ 0 := by
  intro h
  have ht := annihilatorBockstein_zero_value_map 2 row_shortExact
    ScalarTorsionModFourControls.row_shortExact firstCoordinate annihilatorUnit h
  rw [annihilatorUnit_firstCoordinate] at ht
  exact ScalarTorsionModFourControls.bockstein_unit_nonzero ht

/-- Noncommutativity is lost by the scalar sequence even while its Bockstein remains nonzero. -/
example : shear ≫ dilation ≠ dilation ≫ shear ∧
    annihilatorBockstein row row_shortExact 2 annihilatorUnit ≠ 0 :=
  ⟨original_routes_ne, bockstein_unit_nonzero⟩

end ScalarTorsionModFourWrongOrderControls
