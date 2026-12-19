/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransferDefect
public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionCriterion
public import MathlibExt.CategoryTheory.Abelian.Ext.AllDegreeLocalTargetUnitReflection
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero higher lift defect for integer-to-F₂ scalar extension

The integer sequence ZMod2 → ZMod4 → ZMod2 is nonsplit. Its extension
class cannot lift from F₂ modules because the extended source has an
actual vector-space basis and is projective. The original returned
object is nonprojective, and scalar extension cannot preserve finite limits.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

namespace F2UnitTransferDefect

abbrev S := ZMod 2
abbrev C := ModuleCat.{0} ℤ
abbrev D := ModuleCat.{0} S

private instance instPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev F : C ⥤ D := ModuleCat.extendScalars (algebraMap ℤ S)
abbrev G : D ⥤ C := ModuleCat.restrictScalars (algebraMap ℤ S)

def adjunction : F ⊣ G := ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ S)
abbrev η := adjunction.unit
abbrev M : D := ModuleCat.of S S
abbrev X : C := G.obj M
abbrev P : C := ModuleCat.of ℤ (ZMod 4)

private instance instFAdditive : F.Additive := by dsimp [F]; infer_instance
private instance instGAdditive : G.Additive := by dsimp [G]; infer_instance
private instance instFColimits : PreservesFiniteColimits F := by dsimp [F]; infer_instance
private instance instGLimits : PreservesFiniteLimits G := by dsimp [G]; infer_instance
private instance instGColimits : PreservesFiniteColimits G := by dsimp [G]; infer_instance

/-- The original inclusion sends the nonzero residue to the element of order two. -/
def inclusionAdd : X →+ P where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by simp
  map_add' := by decide

/-- The original quotient is reduction from four residues to two. -/
def projectionAdd : P →+ X :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- The actual integer-module inclusion uses its original scalar structures. -/
def inclusion : X ⟶ P :=
  ModuleCat.ofHom (show X →ₗ[ℤ] P from
    { toFun := inclusionAdd
      map_add' := inclusionAdd.map_add
      map_smul' := by
        intro n x
        simpa only [Int.cast_smul_eq_zsmul] using map_zsmul inclusionAdd n x })

/-- The actual integer-module projection uses the same original carrier map. -/
def projection : P ⟶ X :=
  ModuleCat.ofHom (show P →ₗ[ℤ] X from
    { toFun := projectionAdd
      map_add' := projectionAdd.map_add
      map_smul' := by
        intro n x
        simpa only [Int.cast_smul_eq_zsmul] using map_zsmul projectionAdd n x })

/-- The original integer short complex has the two finite carrier maps. -/
def sequence : ShortComplex C :=
  ShortComplex.mk inclusion projection (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change projectionAdd (inclusionAdd x) = 0
    exact (by decide : ∀ x : X, projectionAdd (inclusionAdd x) = 0) x)

/-- The actual finite carrier sequence is short exact. -/
lemma sequence_shortExact : sequence.ShortExact := by
  have hi : Mono inclusion := (ModuleCat.mono_iff_injective inclusion).2 (by
    change Function.Injective inclusionAdd
    decide)
  have hp : Epi projection := (ModuleCat.epi_iff_surjective projection).2 (by
    change Function.Surjective projectionAdd
    decide)
  apply ShortComplex.ShortExact.mk' (S := sequence) _ hi hp
  apply (ShortComplex.moduleCat_exact_iff sequence).2
  change ∀ y : P, projectionAdd y = 0 → ∃ x : X, inclusionAdd x = y
  decide

/-- No integer-linear section can lift the odd residue to an element killed by two. -/
lemma projection_no_section : ¬ ∃ s : X ⟶ P, s ≫ projection = 𝟙 X := by
  rintro ⟨s, hs⟩
  have h2 : (2 : ℤ) • (1 : X) = 0 := by decide
  have ht : (2 : ℤ) • s.hom (1 : X) = 0 := by
    rw [← s.hom.map_smul, h2, map_zero]
  have ho : projectionAdd (s.hom (1 : X)) = 1 := by
    exact congrArg (fun f : X ⟶ X => f.hom (1 : X)) hs
  exact (by decide : ∀ y : P, (2 : ℤ) • y = 0 → projectionAdd y ≠ (1 : X))
    (s.hom (1 : X)) ht ho

/-- The native degree-one class is the class of the original nonsplit sequence. -/
def originalClass : Ext.{0} X X 1 := sequence_shortExact.extClass

/-- The original integer extension class is nonzero. -/
lemma originalClass_ne_zero : originalClass ≠ 0 := by
  intro h
  exact projection_no_section
    ((sequence_shortExact.extClass_eq_zero_iff_exists_section).1 h)

private instance instProjectiveExtendedSource : Projective (F.obj X) :=
  ModuleCat.projective_of_free (R := S) (M := F.obj X)
    (Basis.ofVectorSpace S (F.obj X))

/-- The actual extended source is projective because its field-module basis exists. -/
lemma extended_source_projective : Projective (F.obj X) := inferInstance

/-- Every degree-one source class is zero, with no assumed image-projectivity hypothesis. -/
lemma degree_one_source_zero (a : Ext.{0} (F.obj X) M 1) : a = 0 :=
  eq_zero_of_projective a

/-- The original class gives a nonzero quotient obstruction to a transfer lift. -/
lemma originalClass_defect_ne_zero :
    (originalClass : UnitTransferDefect F G η X M 1) ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (unitTransferDefect_zero_iff F G η originalClass).1 h
  rw [degree_one_source_zero a, map_zero] at ha
  exact originalClass_ne_zero ha.symm

/-- The returned regular field module is not projective as an integer module. -/
lemma returned_regular_not_projective : ¬ Projective X := by
  intro h
  letI : Projective X := h
  exact originalClass_ne_zero (eq_zero_of_projective originalClass)

/-- Scalar extension cannot be exact: it would reflect the nonzero original class. -/
lemma source_functor_not_preservesFiniteLimits : ¬ PreservesFiniteLimits F := by
  intro h
  letI : PreservesFiniteLimits F := h
  have hz : (originalClass.mapExactFunctor F :
      Ext.{0} (F.obj X) (F.obj X) 1) = 0 := eq_zero_of_projective _
  have hr : η.app X ≫ G.map (adjunction.counit.app M) = 𝟙 X :=
    adjunction.right_triangle_components M
  exact originalClass_ne_zero
    ((mapExactFunctor_zero_iff_of_split_target_unit F G η
      (G.map (adjunction.counit.app M)) hr originalClass).1 hz)

abbrev Free : C := ModuleCat.of ℤ ℤ

/-- The scalar-extended integer free generator is an actual nonzero tensor. -/
def tensorGenerator : F.obj Free := by
  letI : Algebra ℤ S := (algebraMap ℤ S).toAlgebra
  letI : Module ℤ S := Algebra.toModule
  exact (1 : S) ⊗ₜ[ℤ] (1 : ℤ)

lemma tensorGenerator_ne_zero : tensorGenerator ≠ 0 := by
  letI : Algebra ℤ S := (algebraMap ℤ S).toAlgebra
  letI : Module ℤ S := Algebra.toModule
  intro h
  have hx := congrArg (TensorProduct.rid ℤ S) h
  exact (by decide : (1 : S) ≠ 0) (by simpa [tensorGenerator] using hx)

def unitTargetArrow : M ⟶ F.obj Free :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton S (F.obj Free) tensorGenerator)

lemma unitTargetArrow_one : unitTargetArrow.hom (1 : M) = tensorGenerator := by
  change (1 : S) • tensorGenerator = tensorGenerator
  exact one_smul S tensorGenerator

/-- The actual counit supplies a nonzero arrow between the two extended objects. -/
def nonfullArrow : F.obj X ⟶ F.obj Free := adjunction.counit.app M ≫ unitTargetArrow

lemma nonfullArrow_ne_zero : nonfullArrow ≠ 0 := by
  letI : Algebra ℤ S := (algebraMap ℤ S).toAlgebra
  letI : Module ℤ S := Algebra.toModule
  intro h
  have hx : unitTargetArrow.hom
      ((adjunction.counit.app M).hom ((1 : S) ⊗ₜ[ℤ] (1 : X))) = 0 := by
    exact congrArg (fun f : F.obj X ⟶ F.obj Free =>
      f.hom ((1 : S) ⊗ₜ[ℤ] (1 : X))) h
  have hc : (adjunction.counit.app M).hom ((1 : S) ⊗ₜ[ℤ] (1 : X)) = (1 : M) :=
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul (algebraMap ℤ S) M 1
  rw [hc, unitTargetArrow_one] at hx
  exact tensorGenerator_ne_zero hx

lemma original_arrow_to_free_zero (f : X ⟶ Free) : f = 0 := by
  have h2 : (2 : ℤ) • (1 : X) = 0 := by decide
  have hz : (2 : ℤ) • f.hom (1 : X) = 0 := by
    rw [← f.hom.map_smul, h2, map_zero]
  have hm : (2 : ℤ) * f.hom (1 : X) = 0 := by simpa only [smul_eq_mul] using hz
  have h1 : f.hom (1 : X) = 0 :=
    (mul_eq_zero.mp hm).resolve_left (by decide : (2 : ℤ) ≠ 0)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change f.hom x = 0
  have hx : x = 0 ∨ x = 1 := (by decide : ∀ x : X, x = 0 ∨ x = 1) x
  rcases hx with rfl | rfl
  · exact map_zero f.hom
  · exact h1

/-- The nonzero extended arrow has no original preimage, so the source functor is nonfull. -/
lemma source_functor_not_full : ¬ F.Full := by
  intro h
  letI : F.Full := h
  have hm := F.map_preimage nonfullArrow
  have hz := original_arrow_to_free_zero (F.preimage nonfullArrow)
  rw [hz, Functor.map_zero] at hm
  exact nonfullArrow_ne_zero hm.symm

end F2UnitTransferDefect
