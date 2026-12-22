/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCoefficientSections
import MathlibExt.AlgebraicGeometry.Sites.FieldFiniteEtaleBasis
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.FinitePresentation

/-!
# Integral sections and lifted sheaf maps on finite étale spectra

The integral sheaf and its canonical section are constructed before applying the
Hom-to-sections comparison. Scheme and coefficient universes are independent.
The finite-spectrum controls use the actual coefficient sheaf and its scalar map.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections
noncomputable section
set_option autoImplicit false
universe u

namespace FiniteEtaleCoefficientSectionsTests

private theorem twiceSheaf_value {C : Type*} [Category* C]
    {J : GrothendieckTopology C} (Q : Sheaf J AddCommGrpCat.{3})
    (U : Cᵒᵖ) (x : Q.obj.obj U) :
    ((2 : ℕ) • 𝟙 Q).hom.app U x = (2 : ℕ) • x := by
  let V : Sheaf J AddCommGrpCat.{3} ⥤ AddCommGrpCat.{3} :=
    sheafToPresheaf J AddCommGrpCat.{3} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{3}).obj U
  have h : V.map ((2 : ℕ) • 𝟙 Q) = (2 : ℕ) • 𝟙 (Q.obj.obj U) := by
    rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have hv := congrArg (fun f : Q.obj.obj U ⟶ Q.obj.obj U => f.hom x) h
  change ((2 : ℕ) • 𝟙 Q).hom.app U x = (2 : ℕ) • x
  exact hv.trans (by simp only [AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply,
    AddCommGrpCat.hom_id, AddMonoidHom.id_apply])

namespace IndependentWorlds
variable (X : Scheme.{2})

private abbrev Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{4} :=
  integralSheaf.{2, 4} X
private abbrev T : X.Etale := Scheme.Etale.mk (𝟙 X)
private abbrev hT : IsTerminal (T X) :=
  MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{2}) X
private def oneSection : (Q X).obj.obj (op (T X)) :=
  (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{4} (hT X)).unit.app
    (AddCommGrpCat.of (ULift.{4} ℤ)) (ULift.up (1 : ℤ))

example : HasSheafify X.smallEtaleTopology AddCommGrpCat.{4} := inferInstance
example : IsGrothendieckAbelian.{4}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{4}) := inferInstance
example : HasExt.{4} (Sheaf X.smallEtaleTopology AddCommGrpCat.{4}) := inferInstance
example : (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{4}).Additive := inferInstance
example : PreservesFiniteLimits (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{4}) := inferInstance

example : integralHomTerminal.{2, 4} X (Q X) (𝟙 (Q X)) = oneSection X := by
  change (𝟙 ((Q X).obj.obj (op (T X)))) (oneSection X) = oneSection X
  exact ConcreteCategory.id_apply _

example :
    (Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{4} (hT X)).hom.app (Q X)
      (integralHomSections.{2, 4} X (Q X) (𝟙 (Q X))) = oneSection X := by
  let S := Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{4} (hT X)
  change S.hom.app (Q X)
    (S.inv.app (Q X) (integralHomTerminal.{2, 4} X (Q X) (𝟙 (Q X)))) = oneSection X
  rw [← ConcreteCategory.comp_apply, S.inv_hom_id_app, ConcreteCategory.id_apply]
  change (𝟙 ((Q X).obj.obj (op (T X)))) (oneSection X) = oneSection X
  exact ConcreteCategory.id_apply _

private abbrev twice : Q X ⟶ Q X := (2 : ℕ) • 𝟙 (Q X)

example : integralHomSections.{2, 4} X (Q X) (twice X) =
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{4}).map (twice X)
      (integralHomSections.{2, 4} X (Q X) (𝟙 (Q X))) := by
  have h := integralHomSections_naturality.{2, 4} X (𝟙 (Q X)) (twice X)
  simpa only [Category.id_comp] using h

private abbrev L := liftCoefficients.{2, 4} X

example : ((L X).map (twice X)).hom.app (op (T X)) (ULift.up (oneSection X)) =
    ULift.up ((twice X).hom.app (op (T X)) (oneSection X)) := rfl

example :
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{4}).map ((L X).map (twice X)) ≫
      (originalSections.{2, 4} X (Q X)).hom =
    (originalSections.{2, 4} X (Q X)).hom ≫
      AddCommGrpCat.uliftFunctor.{2, 4}.map ((twice X).hom.app (op (T X))) := by
  exact (Sheaf.ΓNatIsoSheafSections X.smallEtaleTopology AddCommGrpCat.{4} (hT X)).hom.naturality
    ((L X).map (twice X))

end IndependentWorlds

namespace SuccessorWorld

example (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) ∧
      (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive :=
  ⟨inferInstance, inferInstance⟩

end SuccessorWorld

namespace FiniteSpectrum

private instance : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex
private instance : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation :=
    (Algebra.FinitePresentation.of_finiteType (R := ℝ) (A := ℂ)).mp inferInstance
private abbrev X : Scheme.{0} := Spec (CommRingCat.of ℝ)
private abbrev A := CommAlgCat.FiniteEtale.of ℝ ℂ
private abbrev U : X.Etale := (fieldFiniteEtaleToEtale ℝ).obj (op A)
private abbrev Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{3} := integralSheaf.{0, 3} X
private abbrev T : X.Etale := Scheme.Etale.mk (𝟙 X)
private abbrev hT : IsTerminal T :=
  MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{0}) X
private def oneSection : Q.obj.obj (op T) :=
  (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{3} hT).unit.app
    (AddCommGrpCat.of (ULift.{3} ℤ)) (ULift.up (1 : ℤ))
private def oneAtSpectrum : Q.obj.obj (op U) := Q.obj.map (hT.from U).op oneSection
private abbrev E := fieldFiniteEtaleSheafEquivalence.{0, 3} ℝ
private abbrev twice : Q ⟶ Q := (2 : ℕ) • 𝟙 Q
private abbrev L := liftCoefficients.{0, 3} X

example : (E.inverse.obj Q).obj.obj (op (op A)) = Q.obj.obj (op U) := rfl

example : (E.inverse.map twice).hom.app (op (op A)) oneAtSpectrum =
    (2 : ℕ) • oneAtSpectrum :=
  twiceSheaf_value Q (op U) oneAtSpectrum

example : (E.inverse.obj (L.obj Q)).obj.map (𝟙 (op A)).op (ULift.up oneAtSpectrum) =
    ULift.up (Q.obj.map ((fieldFiniteEtaleToEtale ℝ).map (𝟙 (op A))).op oneAtSpectrum) := rfl

example : (E.inverse.map (L.map twice)).hom.app (op (op A)) (ULift.up oneAtSpectrum) =
    ULift.up (twice.hom.app (op U) oneAtSpectrum) := rfl

example :
    ((E.functor.obj (E.inverse.obj Q)).obj.map (hT.from U).op) ≫
      (E.counitIso.hom.app Q).hom.app (op U) =
    (E.counitIso.hom.app Q).hom.app (op T) ≫ Q.obj.map (hT.from U).op :=
  (E.counitIso.hom.app Q).hom.naturality (hT.from U).op

end FiniteSpectrum
end FiniteEtaleCoefficientSectionsTests

section DerivedSheafInstanceControls

universe w

open AlgebraicGeometry

-- These use the four canonical global instances and the native Γ adjunction.
example (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology (AddCommGrpCat.{max u w}) := inferInstance

example (X : Scheme.{u}) :
    IsGrothendieckAbelian.{max u w} (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w})) :=
  inferInstance

example (X : Scheme.{u}) :
    HasExt.{max u w} (Sheaf X.smallEtaleTopology (AddCommGrpCat.{max u w})) := inferInstance

example (X : Scheme.{u}) :
    (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})).Additive := inferInstance

example (X : Scheme.{u}) :
    PreservesFiniteLimits (Sheaf.Γ X.smallEtaleTopology (AddCommGrpCat.{max u w})) :=
  inferInstance

end DerivedSheafInstanceControls
