/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality

/-!
# Right derived functors computed by opposite projective resolutions

The homology of a chosen projective resolution after mapping by the
opposite functor computes the right-derived value. A map of the chosen
resolutions gives the original right-derived map in these coordinates.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe uC vC uD vD

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
variable [HasProjectiveResolutions Cᵒᵖ]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- A projective resolution of an object of the opposite category computes
the ordinary right-derived value at its unop. -/
def unopHomologyIsoRightDerived {X : Cᵒᵖ} (P : ProjectiveResolution X)
    (F : C ⥤ D) [F.Additive] (q : ℕ) :
    unop (((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homology q) ≅
      (F.rightDerived q).obj (unop X) :=
  (P.isoLeftDerivedObj F.op q).unop ≪≫ (F.rightDerivedOpIsoApp q (unop X)).symm

/-- The comparison carries the actual homology map of a lift in the
opposite category to the right-derived map of the original morphism. -/
@[reassoc]
theorem unopHomologyIsoRightDerived_hom_naturality
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f)
    (F : C ⥤ D) [F.Additive] (q : ℕ) :
    (homologyMap ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) q).unop ≫
        (P.unopHomologyIsoRightDerived F q).hom =
      (Q.unopHomologyIsoRightDerived F q).hom ≫ (F.rightDerived q).map f.unop := by
  let M := F.op.mapHomologicalComplex (ComplexShape.down ℕ)
  let eP : unop ((M.obj P.complex).homology q) ≅ unop ((F.op.leftDerived q).obj X) :=
    (P.isoLeftDerivedObj F.op q).unop
  let eQ : unop ((M.obj Q.complex).homology q) ≅ unop ((F.op.leftDerived q).obj Y) :=
    (Q.isoLeftDerivedObj F.op q).unop
  let rX := (F.rightDerivedOpIsoApp q (unop X)).inv
  let rY := (F.rightDerivedOpIsoApp q (unop Y)).inv
  let m := (homologyMap (M.map φ) q).unop
  let l := ((F.op.leftDerived q).map f).unop
  let r := (F.rightDerived q).map f.unop
  have hleft : m ≫ eP.hom = eQ.hom ≫ l := by
    exact (congrArg
      (fun g : (F.op.leftDerived q).obj X ⟶ (M.obj Q.complex).homology q => g.unop)
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ comm F.op q)).symm
  have hright : l ≫ rX = rY ≫ r :=
    (F.rightDerivedOpIso q).inv.naturality f.unop
  change m ≫ (eP.hom ≫ rX) = (eQ.hom ≫ rY) ≫ r
  calc
    m ≫ (eP.hom ≫ rX) = (m ≫ eP.hom) ≫ rX := (Category.assoc m eP.hom rX).symm
    _ = (eQ.hom ≫ l) ≫ rX := congrArg (fun g => g ≫ rX) hleft
    _ = eQ.hom ≫ (l ≫ rX) := Category.assoc eQ.hom l rX
    _ = eQ.hom ≫ (rY ≫ r) := congrArg (fun g => eQ.hom ≫ g) hright
    _ = (eQ.hom ≫ rY) ≫ r := (Category.assoc eQ.hom rY r).symm

end CategoryTheory.ProjectiveResolution
