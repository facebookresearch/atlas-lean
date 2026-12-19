/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.OriginalProjectiveCoefficientDerivedComparison
public import MathlibExt.RepresentationTheory.OriginalHomologyUnopCoefficientComparison
public import Mathlib.CategoryTheory.Abelian.Ext

/-!
# Actual Ext coefficient maps retain the original chosen projective resolution

The native Ext definition derives linear Yoneda in the first argument. Its
coefficient map is the actual derived natural transformation of linear Yoneda.
The chosen-resolution coefficient square and native unop homology comparison
therefore compare the actual Ext coefficient map with the original Hom-complex map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uR

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory CategoryTheory.Limits Opposite

variable {R : Type uR} [Ring R]
variable {C : Type uC} [Category.{vC} C] [Abelian C] [Linear R C] [EnoughProjectives C]

/-- **The original coefficient map gives the actual mapped Hom-complex morphism.**
Fix an \(R\)-linear abelian category \(C\), an original object \(X\), its chosen
projective resolution \(P\), and an actual coefficient map \(a:Y\to Z\).
The native mapped linear-Yoneda transformation gives
\[\operatorname{Hom}(P,Y)\longrightarrow\operatorname{Hom}(P,Z),\qquad
  f\longmapsto fa.\]
The complex map is the original native right-op/unop construction.

Source: derived here.
-/
def originalProjectiveHomCoefficientMap {X Y Z : C} (P : ProjectiveResolution X)
    (a : Y ⟶ Z) : P.complex.linearYonedaObj R Y ⟶ P.complex.linearYonedaObj R Z :=
  (HomologicalComplex.unopFunctor _ _).map
    (((NatTrans.mapHomologicalComplex ((linearYoneda R C).map a).rightOp _).app
      P.complex).op)

/-- **Actual Ext coefficients commute with the original projective-resolution chart.**
For \(R,C,X,Y,Z,P,a\) above, let \(E_Y:\operatorname{Ext}^n(X,Y)\simeq
H^n(\operatorname{Hom}(P,Y))\) and \(E_Z\) be the existing native charts.
The actual coefficient map satisfies
\[\operatorname{Ext}^n(X,a)E_Z=E_YH^n(\operatorname{Hom}(P,a)).\]
The proof uses the actual derived linear-Yoneda coefficient component and the
native unop homology square; no Ext or cyclic comparison is assumed.

Source: derived here.
-/
theorem originalProjectiveExtCoefficient_chart_square {X Y Z : C}
    (P : ProjectiveResolution X) (a : Y ⟶ Z) (n : ℕ) :
    ((Ext R C n).obj (op X)).map a ≫ (P.isoExt n Z).hom =
      (P.isoExt n Y).hom ≫
        HomologicalComplex.homologyMap (originalProjectiveHomCoefficientMap (R := R) P a) n := by
  let F := ((linearYoneda R C).obj Y).rightOp
  let G := ((linearYoneda R C).obj Z).rightOp
  let α : G ⟶ F := ((linearYoneda R C).map a).rightOp
  let KY := (F.mapHomologicalComplex _).obj P.complex
  let KZ := (G.mapHomologicalComplex _).obj P.complex
  let β : KZ ⟶ KY := (NatTrans.mapHomologicalComplex α _).app P.complex
  have hU := originalHomologyUnop_coefficient_square β n
  have hUinv : (KY.homologyUnop n).inv ≫
      HomologicalComplex.homologyMap ((HomologicalComplex.unopFunctor _ _).map β.op) n =
        (HomologicalComplex.homologyMap β n).unop ≫ (KZ.homologyUnop n).inv := by
    apply (cancel_mono (KZ.homologyUnop n).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hU]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h := originalProjectiveDerivedCoefficient_chart_conjugation α P n
  have hu := congrArg Quiver.Hom.unop h
  dsimp only [Ext, Functor.flip, ProjectiveResolution.isoExt,
    originalProjectiveHomCoefficientMap]
  simp only [Iso.trans_hom, Iso.unop_hom, Iso.symm_hom, Category.assoc]
  rw [hUinv]
  simp only [CategoryTheory.unop_comp] at hu
  rw [hu]
  simp only [Category.assoc, ← Iso.unop_hom, ← Iso.unop_inv,
    Iso.hom_inv_id_assoc]

end MathlibExt.OriginalFiniteCyclicCoefficients
