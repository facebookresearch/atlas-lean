/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoyonedaSourceDerivedNaturality
public import MathlibExt.CategoryTheory.Abelian.Injective.GivenResolutionOpCoefficients

/-!
# **Actual opposite left-derived readers of Ext**

Let $C$ be abelian, with injective resolutions, projective resolutions in
$C^{\mathrm{op}}$ and Ext groups in its hom-set universe. Put
$F_X=\operatorname{Hom}_C(X,-)$. The existing ordinary right-derived op
isomorphism and the existing derived Coyoneda comparison give
$\Omega_X^n:(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}
\cong\operatorname{Ext}^n_C(X,-)$. Representing-object coefficient naturality
retains $\operatorname{mk}_0(g)\,;-$ for every $g:X'\to X$.

For an actual injective resolution $I$ of $Y$, write $r_{X,I}^n$ for its ordinary
right-derived computation chart, $o_{X,I}^n$ for the unop homology-op chart and
$l_{X,I}^n$ for the unop left-derived chart of its actual projective dual.
The reader $\Omega_{X,Y}^n$ is
$(l_{X,I}^n)^{-1}\,;(o_{X,I}^n)^{-1}\,;h_{X,I}^n$, where $h_{X,I}^n$ is the
existing actual homology-to-Ext chart. It is independent of the given model.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.InjectiveResolution.Selected.Dual

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasInjectiveResolutions C] [HasProjectiveResolutions Cᵒᵖ] [HasExt.{v} C]

/-- **Existing opposite Coyoneda-to-Ext reader.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$ and
$A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing op Ext reader is
$\Omega_X^n:A_X^n\cong\operatorname{Ext}^n(X,-)$.

 In the abelian category
$C$ above and for $X\in C$, compose the inverse existing ordinary op duality
with the existing Coyoneda comparison to obtain
$\Omega_X^n:(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}\cong\operatorname{Ext}^n(X,-)$.

Source: derived here. -/
def opDerivedCoyonedaIsoExtFunctorObj (X : C) (n : ℕ) :
    ((preadditiveCoyoneda.obj (op X)).op.leftDerived n).unop ≅ extFunctorObj X n :=
  ((preadditiveCoyoneda.obj (op X)).rightDerivedOpIso n).symm ≪≫
    rightDerivedCoyonedaIsoExtFunctorObj X n

/-- **Representing-object naturality of the actual op reader.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$ and
$A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing op Ext reader is
$\Omega_X^n:A_X^n\cong\operatorname{Ext}^n(X,-)$.

 For
$g:X'\to X$ in the same abelian category and $n\in\mathbb N$, the original
opposed derived coefficient map retains the native Ext source map through
$\Omega_X^n$ and $\Omega_{X'}^n$.

Source: derived here. -/
theorem opDerivedCoyonedaIsoExtFunctorObj_source {X X' : C} (g : X' ⟶ X) (n : ℕ) :
    (NatTrans.leftDerived (DerivedCoyoneda.sourceCoefficient g).op n).unop ≫
        (opDerivedCoyonedaIsoExtFunctorObj X' n).hom =
      (opDerivedCoyonedaIsoExtFunctorObj X n).hom ≫ (extFunctor (C := C) n).map g.op := by
  let F := preadditiveCoyoneda.obj (op X)
  let G := preadditiveCoyoneda.obj (op X')
  let τ := DerivedCoyoneda.sourceCoefficient g
  let dF := F.rightDerivedOpIso n
  let dG := G.rightDerivedOpIso n
  let ρ := NatTrans.rightDerived τ n
  let δ := (NatTrans.leftDerived τ.op n).unop
  have hd : ρ ≫ dG.hom = dF.hom ≫ δ := rightDerivedOpIso_coefficient τ n
  have hi : δ ≫ dG.inv = dF.inv ≫ ρ := by
    calc
      _ = dF.inv ≫ (dF.hom ≫ δ) ≫ dG.inv := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = dF.inv ≫ (ρ ≫ dG.hom) ≫ dG.inv := by rw [← hd]
      _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hΞ := rightDerivedCoyonedaIsoExtFunctorObj_source g n
  change δ ≫ (dG.inv ≫ (rightDerivedCoyonedaIsoExtFunctorObj X' n).hom) =
    (dF.inv ≫ (rightDerivedCoyonedaIsoExtFunctorObj X n).hom) ≫ (extFunctor n).map g.op
  calc
    _ = (δ ≫ dG.inv) ≫ (rightDerivedCoyonedaIsoExtFunctorObj X' n).hom :=
      (Category.assoc _ _ _).symm
    _ = (dF.inv ≫ ρ) ≫ (rightDerivedCoyonedaIsoExtFunctorObj X' n).hom := by rw [hi]
    _ = dF.inv ≫ (ρ ≫ (rightDerivedCoyonedaIsoExtFunctorObj X' n).hom) := Category.assoc _ _ _
    _ = dF.inv ≫ ((rightDerivedCoyonedaIsoExtFunctorObj X n).hom ≫
        (extFunctor n).map g.op) := by rw [hΞ]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Opposite derived Coyoneda bifunctor.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$ and
$A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing op Ext reader is
$\Omega_X^n:A_X^n\cong\operatorname{Ext}^n(X,-)$.

 For the same $C$ and $n$, native
opposed left-derived coefficient maps make
$X^{\mathrm{op}}\mapsto(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$ a functor, with
the original coefficient identity and composite order.

Source: derived here. -/
def opDerivedCoyonedaFunctor (n : ℕ) : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v} where
  obj X := ((preadditiveCoyoneda.obj X).op.leftDerived n).unop
  map f := (NatTrans.leftDerived (preadditiveCoyoneda.map f).op n).unop
  map_id X := by
    rw [preadditiveCoyoneda.map_id, NatTrans.op_id, NatTrans.leftDerived_id, NatTrans.unop_id]
  map_comp f g := by
    rw [preadditiveCoyoneda.map_comp, NatTrans.op_comp, NatTrans.leftDerived_comp,
      NatTrans.unop_comp]

/-- **Whole actual opposite-derived Ext comparison.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$ and
$A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing op Ext reader is
$\Omega_X^n:A_X^n\cong\operatorname{Ext}^n(X,-)$.

 The original readers
$\Omega_X^n$ form a natural isomorphism from the opposite derived Coyoneda
bifunctor to the native Ext bifunctor in both variables.

Source: derived here. -/
def opDerivedCoyonedaIsoExtFunctor (n : ℕ) :
    opDerivedCoyonedaFunctor (C := C) n ≅ extFunctor (C := C) n :=
  NatIso.ofComponents (fun X => opDerivedCoyonedaIsoExtFunctorObj X.unop n) (by
    intro X X' g
    exact opDerivedCoyonedaIsoExtFunctorObj_source g.unop n)

/-- **Choice-independent actual Coyoneda Ext equivalence.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$ and
$A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing op Ext reader is
$\Omega_X^n:A_X^n\cong\operatorname{Ext}^n(X,-)$.

 For two actual
injective resolutions $I,J$ of $Y$ in the same abelian category, the existing
given-resolution additive equivalences $R^nF_X(Y)\cong\operatorname{Ext}^n(X,Y)$
are equal. A native identity-base descent proves the equality.

Source: derived here. -/
theorem givenCoyonedaEquiv_choice (X Y : C) (I J : InjectiveResolution Y) (n : ℕ) :
    DerivedCoyoneda.rightDerivedCoyonedaObjAddEquiv X I n =
      DerivedCoyoneda.rightDerivedCoyonedaObjAddEquiv X J n := by
  apply AddEquiv.ext
  intro a
  let φ := InjectiveResolution.descHom (𝟙 Y) I J
  have h := DerivedCoyoneda.rightDerivedCoyonedaObjAddEquiv_naturality X I n J φ a
  rw [Functor.map_id] at h
  simpa only [Ext.comp_mk₀_id] using! h.symm

/-- **Given-resolution characterization of the existing op Ext reader.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$ and
$A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing op Ext reader is
$\Omega_X^n:A_X^n\cong\operatorname{Ext}^n(X,-)$.

 For
any actual injective resolution $I$ of $Y$, the inverse given op-duality chart
followed by the existing given-model Ext equivalence is exactly $\Omega_{X,Y}^n$.

Source: derived here. -/
theorem opDerivedCoyonedaIsoExtFunctorObj_given (X Y : C) (I : InjectiveResolution Y) (n : ℕ) :
    (givenOpIso (preadditiveCoyoneda.obj (op X)) I n).inv ≫
        (AddEquiv.toAddCommGrpIso
          (DerivedCoyoneda.rightDerivedCoyonedaObjAddEquiv X I n)).hom =
      (opDerivedCoyonedaIsoExtFunctorObj X n).hom.app Y := by
  rw [givenOpIso_eq_main, givenCoyonedaEquiv_choice X Y I (injectiveResolution Y) n]
  rfl

/-- **Actual dual-model homology-to-Ext formula.**
Let $C$ be abelian with injective resolutions, projective resolutions in $C^{\mathrm{op}}$, and
Ext in its hom-set universe. Put $F_X=\operatorname{Hom}_C(X,-)$ and
$A_X^n=(L_nF_X^{\mathrm{op}})^{\mathrm{unop}}$. The existing op Ext reader is
$\Omega_X^n:A_X^n\cong\operatorname{Ext}^n(X,-)$.

 In the same abelian
category, the op Ext reader on any given $I$ is the inverse actual unop
left-derived chart, inverse unop homology-op chart, and original Ext homology
chart. The mapped cocomplex and its projective dual remain the original objects.

Source: derived here. -/
theorem opDerivedCoyonedaIsoExtFunctorObj_homology (X Y : C)
    (I : InjectiveResolution Y) (n : ℕ) :
    (opDerivedCoyonedaIsoExtFunctorObj X n).hom.app Y =
      (((injectiveResolutionOpProj I).isoLeftDerivedObj
        (preadditiveCoyoneda.obj (op X)).op n).unop).inv ≫
      (((DerivedCoyoneda.mappedCocomplex X I).homologyOp n).unop).inv ≫
      (DerivedCoyoneda.homologyDataExt X I n).homologyIso.hom := by
  rw [← opDerivedCoyonedaIsoExtFunctorObj_given X Y I n]
  change (((injectiveResolutionOpProj I).isoLeftDerivedObj
      (preadditiveCoyoneda.obj (op X)).op n).unop).inv ≫
      (((DerivedCoyoneda.mappedCocomplex X I).homologyOp n).unop).inv ≫
      (I.isoRightDerivedObj (preadditiveCoyoneda.obj (op X)) n).inv ≫
      ((I.isoRightDerivedObj (preadditiveCoyoneda.obj (op X)) n).hom ≫
        (DerivedCoyoneda.homologyDataExt X I n).homologyIso.hom) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Abelian
