/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoyonedaSourceHomologyData

/-!
# **Both-variable naturality of the existing derived Coyoneda comparison**

Let $C$ be abelian, with injective resolutions and Ext groups in its hom-set
universe. The existing comparison
$\Xi_X^n:R^n\operatorname{Hom}_C(X,-)\cong\operatorname{Ext}^n_C(X,-)$ is natural
in the resolved target. Its representing-object naturality is earned here from
the actual source maps of given-resolution Ext homology data.

Write $F_X=\operatorname{Hom}_C(X,-)$ and $\tau_g:F_X\to F_{X'}$ for
precomposition by $g:X'\to X$. On an actual injective resolution $I$ of $Y$, the
native right-derived computation chart and the existing Ext homology chart
give $\Xi_{X,I,Y}^n$. The original map $R^n\tau_g$ is retained by these charts,
with Ext source map $\operatorname{mk}_0(g)\,;-$. No new Ext factory or supplied
comparison square is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasInjectiveResolutions C] [HasExt.{v} C]
variable {X X' Y : C} (I : InjectiveResolution Y) (n : ℕ)

/-- **Given-resolution representing-object naturality.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe. Put
$F_X=\operatorname{Hom}_C(X,-)$ and let $\Xi_X^n:R^nF_X\cong\operatorname{Ext}^n(X,-)$ be the
existing comparison. When $I$ occurs it is an actual injective resolution of $Y$.

 In the abelian
category $C$ above, $g:X'\to X$ and an actual injective resolution $I$ of $Y$
retain the native coefficient map $R^n\tau_g$ through the existing given-model
Coyoneda-to-Ext equivalences.

Source: derived here. -/
@[reassoc]
theorem rightDerivedCoyonedaObjAddEquiv_source_square (g : X' ⟶ X) :
    (NatTrans.rightDerived (sourceCoefficient g) n).app Y ≫
        (AddEquiv.toAddCommGrpIso (rightDerivedCoyonedaObjAddEquiv X' I n)).hom =
      (AddEquiv.toAddCommGrpIso (rightDerivedCoyonedaObjAddEquiv X I n)).hom ≫
        sourceExtMap n g := by
  let rX := I.isoRightDerivedObj (preadditiveCoyoneda.obj (op X)) n
  let rX' := I.isoRightDerivedObj (preadditiveCoyoneda.obj (op X')) n
  let hX := (homologyDataExt X I n).homologyIso
  let hX' := (homologyDataExt X' I n).homologyIso
  let t := HomologicalComplex.homologyMap
    (((sourceCoefficient g).mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex) n
  have hr : (NatTrans.rightDerived (sourceCoefficient g) n).app Y ≫ rX'.hom =
      rX.hom ≫ t := by
    rw [InjectiveResolution.rightDerived_app_eq (sourceCoefficient g) I n]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hh : t ≫ hX'.hom = hX.hom ≫ sourceExtMap n g := sourceHomologyMap_comm I n g
  change (NatTrans.rightDerived (sourceCoefficient g) n).app Y ≫ (rX'.hom ≫ hX'.hom) =
    (rX.hom ≫ hX.hom) ≫ sourceExtMap n g
  calc
    _ = ((NatTrans.rightDerived (sourceCoefficient g) n).app Y ≫ rX'.hom) ≫ hX'.hom :=
      (Category.assoc _ _ _).symm
    _ = (rX.hom ≫ t) ≫ hX'.hom := by rw [hr]
    _ = rX.hom ≫ (t ≫ hX'.hom) := Category.assoc _ _ _
    _ = rX.hom ≫ (hX.hom ≫ sourceExtMap n g) := by rw [hh]
    _ = _ := (Category.assoc _ _ _).symm

/-- **Original Ext source value on a given model.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe. Put
$F_X=\operatorname{Hom}_C(X,-)$ and let $\Xi_X^n:R^nF_X\cong\operatorname{Ext}^n(X,-)$ be the
existing comparison. When $I$ occurs it is an actual injective resolution of $Y$.

 For the same $C,I,n$,
$g:X'\to X$ and $a\in R^nF_X(Y)$, the existing given-resolution equivalence sends
$R^n\tau_g(a)$ to $\operatorname{mk}_0(g)\,;\Xi_{X,I,Y}^n(a)$.

Source: derived here. -/
theorem rightDerivedCoyonedaObjAddEquiv_source (g : X' ⟶ X)
    (a : ((preadditiveCoyoneda.obj (op X)).rightDerived n).obj Y) :
    rightDerivedCoyonedaObjAddEquiv X' I n
        ((NatTrans.rightDerived (sourceCoefficient g) n).app Y a) =
      (Abelian.Ext.mk₀ g).comp (rightDerivedCoyonedaObjAddEquiv X I n a) (zero_add n) :=
  ConcreteCategory.congr_hom (rightDerivedCoyonedaObjAddEquiv_source_square I n g) a

end CategoryTheory.DerivedCoyoneda

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasInjectiveResolutions C] [HasExt.{v} C]

/-- **Representing-object square of canonical derived Coyoneda.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe. Put
$F_X=\operatorname{Hom}_C(X,-)$ and let $\Xi_X^n:R^nF_X\cong\operatorname{Ext}^n(X,-)$ be the
existing comparison. When $I$ occurs it is an actual injective resolution of $Y$.

 For
$g:X'\to X$ in the abelian category $C$, the existing whole comparisons satisfy
$R^n\tau_g\,;\Xi_{X'}^n=\Xi_X^n\,;\operatorname{Ext}^n(g,-)$.

Source: derived here. -/
theorem rightDerivedCoyonedaIsoExtFunctorObj_source {X X' : C} (g : X' ⟶ X) (n : ℕ) :
    NatTrans.rightDerived (DerivedCoyoneda.sourceCoefficient g) n ≫
        (rightDerivedCoyonedaIsoExtFunctorObj X' n).hom =
      (rightDerivedCoyonedaIsoExtFunctorObj X n).hom ≫ (extFunctor (C := C) n).map g.op := by
  apply NatTrans.ext'
  funext Y
  exact DerivedCoyoneda.rightDerivedCoyonedaObjAddEquiv_source_square
    (injectiveResolution Y) n g

/-- **Ordinary right-derived Coyoneda bifunctor.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe. Put
$F_X=\operatorname{Hom}_C(X,-)$ and let $\Xi_X^n:R^nF_X\cong\operatorname{Ext}^n(X,-)$ be the
existing comparison. When $I$ occurs it is an actual injective resolution of $Y$.

 For the same $C$ and
$n\in\mathbb N$, actual native coefficient maps make
$X^{\mathrm{op}}\mapsto R^n\operatorname{Hom}_C(X,-)$ a functor. This reuses
native right-derived maps and their identity/composition laws.

Source: derived here. -/
def rightDerivedCoyonedaFunctor (n : ℕ) : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v} where
  obj X := (preadditiveCoyoneda.obj X).rightDerived n
  map f := NatTrans.rightDerived (preadditiveCoyoneda.map f) n
  map_id X := by
    rw [preadditiveCoyoneda.map_id, NatTrans.rightDerived_id]
  map_comp f g := by
    rw [preadditiveCoyoneda.map_comp, NatTrans.rightDerived_comp]

/-- **Existing derived Coyoneda comparisons in both variables.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe. Put
$F_X=\operatorname{Hom}_C(X,-)$ and let $\Xi_X^n:R^nF_X\cong\operatorname{Ext}^n(X,-)$ be the
existing comparison. When $I$ occurs it is an actual injective resolution of $Y$.

 The actual
canonical isomorphisms $\Xi_X^n$ now form a natural isomorphism between the
ordinary right-derived Coyoneda bifunctor and the native Ext bifunctor.

Source: derived here. -/
def rightDerivedCoyonedaIsoExtFunctor (n : ℕ) :
    rightDerivedCoyonedaFunctor (C := C) n ≅ extFunctor (C := C) n :=
  NatIso.ofComponents (fun X => rightDerivedCoyonedaIsoExtFunctorObj X.unop n) (by
    intro X X' g
    exact rightDerivedCoyonedaIsoExtFunctorObj_source g.unop n)

/-- **Original two-variable Ext value.**
Let $C$ be abelian with injective resolutions and Ext in its hom-set universe. Put
$F_X=\operatorname{Hom}_C(X,-)$ and let $\Xi_X^n:R^nF_X\cong\operatorname{Ext}^n(X,-)$ be the
existing comparison. When $I$ occurs it is an actual injective resolution of $Y$.

 For $g:X'\to X$, $f:Y\to Y'$ and
$a\in R^nF_X(Y)$ in the same abelian category, the canonical comparison retains
both actual source and target maps as
$\operatorname{mk}_0(g)\,;\Xi_X^n(a)\,;\operatorname{mk}_0(f)$.

Source: derived here. -/
theorem rightDerivedCoyonedaIsoExtFunctor_mixed {X X' Y Y' : C}
    (g : X' ⟶ X) (f : Y ⟶ Y') (n : ℕ)
    (a : ((preadditiveCoyoneda.obj (op X)).rightDerived n).obj Y) :
    ((rightDerivedCoyonedaIsoExtFunctorObj X' n).hom.app Y')
        (((preadditiveCoyoneda.obj (op X')).rightDerived n).map f
          ((NatTrans.rightDerived (DerivedCoyoneda.sourceCoefficient g) n).app Y a)) =
      ((Ext.mk₀ g).comp (((rightDerivedCoyonedaIsoExtFunctorObj X n).hom.app Y) a)
        (zero_add n)).comp (Ext.mk₀ f) (add_zero n) := by
  have ht := ConcreteCategory.congr_hom
    ((rightDerivedCoyonedaIsoExtFunctorObj X' n).hom.naturality f)
    ((NatTrans.rightDerived (DerivedCoyoneda.sourceCoefficient g) n).app Y a)
  have hs := ConcreteCategory.congr_hom
    (congrArg (fun t => t.app Y) (rightDerivedCoyonedaIsoExtFunctorObj_source g n)) a
  change _ = (((rightDerivedCoyonedaIsoExtFunctorObj X' n).hom.app Y)
    ((NatTrans.rightDerived (DerivedCoyoneda.sourceCoefficient g) n).app Y a)).comp
      (Ext.mk₀ f) (add_zero n) at ht
  rw [hs] at ht
  exact ht

end CategoryTheory.Abelian
