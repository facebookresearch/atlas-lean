/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGInductionCoherenceModels

/-!
# Composite restriction of right DG modules

For DG functors `f : A ⟶ B` and `g : B ⟶ C`, the prescribed enveloping map of `f ≫ g` is the
composite of the enveloping maps of `f` and `g`. Restriction along it is therefore restriction
along the enveloping map of `g` followed by restriction along that of `f`. The comparison
isomorphism transports along this equality of modules; at every module value, followed by the
value identifications along `f` and along `g`, it is the value identification along `f ≫ g`.

This realizes the construction asked for on the ATLAS roadmap page *Dg restriction composition*.
Source: derived here.
-/

public noncomputable section

namespace MathlibExt.CategoryTheory.DGRestrictionComposition

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels

universe u

variable {k : Type u} [Field k]

private theorem map_transport {P Q : DGCat k} (G : P ⟶ Q) {a a' b b' : P} (ha : a = a')
    (hb : b = b') :
    G.map a b = eqToHom (by rw [ha, hb]) ≫ G.map a' b' ≫ eqToHom (by rw [ha, hb]) := by
  subst ha hb
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem tensorMap_comp {A₁ A₂ A₃ C₁ C₂ C₃ : DGCat k} {f₁ : A₁ ⟶ A₂} {f₂ : A₂ ⟶ A₃}
    {g₁ : C₁ ⟶ C₂} {g₂ : C₂ ⟶ C₃} (T₁ : TensorMapModel f₁ g₁) (T₂ : TensorMapModel f₂ g₂)
    (T : TensorMapModel (f₁ ≫ f₂) (g₁ ≫ g₂)) : T.functor = T₁.functor ≫ T₂.functor := by
  refine EnrichedFunctor.ext (Cochains k) (fun x => (T.object_eq x).trans
    ((congrArg T₂.functor.obj (T₁.object_eq x)).trans (T₂.object_eq _)).symm) (fun x y => ?_)
  change _ = T₁.functor.map x y ≫ T₂.functor.map (T₁.functor.obj x) (T₁.functor.obj y)
  rw [map_transport T₂.functor (T₁.object_eq x) (T₁.object_eq y),
    (comp_eqToHom_iff _ _ _).1 (T.map_eq x y), (comp_eqToHom_iff _ _ _).1 (T₁.map_eq x y),
    (comp_eqToHom_iff _ _ _).1 (T₂.map_eq _ _)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  erw [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, tensorHom_comp_tensorHom]
  rfl

private theorem envelopingComposition {A B C : DGCat k} {f : A ⟶ B} {g : B ⟶ C}
    (Tf : EnvelopingMap f) (Tg : EnvelopingMap g) (Tfg : EnvelopingMap (f ≫ g)) :
    Tfg.functor = Tf.functor ≫ Tg.functor :=
  tensorMap_comp Tf Tg Tfg

private theorem restrictComposition {A B C : DGCat k} (F : A ⟶ B) (G : B ⟶ C)
    (M : RightModule k C) :
    restrictModule (F ≫ G) M = restrictModule F (restrictModule G M) :=
  rfl

private theorem restrictionObjectComposition {A B C : DGCat k} {f : A ⟶ B} {g : B ⟶ C}
    (Tf : EnvelopingMap f) (Tg : EnvelopingMap g) (Tfg : EnvelopingMap (f ≫ g))
    (Rf : RestrictionModel Tf.functor) (Rg : RestrictionModel Tg.functor)
    (Rfg : RestrictionModel Tfg.functor) (N : RightModule k (enveloping C C)) :
    Rfg.functor.obj N = Rf.functor.obj (Rg.functor.obj N) :=
  (Rfg.object_eq N).trans ((congrArg (fun F : enveloping A A ⟶ enveloping C C =>
    restrictModule F N) (envelopingComposition Tf Tg Tfg)).trans
      ((restrictComposition Tf.functor Tg.functor N).trans
        ((congrArg (restrictModule Tf.functor) (Rg.object_eq N)).symm.trans
          (Rf.object_eq (Rg.functor.obj N)).symm)))

private theorem eqToHom_comp_comp {V : Type*} [Category V] {W X Y Z : V} (p : W = X)
    (q : X = Y) (r : Y = Z) (s : W = Z) :
    eqToHom p ≫ (eqToIso q).hom ≫ (eqToIso r).hom = (eqToIso s).hom := by
  subst p q r
  simp

end MathlibExt.CategoryTheory.DGRestrictionComposition

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels
open MathlibExt.CategoryTheory.DGRestrictionComposition

universe u

/-- Restriction composition keeps the same actual transported object and module action. -/
@[nolint defsWithUnderscore]
def dg_restriction_composition (k : Type u) [Field k] (A B C : DGCat k)
    (f : A ⟶ B) (g : B ⟶ C) (Tf : EnvelopingMap f) (Tg : EnvelopingMap g)
    (Tfg : EnvelopingMap (f ≫ g)) (Rf : RestrictionModel Tf.functor)
    (Rg : RestrictionModel Tg.functor) (Rfg : RestrictionModel Tfg.functor) :
    RestrictionCompositionModel f g Tf Tg Tfg Rf Rg Rfg where
  iso N := eqToIso (restrictionObjectComposition Tf Tg Tfg Rf Rg Rfg N)
  value_eq N x y := by
    let z := moduleIndex A A x y
    let e := restrictionObjectComposition Tf Tg Tfg Rf Rg Rfg N
    change (moduleEvaluationFunctor z).map (eqToHom e) ≫
        (restrictionValueIso Tf Rf (Rg.functor.obj N) x y).hom ≫
          (restrictionValueIso Tg Rg N (f.obj x) (op (f.obj y.unop))).hom =
      (restrictionValueIso Tfg Rfg N x y).hom
    unfold restrictionValueIso
    exact (congrArg (fun h => h ≫ _ ≫ _) (eqToHom_map (moduleEvaluationFunctor z) e)).trans
      (eqToHom_comp_comp _ _ _ _)

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
