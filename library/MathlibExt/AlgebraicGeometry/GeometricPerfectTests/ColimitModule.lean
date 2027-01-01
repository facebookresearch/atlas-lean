/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ColimitAction

/-!
# Colimit cocones of right DG modules

When the coefficient module category has colimits of the diagram's shape, the componentwise
insertions form a colimit cocone of right DG modules. Its descent maps are computed degreewise.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource CochainComplex.HomComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGModuleColimits

universe u v w
variable {k : Type u} [CommRing k] {C : DGCat k} {J : Type v} [Category.{w} J]
    (D : J ⥤ RightModule k C) [HasColimitsOfShape J (ModuleCat.{u} k)]

/-- Module maps are determined by all their evaluated components. -/
theorem module_hom_ext {A B : RightModule k C} {f g : A ⟶ B}
    (h : ∀ x i, (moduleComponent f x).f i = (moduleComponent g x).f i) : f = g :=
  DGNatTrans.ext_dgApp fun x ↦ Cochain.ext₀ _ _ (h x)

private def insertAt (t : J) (x : Cᵒᵖ) : (D.obj t).toEnrichedFunctor.obj x ⟶ value D x where
  f := leg D t x
  comm' i j _ := leg_d D t x i j

private theorem insert_compatible (t : J) :
    MapCompatible (D.obj t) (module D) (insertAt D t) := by
  intro x y p a i j h
  rw [module_action]
  exact (leg_action D t a i j h).symm

/-- The map from a stage to the colimit right module. -/
def insert (t : J) : D.obj t ⟶ module D := ofPointwise (insertAt D t) (insert_compatible D t)

/-- The coefficient of an insertion is the corresponding colimit leg. -/
theorem insert_f (t : J) (x : Cᵒᵖ) (i : ℤ) : (moduleComponent (insert D t) x).f i = leg D t x i :=
  congrArg (fun f ↦ HomologicalComplex.Hom.f f i) (ofPointwise_component _ _ x)

/-- The cocone with degreewise colimit legs. -/
@[expose] def cocone : Cocone D where
  pt := module D
  ι := {
    app := insert D
    naturality := by
      intro t t' f
      refine Eq.trans ?_ (Category.comp_id (insert D t)).symm
      apply module_hom_ext
      intro x i
      rw [moduleComponent_comp, HomologicalComplex.comp_f, insert_f, insert_f]
      exact colimit.w (fiber D x i) f }

variable (s : Cocone D)

/-- Evaluation of a module cocone in a single degree. -/
@[expose] def evaluate (x : Cᵒᵖ) (i : ℤ) : Cocone (fiber D x i) where
  pt := (s.pt.toEnrichedFunctor.obj x).X i
  ι := { app := fun t ↦ (moduleComponent (s.ι.app t) x).f i
         naturality := by
           intro t t' f
           have h := congrArg (fun m ↦ (moduleComponent m x).f i) (s.w f)
           rw [moduleComponent_comp, HomologicalComplex.comp_f] at h
           exact h.trans (Category.comp_id ((moduleComponent (s.ι.app t) x).f i)).symm }

/-- The coefficient map out of a degreewise colimit. -/
abbrev descFiber (x : Cᵒᵖ) (i : ℤ) : (value D x).X i ⟶ (s.pt.toEnrichedFunctor.obj x).X i :=
  colimit.desc _ (evaluate D s x i)

/-- Descent restricts to the given cocone map on each fiber. -/
@[reassoc] theorem leg_desc (t : J) (x : Cᵒᵖ) (i : ℤ) :
    leg D t x i ≫ descFiber D s x i = (moduleComponent (s.ι.app t) x).f i :=
  colimit.ι_desc (evaluate D s x i) t

private def descAt (x : Cᵒᵖ) : value D x ⟶ s.pt.toEnrichedFunctor.obj x where
  f := descFiber D s x
  comm' i j _ := by
    apply colimit.hom_ext (F := fiber D x i)
    intro t
    change leg D t x i ≫ _ = leg D t x i ≫ _
    rw [leg_desc_assoc, leg_d_assoc, leg_desc]
    exact (moduleComponent (s.ι.app t) x).comm i j

private theorem desc_compatible : MapCompatible (module D) s.pt (descAt D s) := by
  intro x y p a i j h
  rw [module_action]
  apply colimit.hom_ext (F := fiber D x i)
  intro t
  change leg D t x i ≫ (onCochain D a).v i j h ≫ descFiber D s y j =
    leg D t x i ≫ descFiber D s x i ≫ (s.pt.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v i j h
  rw [leg_action_assoc, leg_desc, leg_desc_assoc]
  exact moduleComponent_dgMap (s.ι.app t) a i j h

/-- The unique map specified by the cocone on the fiber colimits. -/
def descend : module D ⟶ s.pt := ofPointwise (descAt D s) (desc_compatible D s)

/-- Evaluating colimit descent is descent from the degreewise colimit. -/
theorem descend_f (x : Cᵒᵖ) (i : ℤ) : (moduleComponent (descend D s) x).f i =
    colimit.desc _ (evaluate D s x i) :=
  congrArg (fun f ↦ HomologicalComplex.Hom.f f i) (ofPointwise_component _ _ x)

/-- The constructed cocone is a colimit. -/
def isColimit : IsColimit (cocone D) where
  desc := descend D
  fac s t := by
    apply module_hom_ext
    intro x i
    change (moduleComponent (insert D t ≫ descend D s) x).f i = _
    rw [moduleComponent_comp, HomologicalComplex.comp_f, insert_f, descend_f]
    exact colimit.ι_desc (evaluate D s x i) t
  uniq s m h := by
    change module D ⟶ s.pt at m
    apply module_hom_ext
    intro x i
    refine Eq.trans ?_ (descend_f D s x i).symm
    apply colimit.hom_ext (F := fiber D x i)
    intro t
    change leg D t x i ≫ _ = leg D t x i ≫ _
    have e := congrArg (fun a ↦ (moduleComponent a x).f i) (h t)
    change (moduleComponent (insert D t ≫ m) x).f i = _ at e
    rw [moduleComponent_comp, HomologicalComplex.comp_f, insert_f] at e
    exact e.trans (colimit.ι_desc (evaluate D s x i) t).symm

end MathlibExt.CategoryTheory.DGModuleColimits
