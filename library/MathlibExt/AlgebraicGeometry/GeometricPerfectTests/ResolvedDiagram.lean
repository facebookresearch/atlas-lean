/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.IndexFibration

/-! # Enriched diagrams from pointwise replacements on a cofibrant index -/

public noncomputable section

open CategoryTheory MathlibExt.DGSource CochainComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels

namespace MathlibExt.CategoryTheory.DGReplacementIndex

universe u
variable {k : Type u} [CommRing k] {Q C : DGCat k}

/-- A diagram of cofibrant modules whose composite with `I` is augmented to `F` by objectwise
trivial fibrations. By default `I` is the full inclusion into right modules. -/
structure Resolved (F : EnrichedFunctor (Cochains k) Q (RightModule k C))
    (I : EnrichedFunctor (Cochains k) (DGDerivedModules k C) (RightModule k C) :=
      DGFullSubcategory.inclusion k) where
  /-- The replacement diagram valued in cofibrant modules. -/
  functor : EnrichedFunctor (Cochains k) Q (DGDerivedModules k C)
  /-- The enriched natural transformation to the original diagram. -/
  augmentation : DGNatTrans (functor.comp (Cochains k) I) F
  /-- Each augmentation component is a surjective quasi-isomorphism at every test. -/
  trivial : ∀ x : Q, IsModuleTrivialFibration
    ((DGFunctor.homEquivDGCycles k (I.obj (functor.obj x)) (F.obj x)).symm
      ⟨augmentation.dgApp x, augmentation.dgApp_mem_dgCycles x⟩)

variable (F : EnrichedFunctor (Cochains k) Q (RightModule k C))
    (R : ∀ x : Q, ModuleReplacement (F.obj x)) (s : Q ⟶ category F R)

private abbrev modelFun := s.comp (Cochains k) (models F R)
private abbrev baseFun := (s ≫ projection F R).comp (Cochains k) F
private abbrev ε (x : Q) := (R (s.obj x).obj).augmentation

private theorem baseMap {x y : Q} (n : ℤ) (a : DGHom k n x y) :
    (baseFun F R s).dgMap n a = F.dgMap n (s.dgMap n a).1.1 := by
  exact (EnrichedFunctor.comp_dgMap _ _ a).trans (congrArg (F.dgMap n)
    ((EnrichedFunctor.comp_dgMap _ _ a).trans (projection_dgMap F R n (s.dgMap n a))))

private def along (I : EnrichedFunctor (Cochains k) (DGDerivedModules k C) (RightModule k C))
    (ho : I.obj = fun X ↦ X.obj)
    (hm : ∀ {X Y : DGDerivedModules k C} {n : ℤ} (a : DGHom k n X Y), I.dgMap n a ≍ a) :
    Resolved (baseFun F R s) I := by
  -- Identify the object map once so that all augmentation components keep their original types.
  obtain ⟨obj, map, hi, hc⟩ := I
  change obj = _ at ho
  subst obj
  let I : EnrichedFunctor (Cochains k) (DGDerivedModules k C) (RightModule k C) :=
    ⟨fun X ↦ X.obj, map, hi, hc⟩
  let G := (modelFun F R s).comp (Cochains k) I
  have nat {x y : Q} (n : ℤ) (a : DGHom k n x y) :
      dgComp k (G.dgMap n a) (moduleCycle (ε F R s y)) (add_zero n) =
        dgComp k (moduleCycle (ε F R s x)) ((baseFun F R s).dgMap n a) (zero_add n) := by
    have e : G.dgMap n a = ((s.dgMap n a).1.2) :=
      (EnrichedFunctor.comp_dgMap _ _ a).trans ((eq_of_heq (hm _)).trans
        ((EnrichedFunctor.comp_dgMap _ _ a).trans (models_dgMap F R n (s.dgMap n a))))
    exact (congrArg (fun w ↦ dgComp k w (moduleCycle (ε F R s y)) (add_zero n)) e).trans
      ((hom_comm (F := F) (R := R) (s.dgMap n a)).symm.trans
        (congrArg (fun w ↦ dgComp k (moduleCycle (ε F R s x)) w (zero_add n))
          (baseMap F R s n a).symm))
  let η (x : Q) := moduleCycle (ε F R s x)
  have hη (x : Q) : η x ∈ dgCycles k (G.obj x) ((baseFun F R s).obj x) :=
    (DGFunctor.homEquivDGCycles k _ _ (ε F R s x)).property
  let α : DGNatTrans G (baseFun F R s) := DGNatTrans.ofDGApp η hη nat
  refine ⟨modelFun F R s, α, fun x ↦ ?_⟩
  let e := DGFunctor.homEquivDGCycles k (R (s.obj x).obj).module (F.obj (s.obj x).obj)
  have hα : α.dgApp x = η x :=
    DGNatTrans.dgApp_ofDGApp (F := G) (G := baseFun F R s) η hη nat x
  have h : (⟨α.dgApp x, α.dgApp_mem_dgCycles x⟩ : dgCycles k _ _) = e (ε F R s x) :=
    Subtype.ext hα
  exact (congrArg IsModuleTrivialFibration ((congrArg e.symm h).trans
    (e.symm_apply_apply (ε F R s x)))).mpr (R (s.obj x).obj).trivialFibration

/-- Strict enriched replacement from individual projective replacements and cofibrancy of the
index. No functorial choice of the individual replacements is required. -/
def resolve (hQ : IsCofibrant Q) : Resolved F := by
  let s := (exists_section F R hQ).choose
  have hs : s ≫ projection F R = 𝟙 Q := (exists_section F R hQ).choose_spec
  have e : baseFun F R s = F := by
    unfold baseFun
    rw [hs]
    apply EnrichedFunctor.ext (Cochains k) (fun _ ↦ rfl)
    intro x y
    simp [EnrichedFunctor.comp]
  exact e ▸ along F R s (DGFullSubcategory.inclusion k) (funext (DGFullSubcategory.inclusion_obj k))
    (fun a ↦ DGFullSubcategory.inclusion_dgMap_heq k a)

end MathlibExt.CategoryTheory.DGReplacementIndex
