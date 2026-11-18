/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.Cobar
public import MathlibExt.CategoryTheory.Comonad.BarResolution
public import MathlibExt.AlgebraicTopology.SimplicialObject.ToSimplicial
public import Mathlib.CategoryTheory.Whiskering

/-!
# Comonad morphisms along a functor

A comonad morphism along a functor gives a natural transformation between
the two comonad actions, compatible with their counits and comultiplications.
It induces natural comparisons of iterated powers and augmented bar
resolutions. An invertible structural transformation gives an isomorphism
of augmented resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe uC vC uD vD

namespace CategoryTheory.Comonad

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- Intrinsic actual comonad map over a given functor, with its primitive equations. -/
structure FunctorHom (G : Comonad C) (H : Comonad D) (F : C ⥤ D) where
  map : G.toFunctor ⋙ F ⟶ F ⋙ H.toFunctor
  counit (X : C) : map.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X)
  comultiplication (X : C) : map.app X ≫ H.δ.app (F.obj X) =
    F.map (G.δ.app X) ≫ map.app (G.obj X) ≫ H.map (map.app X)

namespace FunctorHom

variable {G : Comonad C} {H : Comonad D} {F : C ⥤ D} (f : FunctorHom G H F)

/-- Every iterated original power map is computed from the actual one-step map. -/
def powerComparison : (n : ℕ) → comonadPow G n ⋙ F ⟶ F ⋙ comonadPow H n
  | 0 => 𝟙 F
  | n + 1 => Functor.whiskerLeft G.toFunctor (powerComparison n) ≫
    Functor.whiskerRight f.map (comonadPow H n)

/-- On the zeroth power, the comparison at `X` is the identity of `F.obj X`. -/
@[simp]
theorem powerComparison_zero (X : C) : (f.powerComparison 0).app X = 𝟙 (F.obj X) := rfl

/-- The comparison on the power `n + 1` at `X` is the comparison on the power `n` at `G.obj X`,
followed by the `n`-th power of `H` applied to `f.map` at `X`. -/
@[reassoc]
theorem powerComparison_succ (n : ℕ) (X : C) :
    (f.powerComparison (n + 1)).app X =
      (f.powerComparison n).app (G.obj X) ≫ (comonadPow H n).map (f.map.app X) := rfl

/-- Every actual counit insertion commutes with the constructed power maps. -/
@[reassoc]
theorem powerComparison_epsilonAtPos (n : ℕ) (i : Fin (n + 1)) (X : C) :
    (f.powerComparison (n + 1)).app X ≫ epsilonAtPos H n i (F.obj X) =
      F.map (epsilonAtPos G n i X) ≫ (f.powerComparison n).app X := by
  induction n generalizing X with
  | zero =>
    change (𝟙 _ ≫ f.map.app X) ≫ H.ε.app (F.obj X) = F.map (G.ε.app X) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact f.counit X
  | succ n ih =>
    match i with
    | ⟨0, _⟩ =>
      change ((f.powerComparison (n + 1)).app (G.obj X) ≫
          (comonadPow H (n + 1)).map (f.map.app X)) ≫
            (comonadPow H (n + 1)).map (H.ε.app (F.obj X)) =
        F.map ((comonadPow G (n + 1)).map (G.ε.app X)) ≫
          (f.powerComparison (n + 1)).app X
      rw [Category.assoc, ← Functor.map_comp, f.counit]
      exact ((f.powerComparison (n + 1)).naturality (G.ε.app X)).symm
    | ⟨j + 1, hj⟩ =>
      change ((f.powerComparison (n + 1)).app (G.obj X) ≫
          (comonadPow H (n + 1)).map (f.map.app X)) ≫
            epsilonAtPos H n ⟨j, by omega⟩ (H.obj (F.obj X)) =
        F.map (epsilonAtPos G n ⟨j, by omega⟩ (G.obj X)) ≫
          ((f.powerComparison n).app (G.obj X) ≫
            (comonadPow H n).map (f.map.app X))
      have hNat := epsilonAtPos_naturality H n ⟨j, by omega⟩ (f.map.app X)
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun m => (f.powerComparison (n + 1)).app (G.obj X) ≫ m) hNat).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun m => m ≫ (comonadPow H n).map
              (f.map.app X)) (ih ⟨j, by omega⟩ (G.obj X))).trans (Category.assoc _ _ _))))

/-- Every actual comultiplication insertion commutes with the constructed power maps. -/
@[reassoc]
theorem powerComparison_deltaAtPos (n : ℕ) (i : Fin n) (X : C) :
    (f.powerComparison n).app X ≫ deltaAtPos H n i (F.obj X) =
      F.map (deltaAtPos G n i X) ≫ (f.powerComparison (n + 1)).app X := by
  induction n generalizing X with
  | zero => exact isEmptyElim i
  | succ n ih =>
    match i with
    | ⟨0, _⟩ =>
      change ((f.powerComparison n).app (G.obj X) ≫
          (comonadPow H n).map (f.map.app X)) ≫
            (comonadPow H n).map (H.δ.app (F.obj X)) =
        F.map ((comonadPow G n).map (G.δ.app X)) ≫
          ((f.powerComparison (n + 1)).app (G.obj X) ≫
            (comonadPow H (n + 1)).map (f.map.app X))
      rw [Category.assoc, ← Functor.map_comp, f.comultiplication,
        Functor.map_comp, Functor.map_comp]
      have hNat : (f.powerComparison n).app (G.obj X) ≫
          (comonadPow H n).map (F.map (G.δ.app X)) =
        F.map ((comonadPow G n).map (G.δ.app X)) ≫
          (f.powerComparison n).app (G.obj (G.obj X)) :=
        ((f.powerComparison n).naturality (G.δ.app X)).symm
      have h := congrArg (fun m => m ≫ (comonadPow H n).map (f.map.app (G.obj X)) ≫
        (comonadPow H n).map (H.map (f.map.app X))) hNat
      simpa only [powerComparison_succ, comonadPow_succ, Functor.comp_map,
        Functor.comp_obj, Category.assoc] using h
    | ⟨j + 1, hj⟩ =>
      change ((f.powerComparison n).app (G.obj X) ≫
          (comonadPow H n).map (f.map.app X)) ≫
            deltaAtPos H n ⟨j, by omega⟩ (H.obj (F.obj X)) =
        F.map (deltaAtPos G n ⟨j, by omega⟩ (G.obj X)) ≫
          ((f.powerComparison (n + 1)).app (G.obj X) ≫
            (comonadPow H (n + 1)).map (f.map.app X))
      have hNat := deltaAtPos_naturality H n ⟨j, by omega⟩ (f.map.app X)
      exact (Category.assoc _ _ _).trans
        ((congrArg (fun m => (f.powerComparison (n)).app (G.obj X) ≫ m) hNat).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun m => m ≫ (comonadPow H (n + 1)).map
              (f.map.app X)) (ih ⟨j, by omega⟩ (G.obj X))).trans (Category.assoc _ _ _))))

/-- The original source-ordered cobar counit maps retain the actual comparison law. -/
@[reassoc]
theorem powerComparison_cobarEpsilonAtPos (n : ℕ) (i : Fin (n + 1)) (X : C) :
    (f.powerComparison (n + 1)).app X ≫ cobarEpsilonAtPos H n i (F.obj X) =
      F.map (cobarEpsilonAtPos G n i X) ≫ (f.powerComparison n).app X :=
  f.powerComparison_epsilonAtPos n i.rev X

/-- The original source-ordered cobar comultiplications retain the actual comparison law. -/
@[reassoc]
theorem powerComparison_cobarDeltaAtPos (n : ℕ) (i : Fin n) (X : C) :
    (f.powerComparison n).app X ≫ cobarDeltaAtPos H n i (F.obj X) =
      F.map (cobarDeltaAtPos G n i X) ≫ (f.powerComparison (n + 1)).app X :=
  f.powerComparison_deltaAtPos n i.rev X

/-- The original power maps form an actual morphism of source-ordered resolution data. -/
def resolutionDataComparison (X : C) :
    SimplicialObject.Data.mapObj F (resolutionData G X) ⟶ resolutionData H (F.obj X) where
  app n := (f.powerComparison (n + 1)).app X
  w_δ i := f.powerComparison_cobarEpsilonAtPos _ i X
  w_σ i := f.powerComparison_cobarDeltaAtPos _ i X

/-- Native data conversion gives the whole actual simplicial resolution comparison. -/
def resolutionSimplicialComparison (X : C) :
    resolutionBar G X ⋙ F ⟶ resolutionBar H (F.obj X) :=
  (SimplicialObject.Data.toSimplicialObject_mapObjIso F (resolutionData G X)).hom ≫
    SimplicialObject.Data.toSimplicialNatTrans (f.resolutionDataComparison X)

/-- In simplicial degree `n`, the comparison of the resolutions is the comparison on the
power `n + 1`. -/
@[simp]
theorem resolutionSimplicialComparison_app (X : C) (n : ℕ) :
    (f.resolutionSimplicialComparison X).app (Opposite.op ⦋n⦌) =
      (f.powerComparison (n + 1)).app X := by
  let α := (SimplicialObject.Data.toSimplicialObject_mapObjIso F (resolutionData G X)).hom
  let β := SimplicialObject.Data.toSimplicialNatTrans (f.resolutionDataComparison X)
  have hc := NatTrans.comp_app α β (Opposite.op ⦋n⦌)
  have hα := SimplicialObject.Data.toSimplicialObject_mapObjIso_hom_app_mk
    F (resolutionData G X) n
  have hβ := SimplicialObject.Data.toSimplicialNatTrans_app_mk
    (f.resolutionDataComparison X) n
  exact hc.trans ((congrArg (fun m => m ≫ β.app (Opposite.op ⦋n⦌)) hα).trans
    ((Category.id_comp _).trans hβ))

/-- The original augmentation comparison follows from whole simplicial naturality and the counit law. -/
@[reassoc]
theorem resolutionSimplicialComparison_augmentation_app (X : C) (n : ℕ) :
    (f.resolutionSimplicialComparison X).app (Opposite.op ⦋n⦌) ≫
        (resolutionAugmented H (F.obj X)).hom.app (Opposite.op ⦋n⦌) =
      F.map ((resolutionAugmented G X).hom.app (Opposite.op ⦋n⦌)) := by
  let θ : ⦋0⦌ ⟶ ⦋n⦌ := ⦋0⦌.const ⦋n⦌ 0
  have hG := (resolutionAugmented G X).hom.naturality θ.op
  have hH := (resolutionAugmented H (F.obj X)).hom.naturality θ.op
  have hF := (f.resolutionSimplicialComparison X).naturality θ.op
  change (resolutionAugmented G X).left.map θ.op ≫
      (resolutionAugmented G X).hom.app (Opposite.op ⦋0⦌) =
    (resolutionAugmented G X).hom.app (Opposite.op ⦋n⦌) ≫ 𝟙 X at hG
  change (resolutionAugmented H (F.obj X)).left.map θ.op ≫
      (resolutionAugmented H (F.obj X)).hom.app (Opposite.op ⦋0⦌) =
    (resolutionAugmented H (F.obj X)).hom.app (Opposite.op ⦋n⦌) ≫ 𝟙 (F.obj X) at hH
  rw [resolutionAugmented_hom_zero] at hG hH
  have hG' := hG.trans (Category.comp_id _)
  have hH' := hH.trans (Category.comp_id _)
  clear hG hH
  have hG : (resolutionBar G X).map θ.op ≫ G.ε.app X =
      (resolutionAugmented G X).hom.app (Opposite.op ⦋n⦌) := by
    cases resolutionAugmented_left G X
    cases resolutionAugmented_point G X
    exact hG'
  have hH : (resolutionBar H (F.obj X)).map θ.op ≫ H.ε.app (F.obj X) =
      (resolutionAugmented H (F.obj X)).hom.app (Opposite.op ⦋n⦌) := by
    cases resolutionAugmented_left H (F.obj X)
    cases resolutionAugmented_point H (F.obj X)
    exact hH'

  change F.map ((resolutionBar G X).map θ.op) ≫
      (f.resolutionSimplicialComparison X).app (Opposite.op ⦋0⦌) =
    (f.resolutionSimplicialComparison X).app (Opposite.op ⦋n⦌) ≫
      (resolutionBar H (F.obj X)).map θ.op at hF
  rw [resolutionSimplicialComparison_app] at hF
  have hε : (f.powerComparison 1).app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X) := by
    change (𝟙 (F.obj (G.obj X)) ≫ f.map.app X) ≫ H.ε.app (F.obj X) = F.map (G.ε.app X)
    rw [Category.id_comp]
    exact f.counit X
  exact (congrArg (fun m => (f.resolutionSimplicialComparison X).app (Opposite.op ⦋n⦌) ≫ m) hH.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ H.ε.app (F.obj X)) hF.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun m => F.map ((resolutionBar G X).map θ.op) ≫ m) hε).trans
            ((F.map_comp _ _).symm.trans (congrArg F.map hG))))))

/-- The whole original augmented resolution map is constructed from the intrinsic comonad data. -/
def resolutionAugmentedComparison (X : C) :
    ((SimplicialObject.Augmented.whiskering C D).obj F).obj (resolutionAugmented G X) ⟶
      resolutionAugmented H (F.obj X) where
  left := f.resolutionSimplicialComparison X
  right := 𝟙 (F.obj X)
  w := by
    ext i
    induction i using Opposite.rec with
    | _ i =>
      induction i using SimplexCategory.rec with
      | _ n =>
        change (f.resolutionSimplicialComparison X).app (Opposite.op ⦋n⦌) ≫
            (resolutionAugmented H (F.obj X)).hom.app (Opposite.op ⦋n⦌) =
          (F.map ((resolutionAugmented G X).hom.app (Opposite.op ⦋n⦌)) ≫ 𝟙 _) ≫ 𝟙 _
        rw [Category.comp_id, Category.comp_id]
        exact f.resolutionSimplicialComparison_augmentation_app X n

/-- Original maps of carrier objects commute with the whole actual augmented comparison. -/
@[reassoc]
theorem resolutionAugmentedComparison_naturality {X Y : C} (g : X ⟶ Y) :
    ((SimplicialObject.Augmented.whiskering C D).obj F).map (resolutionHom G g) ≫
        f.resolutionAugmentedComparison Y =
      f.resolutionAugmentedComparison X ≫ resolutionHom H (F.map g) := by
  apply CommaMorphism.ext
  · ext i
    induction i using Opposite.rec with
    | _ i =>
      induction i using SimplexCategory.rec with
      | _ n =>
        change F.map ((resolutionHom G g).left.app (Opposite.op ⦋n⦌)) ≫
            (f.resolutionSimplicialComparison Y).app (Opposite.op ⦋n⦌) =
          (f.resolutionSimplicialComparison X).app (Opposite.op ⦋n⦌) ≫
            (resolutionHom H (F.map g)).left.app (Opposite.op ⦋n⦌)
        rw [resolutionHom_left_app, resolutionHom_left_app,
          resolutionSimplicialComparison_app, resolutionSimplicialComparison_app]
        change F.map ((comonadPow G (n + 1)).map g) ≫
            (f.powerComparison (n + 1)).app Y =
          (f.powerComparison (n + 1)).app X ≫
            (comonadPow H (n + 1)).map (F.map g)
        exact (f.powerComparison (n + 1)).naturality g
  · change F.map g ≫ 𝟙 (F.obj Y) = 𝟙 (F.obj X) ≫ F.map g
    rw [Category.comp_id, Category.id_comp]

/-- The actual augmented-resolution comparisons bundle as a whole natural transformation. -/
def resolutionAugmentedNatTrans :
    resolutionAugmentedFunctor G ⋙ (SimplicialObject.Augmented.whiskering C D).obj F ⟶
      F ⋙ resolutionAugmentedFunctor H where
  app X := f.resolutionAugmentedComparison X
  naturality {X Y} g := f.resolutionAugmentedComparison_naturality g

section Iso

variable [IsIso f.map]

/-- An actual invertible primitive comparison gives invertible iterated power maps. -/
theorem powerComparison_isIso (n : ℕ) (X : C) : IsIso ((f.powerComparison n).app X) := by
  induction n generalizing X with
  | zero => change IsIso (𝟙 (F.obj X)); infer_instance
  | succ n ih =>
    rw [powerComparison_succ]
    letI : IsIso ((f.powerComparison n).app (G.obj X)) := ih (G.obj X)
    infer_instance

/-- The constructed simplicial comparison is an actual isomorphism when its primitive map is. -/
def resolutionSimplicialIso (X : C) : resolutionBar G X ⋙ F ≅ resolutionBar H (F.obj X) := by
  haveI : ∀ i, IsIso ((f.resolutionSimplicialComparison X).app i) := by
    intro i
    induction i using Opposite.rec with
    | _ i =>
      induction i using SimplexCategory.rec with
      | _ n =>
        rw [resolutionSimplicialComparison_app]
        exact f.powerComparison_isIso (n + 1) X
  letI : IsIso (f.resolutionSimplicialComparison X) :=
    NatIso.isIso_of_isIso_app (f.resolutionSimplicialComparison X)
  exact asIso (f.resolutionSimplicialComparison X)

/-- The actual augmented comparison is an isomorphism when its primitive comparison is. -/
def resolutionAugmentedIso (X : C) :
    ((SimplicialObject.Augmented.whiskering C D).obj F).obj (resolutionAugmented G X) ≅
      resolutionAugmented H (F.obj X) := by
  exact Comma.isoMk (f.resolutionSimplicialIso X) (Iso.refl (F.obj X))
    (f.resolutionAugmentedComparison X).w

/-- The actual whole augmented comparison is a natural isomorphism in original carrier maps. -/
def resolutionAugmentedNatIso :
    resolutionAugmentedFunctor G ⋙ (SimplicialObject.Augmented.whiskering C D).obj F ≅
      F ⋙ resolutionAugmentedFunctor H :=
  NatIso.ofComponents (fun X => f.resolutionAugmentedIso X)
    (by intro X Y g; exact f.resolutionAugmentedComparison_naturality g)

end Iso

end FunctorHom

end CategoryTheory.Comonad

end
