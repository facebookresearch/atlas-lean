/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeneralMotivicBundleThom
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The diagonals of the Thom space of a bundle

Let `p : E ⟶ X` be a bundle with complement `C` of its zero section, and let `Th = E₊ / C₊` be its
Thom space, a quotient of pointed presheaves of simplicial sets. This file constructs the pointed
maps `Th ⟶ X₊ ∧ Th`, `[e] ↦ [p e, [e]]`, and `F ∧ Th ⟶ (F ∧ X₊) ∧ Th`, `[s, [e]] ↦ [[s, p e], [e]]`,
for every pointed space `F`.

The construction uses only the pointed maps `a : C ⟶ E` and `p : E ⟶ B` and the cofiber of `a`.
The first formula sends `C` to the base point, because its second coordinate does, so it descends
to the cofiber. For the second, the product with `F` preserves the pushout that defines the
cofiber, so the formula gives a map on `F × cofiber a`. That map sends both axes to the base point
and therefore descends to the smash product.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory (isTerminalTensorUnit)
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels NisnevichTransferModels MotivicBundleModels
open PointedMotivicModels PointedMotivicQuotients MotivicCohomologyProducts GeneralMotivicBundleThom

section Smash

variable {k : Type} [Field k] {X Y Z : PointedSpaces (k := k)} {A A' : Spaces (k := k)}

-- The constant map to the base point.
private abbrev point (A : Spaces (k := k)) (Y : PointedSpaces (k := k)) : A ⟶ Y.right :=
  isTerminalTensorUnit.from A ≫ Y.hom

private lemma comp_point (u : A' ⟶ A) : u ≫ point A Y = point A' Y := by
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (isTerminalTensorUnit.hom_ext _ _)

-- The map `x ↦ [f x, g x]` to the smash product.
private def smashPair (f : A ⟶ X.right) (g : A ⟶ Y.right) : A ⟶ (smash X Y).right :=
  prod.lift f g ≫ smashQuotient X Y

private lemma comp_smashPair (u : A' ⟶ A) (f : A ⟶ X.right) (g : A ⟶ Y.right) :
    u ≫ smashPair f g = smashPair (u ≫ f) (u ≫ g) := by
  rw [smashPair, smashPair, ← Category.assoc, prod.comp_lift]

private lemma smashPair_point (f : A ⟶ X.right) :
    smashPair f (point A Y) = point A (smash X Y) := by
  have h : prod.lift f (point A Y) = (f ≫ pushout.inl X.hom Y.hom) ≫ wedgeToProduct X Y := by
    rw [Category.assoc, wedgeToProduct, pushout.inl_desc, prod.comp_lift, Category.comp_id,
      comp_point]
  rw [smashPair, h, Category.assoc, smashQuotient, pushout.condition]
  exact comp_point (Y := smash X Y) _

private lemma point_smashPair (g : A ⟶ Y.right) :
    smashPair (point A X) g = point A (smash X Y) := by
  have h : prod.lift (point A X) g = (g ≫ pushout.inr X.hom Y.hom) ≫ wedgeToProduct X Y := by
    rw [Category.assoc, wedgeToProduct, pushout.inr_desc, prod.comp_lift, Category.comp_id,
      comp_point]
  rw [smashPair, h, Category.assoc, smashQuotient, pushout.condition]
  exact comp_point (Y := smash X Y) _

-- A map on the product that sends both axes to the base point descends to the smash product.
private def smashDesc (m : prod X.right Y.right ⟶ Z.right)
    (h : prod.lift (𝟙 _) (point _ Y) ≫ m = point _ Z)
    (h' : prod.lift (point _ X) (𝟙 _) ≫ m = point _ Z) : smash X Y ⟶ Z :=
  Under.homMk (pushout.desc m Z.hom (pushout.hom_ext
    ((pushout.inl_desc_assoc ..).trans (h.trans (comp_point (Y := Z) _).symm))
    ((pushout.inr_desc_assoc ..).trans (h'.trans (comp_point (Y := Z) _).symm))))
    (pushout.inr_desc _ _ _)

variable (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

private lemma fst_productSimplex (x : (X.right.obj U).obj n) (y : (Y.right.obj U).obj n) :
    ((prod.fst (X := X.right) (Y := Y.right)).app U).app n (productSimplex X Y n U x y) = x := by
  rw [productSimplex, ← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply, Category.assoc, asIso_inv]
  exact (whisker_eq _ (inv_prodComparison_map_fst ((evaluation _ SSet.{1}).obj U))).trans
    (prod.lift_fst (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y))

private lemma snd_productSimplex (x : (X.right.obj U).obj n) (y : (Y.right.obj U).obj n) :
    ((prod.snd (X := X.right) (Y := Y.right)).app U).app n (productSimplex X Y n U x y) = y := by
  rw [productSimplex, ← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply, Category.assoc, asIso_inv]
  exact (whisker_eq _ (inv_prodComparison_map_snd ((evaluation _ SSet.{1}).obj U))).trans
    (prod.lift_snd (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y))

private lemma smashPair_app (f : A ⟶ X.right) (g : A ⟶ Y.right) (x : (A.obj U).obj n) :
    ((smashPair f g).app U).app n x =
      smashSection X Y n U ((f.app U).app n x) ((g.app U).app n x) := by
  refine congrArg (((smashQuotient X Y).app U).app n) ?_
  let e := (evaluation (SmoothScheme k)ᵒᵖ SSet.{1}).obj U ⋙ (evaluation _ _).obj n
  refine Concrete.isLimit_ext _ (isLimitOfPreserves e (prodIsProd X.right Y.right)) _ _ ?_
  rintro ⟨_ | _⟩
  · exact (congrArg (fun u ↦ (u.app U).app n x) (prod.lift_fst f g)).trans
      (fst_productSimplex ..).symm
  · exact (congrArg (fun u ↦ (u.app U).app n x) (prod.lift_snd f g)).trans
      (snd_productSimplex ..).symm

end Smash

section Cofiber

variable {k : Type} [Field k] {B C E : PointedSpaces (k := k)} (a : C ⟶ E) (p : E ⟶ B)
  (F : PointedSpaces (k := k)) {A : Spaces (k := k)}

private lemma comp_quotient : a.right ≫ (cofiberQuotient a).right = point C.right (cofiber a) :=
  congrArg Under.Hom.right (cofiberQuotient_comp_zero a)

-- The base point of the cofiber is in the image of the quotient map, since `E` is pointed.
private lemma cofiber_ext {f g : (cofiber a).right ⟶ A}
    (h : (cofiberQuotient a).right ≫ f = (cofiberQuotient a).right ≫ g) : f = g := by
  refine pushout.hom_ext h ?_
  change (cofiber a).hom ≫ f = (cofiber a).hom ≫ g
  rw [← Under.w (cofiberQuotient a), Category.assoc, h, Category.assoc]

-- The map `[e] ↦ [p e, [e]]`.
private def baseDiagonal : cofiber a ⟶ smash B (cofiber a) :=
  Under.homMk (pushout.desc (smashPair p.right (cofiberQuotient a).right)
    (smash B (cofiber a)).hom (by rw [comp_smashPair, comp_quotient, smashPair_point]))
    (pushout.inr_desc _ _ _)

private lemma isPushout_prod :
    IsPushout (prod.map (𝟙 F.right) a.right)
      (prod.map (𝟙 F.right) (isTerminalTensorUnit.from C.right))
      (prod.map (𝟙 F.right) (cofiberQuotient a).right) (prod.map (𝟙 F.right) (cofiber a).hom) :=
  have := FunctorCategory.prod_preservesColimits F.right
  (IsPushout.of_hasPushout a.right (isTerminalTensorUnit.from C.right)).map
    (prod.functor.obj F.right)

-- The map `(s, [e]) ↦ [[s, p e], [e]]`.
private def prodDiagonal :
    prod F.right (cofiber a).right ⟶ (smash (smash F B) (cofiber a)).right :=
  (isPushout_prod a F).desc
    (smashPair (smashPair prod.fst (prod.snd ≫ p.right)) (prod.snd ≫ (cofiberQuotient a).right))
    (point _ _) (by
      rw [comp_smashPair, prod.map_snd_assoc, comp_quotient, comp_point, smashPair_point,
        comp_point])

private lemma lift_prodDiagonal (f : A ⟶ F.right) (g : A ⟶ E.right) :
    prod.lift f (g ≫ (cofiberQuotient a).right) ≫ prodDiagonal a p F =
      smashPair (smashPair f (g ≫ p.right)) (g ≫ (cofiberQuotient a).right) := by
  rw [← Category.comp_id f, ← prod.lift_map, Category.assoc, prodDiagonal, IsPushout.inl_desc,
    comp_smashPair, comp_smashPair, prod.lift_fst, prod.lift_snd_assoc, prod.lift_snd_assoc,
    Category.comp_id]

private lemma lift_point_prodDiagonal (f : A ⟶ F.right) :
    prod.lift f (point A (cofiber a)) ≫ prodDiagonal a p F = point A _ := by
  rw [← Category.comp_id f, ← prod.lift_map, Category.assoc, prodDiagonal, IsPushout.inr_desc,
    comp_point]

private lemma point_prodDiagonal :
    prod.lift (point _ F) (𝟙 _) ≫ prodDiagonal a p F = point (cofiber a).right _ := by
  apply cofiber_ext
  rw [← Category.assoc, prod.comp_lift, comp_point, comp_point, Category.comp_id,
    ← Category.id_comp (cofiberQuotient a).right, lift_prodDiagonal, point_smashPair,
    point_smashPair]

-- The map `[s, [e]] ↦ [[s, p e], [e]]`.
private def paramDiagonal : smash F (cofiber a) ⟶ smash (smash F B) (cofiber a) :=
  smashDesc (prodDiagonal a p F) (lift_point_prodDiagonal a p F _) (point_prodDiagonal a p F)

variable (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

private lemma baseDiagonal_app (e : (E.right.obj U).obj n) :
    ((baseDiagonal a p).right.app U).app n (((cofiberQuotient a).right.app U).app n e) =
      smashSection B (cofiber a) n U ((p.right.app U).app n e)
        (((cofiberQuotient a).right.app U).app n e) := by
  have h : (cofiberQuotient a).right ≫ (baseDiagonal a p).right = smashPair _ _ :=
    pushout.inl_desc _ _ _
  exact (congrArg (fun u ↦ (u.app U).app n e) h).trans (smashPair_app ..)

private lemma paramDiagonal_app (s : (F.right.obj U).obj n) (e : (E.right.obj U).obj n) :
    ((paramDiagonal a p F).right.app U).app n
      (smashSection F (cofiber a) n U s (((cofiberQuotient a).right.app U).app n e)) =
    smashSection (smash F B) (cofiber a) n U
      (smashSection F B n U s ((p.right.app U).app n e))
      (((cofiberQuotient a).right.app U).app n e) := by
  have h : smashQuotient F (cofiber a) ≫ (paramDiagonal a p F).right = prodDiagonal a p F :=
    pushout.inl_desc _ _ _
  have h' : smashPair prod.fst (prod.snd ≫ (cofiberQuotient a).right) ≫
      (paramDiagonal a p F).right = smashPair (smashPair prod.fst (prod.snd ≫ p.right))
        (prod.snd ≫ (cofiberQuotient a).right) := by
    rw [smashPair, Category.assoc, h, lift_prodDiagonal]
  simpa [smashPair_app, fst_productSimplex, snd_productSimplex] using
    congrArg (fun u ↦ (u.app U).app n (productSimplex F E n U s e)) h'

end Cofiber

/-- Construct the native bundle-base and parameterized diagonals on all original simplices. -/
public def native_bundle_thom_diagonals (k : Type) [Field k]
    [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
    (X : SmoothScheme k) (M : X.scheme.left.Modules) (d : ℕ)
    (G : BundleGeometry X M d) : BundleThomDiagonals G where
  baseMap := baseDiagonal (representedMap G.complementInclusion) (representedMap G.projection)
  baseNormalization n U _ := baseDiagonal_app _ _ n U _
  map := paramDiagonal (representedMap G.complementInclusion) (representedMap G.projection)
  normalization F n U s _ := paramDiagonal_app _ _ F n U s _

end WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom
