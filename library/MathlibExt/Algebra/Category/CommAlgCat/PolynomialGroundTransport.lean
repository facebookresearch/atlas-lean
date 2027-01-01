/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.PolynomialRingArrowFixedGround

/-!
# Canonical polynomial resolutions for original ground-ring squares

An original square between k→A and K→B is transported through the actual
fixed-ground natural isomorphisms and the native ring-arrow resolution
functor. The result is a genuine map between the existing fixed-ground
polynomial models, retaining every original operator and augmentation.

The original augmentation equation determines each level's ground-map
component: the ground components of the two augmentations are identities.
Thus the actual structural square and augmentation square of each level are
conclusions of this construction. No chosen polynomial comparison or
coherence certificate is input. Identity, composition and agreement with
the existing fixed-ground resolution maps are proved from the native
functor and the earned original-carrier natural isomorphism.

The native arrow category uses one stable common carrier universe. The
independent original-universe adapter is PolynomialRingArrow.liftedSquare;
this file works with the actual displayed objects of that common category.
References: Stacks Project 92.6--92.7; Loday 3.5.4 and 3.5.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe w

namespace CommAlgCat.PolynomialGroundTransport

open PolynomialRingArrowFixedGround

variable (k : Type w) [CommRing k] (A : CommAlgCat.{w} k)

/-- The existing fixed-ground polynomial model, retaining its original ring arrows. -/
abbrev arrowResolution : SimplicialObject.Augmented (Arrow CommRingCat.{w}) :=
  ((SimplicialObject.Augmented.whiskering (CommAlgCat.{w} k) (Arrow CommRingCat.{w})).obj
    (toArrow k)).obj (polynomialResolution.{w, 0} k A)

/-- The original augmentation acts identically on its ground ring at every level. -/
@[simp]
theorem arrowResolution_augmentation_ground (i : SimplexCategoryᵒᵖ) :
    ((arrowResolution k A).hom.app i).left = 𝟙 (CommRingCat.of k) := rfl

/-- The earned fixed-ground comparison retains the actual original point. -/
@[simp]
theorem resolutionIso_hom_right :
    (resolutionIso k A).hom.right = 𝟙 ((toArrow k).obj A) := rfl

/-- The inverse comparison also retains that original point, by its actual inverse law. -/
@[simp]
theorem resolutionIso_inv_right :
    (resolutionIso k A).inv.right = 𝟙 ((toArrow k).obj A) := by
  have h := congrArg (fun g => g.right) (resolutionIso k A).inv_hom_id
  change (resolutionIso k A).inv.right ≫ 𝟙 ((toArrow k).obj A) = 𝟙 _ at h
  exact (Category.comp_id _).symm.trans h

/-- At degree zero the constructed comparison is the original identity component. -/
@[simp]
theorem resolutionIso_hom_zero :
    (resolutionIso k A).hom.left.app (op ⦋0⦌) = 𝟙 _ := by
  change ((comonadFunctorHom k).resolutionSimplicialComparison A).app (op ⦋0⦌) = 𝟙 _
  rw [Comonad.FunctorHom.resolutionSimplicialComparison_app,
    Comonad.FunctorHom.powerComparison_succ,
    Comonad.FunctorHom.powerComparison_zero]
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

/-- The actual degree-zero inverse is fixed by the earned whole inverse equation. -/
@[simp]
theorem resolutionIso_inv_zero :
    (resolutionIso k A).inv.left.app (op ⦋0⦌) = 𝟙 _ := by
  have h := congrArg (fun g => g.left.app (op ⦋0⦌)) (resolutionIso k A).hom_inv_id
  change (resolutionIso k A).hom.left.app (op ⦋0⦌) ≫
    (resolutionIso k A).inv.left.app (op ⦋0⦌) = 𝟙 _ at h
  rw [resolutionIso_hom_zero] at h
  exact (Category.id_comp _).symm.trans h

variable {k A} {K : Type w} [CommRing K] {B : CommAlgCat.{w} K}

/-- The genuine existing polynomial-model map of an original ground-ring square. -/
def resolutionMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    arrowResolution k A ⟶ arrowResolution K B :=
  (resolutionIso k A).hom ≫ PolynomialRingArrow.resolutionFunctor.map f ≫
    (resolutionIso K B).inv

/-- The whole augmented construction retains the original ring square at its point. -/
@[simp]
theorem resolutionMap_right (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    (resolutionMap f).right = f := by
  change (𝟙 ((toArrow k).obj A) ≫ f) ≫ (resolutionIso K B).inv.right = f
  have h := resolutionIso_inv_right (k := K) (A := B)
  exact (congrArg (fun g => (𝟙 ((toArrow k).obj A) ≫ f) ≫ g) h).trans
    ((Category.comp_id _).trans (Category.id_comp _))

/-- The augmentation square earns the original ground map at every polynomial level. -/
@[simp]
theorem resolutionMap_ground (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) :
    ((resolutionMap f).left.app i).left = f.left := by
  have h := congrArg (fun g => g.left) (NatTrans.congr_app (resolutionMap f).w i)
  change ((resolutionMap f).left.app i).left ≫ ((arrowResolution K B).hom.app i).left =
    ((arrowResolution k A).hom.app i).left ≫ (resolutionMap f).right.left at h
  rw [arrowResolution_augmentation_ground, resolutionMap_right] at h
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

/-- The actual ring map between the original polynomial levels. -/
def ringMap (f : (toArrow k).obj A ⟶ (toArrow K).obj B) (i : SimplexCategoryᵒᵖ) :
    (polynomialResolution k A).left.obj i →+* (polynomialResolution K B).left.obj i :=
  ((resolutionMap f).left.app i).right.hom

/-- The actual level map respects the original structural ground-ring square. -/
theorem ringMap_ground_commutes (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) :
    (ringMap f i).comp (algebraMap k ((polynomialResolution k A).left.obj i)) =
      (algebraMap K ((polynomialResolution K B).left.obj i)).comp f.left.hom := by
  ext r
  have h := congrArg (fun g => g.hom r) ((resolutionMap f).left.app i).w
  rw [resolutionMap_ground] at h
  exact h.symm

/-- The actual level map respects the original augmentation square. -/
theorem ringMap_augmentation_commutes (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (i : SimplexCategoryᵒᵖ) :
    f.right.hom.comp ((polynomialResolution k A).hom.app i).hom.toRingHom =
      ((polynomialResolution K B).hom.app i).hom.toRingHom.comp (ringMap f i) := by
  ext p
  have h := congrArg (fun g => g.right.hom p)
    (NatTrans.congr_app (resolutionMap f).w i)
  rw [resolutionMap_right] at h
  exact h.symm

/-- Every original simplicial operator commutes with the actual polynomial level maps. -/
theorem ringMap_naturality (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    {i j : SimplexCategoryᵒᵖ} (θ : i ⟶ j) :
    (ringMap f j).comp ((polynomialResolution k A).left.map θ).hom.toRingHom =
      ((polynomialResolution K B).left.map θ).hom.toRingHom.comp (ringMap f i) := by
  ext p
  exact congrArg (fun g => g.right.hom p) ((resolutionMap f).left.naturality θ)

/-- Original identity squares give actual identity maps between the existing models. -/
@[simp]
theorem resolutionMap_id :
    resolutionMap (𝟙 ((toArrow k).obj A)) = 𝟙 (arrowResolution k A) := by
  dsimp only [resolutionMap]
  rw [PolynomialRingArrow.resolutionFunctor.map_id, Category.id_comp]
  exact (resolutionIso k A).hom_inv_id

/-- Original composite squares give actual composites of the existing-model maps. -/
theorem resolutionMap_comp {K' : Type w} [CommRing K'] {C : CommAlgCat.{w} K'}
    (f : (toArrow k).obj A ⟶ (toArrow K).obj B)
    (g : (toArrow K).obj B ⟶ (toArrow K').obj C) :
    resolutionMap (f ≫ g) = resolutionMap f ≫ resolutionMap g := by
  simp only [resolutionMap, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- With fixed ground, the construction is the existing original polynomial-resolution map. -/
theorem resolutionMap_fixed_ground {B : CommAlgCat.{w} k} (g : A ⟶ B) :
    resolutionMap ((toArrow k).map g) =
      ((SimplicialObject.Augmented.whiskering (CommAlgCat.{w} k)
        (Arrow CommRingCat.{w})).obj (toArrow k)).map
          ((polynomialResolutionFunctor k).map g) := by
  change (resolutionComparison k A ≫
    PolynomialRingArrow.resolutionFunctor.map ((toArrow k).map g)) ≫
      (resolutionIso k B).inv = _
  rw [← resolutionComparison_naturality k g, Category.assoc]
  change _ ≫ ((resolutionIso k B).hom ≫ (resolutionIso k B).inv) = _
  rw [Iso.hom_inv_id, Category.comp_id]

/-- The degree-zero map has the original native coefficient/variable formula. -/
theorem ringMap_zero (f : (toArrow k).obj A ⟶ (toArrow K).obj B) :
    ringMap f (op ⦋0⦌) =
      PolynomialRingArrow.polynomialMap f.left.hom (fun a => f.right.hom a) := by
  change (((resolutionIso k A).hom.left.app (op ⦋0⦌) ≫
      (PolynomialRingArrow.resolutionFunctor.map f).left.app (op ⦋0⦌)) ≫
        (resolutionIso K B).inv.left.app (op ⦋0⦌)).right.hom = _
  rw [resolutionIso_hom_zero, resolutionIso_inv_zero]
  let g := (PolynomialRingArrow.resolutionFunctor.map f).left.app (op ⦋0⦌)
  have h : (𝟙 _ ≫ g) ≫ 𝟙 _ = g :=
    (congrArg (fun h => h ≫ 𝟙 _) (Category.id_comp g)).trans (Category.comp_id g)
  exact congrArg (fun g => g.right.hom) h

/-- Package only the original ring maps and their actual structural square. -/
def originalSquare (fk : k →+* K) (fA : A →+* B)
    (h : (algebraMap K B).comp fk = fA.comp (algebraMap k A)) :
    (toArrow k).obj A ⟶ (toArrow K).obj B :=
  Arrow.homMk (CommRingCat.ofHom fk) (CommRingCat.ofHom fA) (by
    apply CommRingCat.hom_ext
    ext r
    exact RingHom.congr_fun h r)

end CommAlgCat.PolynomialGroundTransport

end
