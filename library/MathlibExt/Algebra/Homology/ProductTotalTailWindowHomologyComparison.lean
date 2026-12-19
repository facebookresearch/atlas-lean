/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalWindowCycleImageTower
public import MathlibExt.Algebra.Homology.ProductTotalNativeTail

/-! # Original tail homology and coherent finite-window leading images -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg

/-- The original full tail projects to each original finite window at the same cutoff. -/
def productTotalTailWindowProjection (p : ℕ) (r : OrderDual ℕ) :
    (productTotalNativeTailFunctor M hneg).obj (p : ℤ) ⟶
      (productTotalWindowComplexFunctor M hneg p).obj r := by
  letI : ∀ n, HasProduct (X n) := fun n => productTotalNatHasProduct M hneg n
  exact countableProductBandProjection K X χ b a hr p (p + (r : ℕ) + 1)

/-- The original tail projections commute with every finite-window restriction. -/
theorem productTotalTailWindowProjection_naturality (p : ℕ)
    {r s : OrderDual ℕ} (f : r ⟶ s) :
    productTotalTailWindowProjection M hneg p r ≫
        (productTotalWindowComplexFunctor M hneg p).map f =
      productTotalTailWindowProjection M hneg p s := by
  letI : ∀ n, HasProduct (X n) := fun n => productTotalNatHasProduct M hneg n
  have h : (s : ℕ) ≤ (r : ℕ) := leOfHom f
  change countableProductBandProjection K X χ b a hr p (p + (r : ℕ) + 1) ≫
      countableProductBandIntervalMap K X χ b a hr
        p (p + (r : ℕ) + 1) (by omega) p (p + (s : ℕ) + 1)
        (by omega) (le_rfl) (by omega) =
    countableProductBandProjection K X χ b a hr p (p + (s : ℕ) + 1)
  rw [countableProductBandIntervalMap_projection]
  have hid : countableProductTailMap K X χ b a hr p p (le_rfl) = 𝟙 _ := by
    apply (cancel_mono (kernel.ι (countableProductPrefixProjection K X χ b a hr p))).1
    rw [countableProductTailMap_ι, Category.id_comp]
  rw [hid, Category.id_comp]

/-- The actual homology maps of the original tail form a cone over finite-window homology. -/
def productTotalTailWindowHomologyCone (p : ℕ) (n : ℤ) :
    Cone (productTotalWindowHomologyFunctor M hneg p n) where
  pt := ((productTotalNativeTailFunctor M hneg).obj (p : ℤ)).homology n
  π :=
    { app := fun r => homologyMap (productTotalTailWindowProjection M hneg p r) n
      naturality := by
        intro r s f
        simp only [Functor.const_map, Category.id_comp]
        symm
        change homologyMap (productTotalTailWindowProjection M hneg p r) n ≫
          homologyMap ((productTotalWindowComplexFunctor M hneg p).map f) n = _
        rw [← homologyMap_comp, productTotalTailWindowProjection_naturality] }

/-- Original full-tail homology maps to the limit of its own finite-window homology tower. -/
def productTotalTailWindowHomologyComparison (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg p n)] :
    ((productTotalNativeTailFunctor M hneg).obj (p : ℤ)).homology n ⟶
      limit (productTotalWindowHomologyFunctor M hneg p n) :=
  limit.lift _ (productTotalTailWindowHomologyCone M hneg p n)

/-- The original-tail comparison has the original finite-window homology maps as components. -/
@[reassoc (attr := simp)]
theorem productTotalTailWindowHomologyComparison_projection (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg p n)] (r : OrderDual ℕ) :
    productTotalTailWindowHomologyComparison M hneg p n ≫
        limit.π (productTotalWindowHomologyFunctor M hneg p n) r =
      homologyMap (productTotalTailWindowProjection M hneg p r) n :=
  limit.lift_π _ _

/-- Every compatible image family lies in the same original leading column. -/
def productTotalWindowImageLimitInclusion (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] :
    limit (productTotalWindowImageFunctor M hneg p n) ⟶
      (productTotalOneBand M hneg p).homology n :=
  limit.π (productTotalWindowImageFunctor M hneg p n) (0 : OrderDual ℕ) ≫
    (productTotalWindowImageInclusion M hneg p n).app (0 : OrderDual ℕ)

/-- Each component of a compatible image family gives the same original leading image. -/
theorem productTotalWindowImageLimitInclusion_component (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] (r : OrderDual ℕ) :
    limit.π (productTotalWindowImageFunctor M hneg p n) r ≫
        (productTotalWindowImageInclusion M hneg p n).app r =
      productTotalWindowImageLimitInclusion M hneg p n := by
  let f : r ⟶ (0 : OrderDual ℕ) :=
    homOfLE (show r ≤ (0 : OrderDual ℕ) from Nat.zero_le (r : ℕ))
  have hi := (productTotalWindowImageInclusion M hneg p n).naturality f
  simp only [Functor.const_map, Category.comp_id] at hi
  rw [← hi, ← Category.assoc, limit.w]
  rfl

/-- The actual coherent image limit embeds in the original leading homology object. -/
instance productTotalWindowImageLimitInclusion_mono (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] :
    Mono (productTotalWindowImageLimitInclusion M hneg p n) := by
  constructor
  intro Z f g h
  apply limit.hom_ext
  intro r
  apply (cancel_mono (Abelian.image.ι
    ((productTotalWindowLeadingHomologyProjection M hneg p n).app r))).1
  simpa only [Category.assoc, productTotalWindowImageLimitInclusion_component] using h

/-- Factors through every original leading image are compatible because the
image inclusions are monic into the same original homology object. -/
def productTotalWindowImageLimitLift (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowImageFunctor M hneg p n)]
    (Z : C) (f : Z ⟶ (productTotalOneBand M hneg p).homology n)
    (g : ∀ r, Z ⟶ (productTotalWindowImageFunctor M hneg p n).obj r)
    (hg : ∀ r, g r ≫ (productTotalWindowImageInclusion M hneg p n).app r = f) :
    Z ⟶ limit (productTotalWindowImageFunctor M hneg p n) :=
  limit.lift _
    { pt := Z
      π :=
        { app := g
          naturality := by
            intro r s a
            simp only [Functor.const_map, Category.id_comp]
            apply (cancel_mono (Abelian.image.ι
              ((productTotalWindowLeadingHomologyProjection M hneg p n).app s))).1
            rw [hg, Category.assoc,
              (productTotalWindowImageInclusion M hneg p n).naturality]
            simp only [Functor.const_map, Category.comp_id, hg] } }

/-- The image-limit lift has exactly the specified original image components. -/
@[reassoc (attr := simp)]
theorem productTotalWindowImageLimitLift_projection (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowImageFunctor M hneg p n)]
    (Z : C) (f : Z ⟶ (productTotalOneBand M hneg p).homology n)
    (g : ∀ r, Z ⟶ (productTotalWindowImageFunctor M hneg p n).obj r)
    (hg : ∀ r, g r ≫ (productTotalWindowImageInclusion M hneg p n).app r = f)
    (r : OrderDual ℕ) :
    productTotalWindowImageLimitLift M hneg p n Z f g hg ≫
        limit.π (productTotalWindowImageFunctor M hneg p n) r = g r :=
  limit.lift_π _ _

/-- The coherent image limit has the intersection universal property inside the
original leading homology object. -/
theorem productTotalWindowImageLimitLift_inclusion (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowImageFunctor M hneg p n)]
    (Z : C) (f : Z ⟶ (productTotalOneBand M hneg p).homology n)
    (g : ∀ r, Z ⟶ (productTotalWindowImageFunctor M hneg p n).obj r)
    (hg : ∀ r, g r ≫ (productTotalWindowImageInclusion M hneg p n).app r = f) :
    productTotalWindowImageLimitLift M hneg p n Z f g hg ≫
        productTotalWindowImageLimitInclusion M hneg p n = f := by
  rw [productTotalWindowImageLimitInclusion, ← Category.assoc,
    productTotalWindowImageLimitLift_projection, hg]

/-- The coherent leading image of original-tail homology is formed using the same
window-to-image projections. -/
def productTotalTailCoherentLeadingImage (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg p n)]
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] :
    ((productTotalNativeTailFunctor M hneg).obj (p : ℤ)).homology n ⟶
      limit (productTotalWindowImageFunctor M hneg p n) :=
  productTotalTailWindowHomologyComparison M hneg p n ≫
    productTotalWindowCoherentImageLift M hneg p n

/-- The coherent image comparison retains the actual finite-window image factorization. -/
@[reassoc (attr := simp)]
theorem productTotalTailCoherentLeadingImage_projection (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg p n)]
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] (r : OrderDual ℕ) :
    productTotalTailCoherentLeadingImage M hneg p n ≫
        limit.π (productTotalWindowImageFunctor M hneg p n) r =
      homologyMap (productTotalTailWindowProjection M hneg p r) n ≫
        (productTotalWindowImageProjection M hneg p n).app r := by
  simp only [productTotalTailCoherentLeadingImage, Category.assoc,
    productTotalWindowCoherentImageLift_projection,
    productTotalTailWindowHomologyComparison_projection_assoc]

/-- The coherent leading image reads as the original tail-to-leading-column homology map. -/
theorem productTotalTailCoherentLeadingImage_inclusion (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg p n)]
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] :
    productTotalTailCoherentLeadingImage M hneg p n ≫
        productTotalWindowImageLimitInclusion M hneg p n =
      homologyMap (productTotalTailWindowProjection M hneg p (0 : OrderDual ℕ)) n := by
  rw [productTotalWindowImageLimitInclusion, ← Category.assoc,
    productTotalTailCoherentLeadingImage_projection]
  simp only [Category.assoc, productTotalWindowImageProjection,
    productTotalWindowImageInclusion, Abelian.image.fac]
  change homologyMap (productTotalTailWindowProjection M hneg p 0) n ≫
    homologyMap ((productTotalWindowLeadingComplexProjection M hneg p).app 0) n = _
  have hzero : (productTotalWindowLeadingComplexProjection M hneg p).app 0 =
      𝟙 (productTotalOneBand M hneg p) := by
    letI : ∀ n, HasProduct (X n) := fun n => productTotalNatHasProduct M hneg n
    exact countableProductBandIntervalMap_id K X χ b a hr p (p + 1) (by omega)
  rw [hzero, homologyMap_id, Category.comp_id]

end HomologicalComplex₂
