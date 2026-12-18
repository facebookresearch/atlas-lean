/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentImageFiltration

/-!
# Naturality of the spectral abutment image filtration

A morphism of spectral objects induces its literal full-interval cohomology
map on the underlying abutment and the canonical image map at each cut.
The native category of filtered objects supplies composition and identity;
no strictness or invertibility hypothesis is imposed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v w

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} [Preorder I] [OrderBot I] [OrderTop I]
  {Y Z T : SpectralObject C I}

/-- **Full-interval abutment map.** A morphism $f:Y\to Z$ of spectral objects induces
its component $H_Y^n(\bot,\top)\to H_Z^n(\bot,\top)$ on the same full interval.

Source: derived here. -/
def abutmentImageUnderlyingMap (f : Y ⟶ Z) (n : ℤ) :
    Y.stableIntervalAbutment n ⟶ Z.stableIntervalAbutment n :=
  (f.hom n).app (mk₁ (stableIntervalFull : (⊥ : I) ⟶ (⊤ : I)))

/-- **Interval square defining a cut map.** Naturality of $f$ gives a commuting square
between the two maps from the bottom-to-cut interval into the full interval.

Source: derived here. -/
def abutmentImageIntervalSquare (f : Y ⟶ Z) (n : ℤ) (i : I) :
    Arrow.mk (Y.stableIntervalStepToAbutment n i) ⟶
      Arrow.mk (Z.stableIntervalStepToAbutment n i) :=
  Arrow.homMk
    ((f.hom n).app (mk₁ (stableIntervalLeftMiddle i)))
    (abutmentImageUnderlyingMap f n)
    ((f.hom n).naturality
      (homMk₁ (𝟙 (⊥ : I)) (stableIntervalRight i) (by subsingleton))).symm

/-- **Image map at a filtration cut.** The cut map is the canonical map on images
induced by that square of interval-to-abutment maps.

Source: derived here. -/
def abutmentImageCutMap (f : Y ⟶ Z) (n : ℤ) (i : I) :
    (Y.abutmentImageFilteredObject n).filtration.obj i ⟶
      (Z.abutmentImageFilteredObject n).filtration.obj i :=
  image.map (abutmentImageIntervalSquare f n i)

/-- **Cut map inclusion formula.** The cut map followed by the target image inclusion
equals the source inclusion followed by the full-interval abutment map.

Source: derived here. -/
@[reassoc]
theorem abutmentImageCutMap_ι (f : Y ⟶ Z) (n : ℤ) (i : I) :
    abutmentImageCutMap f n i ≫ (Z.abutmentImageFilteredObject n).filtration.ι.app i =
      (Y.abutmentImageFilteredObject n).filtration.ι.app i ≫
        abutmentImageUnderlyingMap f n :=
  image.map_ι (abutmentImageIntervalSquare f n i)

/-- **Filtered abutment morphism.** A spectral-object morphism acts on the image
filtration through its actual full-interval map and the cut image maps.

Source: derived here. -/
def abutmentImageFilteredMap (f : Y ⟶ Z) (n : ℤ) :
    Y.abutmentImageFilteredObject n ⟶ Z.abutmentImageFilteredObject n :=
  FilteredObject.homMk (abutmentImageUnderlyingMap f n)
    (fun i => abutmentImageCutMap f n i) (abutmentImageCutMap_ι f n)

/-- **Underlying map of the filtered morphism.** Forgetting the filtration retains
the original full-interval cohomology map.

Source: derived here. -/
@[simp]
theorem abutmentImageFilteredMap_hom (f : Y ⟶ Z) (n : ℤ) :
    (abutmentImageFilteredMap f n).hom = abutmentImageUnderlyingMap f n := rfl

/-- **Identity on the filtered abutment.** The identity spectral-object morphism acts
as the identity of the image-filtered full-interval object.

Source: derived here. -/
@[simp]
theorem abutmentImageFilteredMap_id (Y : SpectralObject C I) (n : ℤ) :
    abutmentImageFilteredMap (𝟙 Y) n = 𝟙 (Y.abutmentImageFilteredObject n) := by
  apply FilteredObject.hom_ext
  rfl

/-- **Composition on the filtered abutment.** The full-interval image filtration is
functorial under arbitrary spectral-object morphisms.

Source: derived here. -/
@[simp]
theorem abutmentImageFilteredMap_comp (f : Y ⟶ Z) (g : Z ⟶ T) (n : ℤ) :
    abutmentImageFilteredMap (f ≫ g) n =
      abutmentImageFilteredMap f n ≫ abutmentImageFilteredMap g n := by
  apply FilteredObject.hom_ext
  rfl

/-- **Functor to filtered abutment objects.** In each degree $n$, the full-interval
cohomology with its cut-image filtration is a functor of spectral objects.

Source: derived here. -/
def abutmentImageFilteredFunctor (n : ℤ) :
    SpectralObject C I ⥤ FilteredObject C I where
  obj Y := Y.abutmentImageFilteredObject n
  map f := abutmentImageFilteredMap f n
  map_id Y := abutmentImageFilteredMap_id Y n
  map_comp f g := abutmentImageFilteredMap_comp f g n

end CategoryTheory.Abelian.SpectralObject
