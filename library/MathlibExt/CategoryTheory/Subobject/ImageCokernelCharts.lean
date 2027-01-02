/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Image-filtration cokernels under finite homology charts

Two step images embedded in a common ambient object admit a cokernel comparison
under commuting finite coordinate isomorphisms. The image-step maps need only
have their actual ambient inclusion characteristics. No infinite-page comparison
or identification of the resulting quotient is supplied as a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.Subobject

open Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A commuting finite coordinate square induces the canonical image isomorphism. -/
def imageChartIso {A A' H H' : C} (f : A ⟶ H) (g : A' ⟶ H')
    (e : A ≅ A') (h : H ≅ H') (w : e.hom ≫ g = f ≫ h.hom) :
    image f ≅ image g :=
  (Limits.im (C := C)).mapIso (Arrow.isoMk (f := Arrow.mk f) (g := Arrow.mk g) e h w)

/-- The image chart retains its actual ambient-coordinate map. -/
lemma imageChartIso_hom_ι {A A' H H' : C} (f : A ⟶ H) (g : A' ⟶ H')
    (e : A ≅ A') (h : H ≅ H') (w : e.hom ≫ g = f ≫ h.hom) :
    (imageChartIso f g e h w).hom ≫ image.ι g = image.ι f ≫ h.hom := by
  change image.map ((Arrow.isoMk (f := Arrow.mk f) (g := Arrow.mk g) e h w).hom) ≫
    image.ι g = _
  exact image.map_ι _

variable {A₀ A₁ B₀ B₁ H H' : C}
  (f₀ : A₀ ⟶ H) (f₁ : A₁ ⟶ H) (g₀ : B₀ ⟶ H') (g₁ : B₁ ⟶ H')
  (a : image f₀ ⟶ image f₁) (b : image g₀ ⟶ image g₁)
  (ha : a ≫ image.ι f₁ = image.ι f₀) (hb : b ≫ image.ι g₁ = image.ι g₀)
  (e₀ : A₀ ≅ B₀) (e₁ : A₁ ≅ B₁) (h : H ≅ H')
  (w₀ : e₀.hom ≫ g₀ = f₀ ≫ h.hom) (w₁ : e₁.hom ≫ g₁ = f₁ ≫ h.hom)

include ha hb

/-- The two actual image-step maps commute under their finite charts. -/
lemma imageSteps_chart_square :
    a ≫ (imageChartIso f₁ g₁ e₁ h w₁).hom =
      (imageChartIso f₀ g₀ e₀ h w₀).hom ≫ b := by
  apply (cancel_mono (image.ι g₁)).mp
  calc
    (a ≫ (imageChartIso f₁ g₁ e₁ h w₁).hom) ≫ image.ι g₁ =
        a ≫ (image.ι f₁ ≫ h.hom) := by
      rw [Category.assoc, imageChartIso_hom_ι]
    _ = image.ι f₀ ≫ h.hom := by rw [← Category.assoc, ha]
    _ = (imageChartIso f₀ g₀ e₀ h w₀).hom ≫ image.ι g₀ :=
      (imageChartIso_hom_ι f₀ g₀ e₀ h w₀).symm
    _ = (imageChartIso f₀ g₀ e₀ h w₀).hom ≫ (b ≫ image.ι g₁) := by rw [hb]
    _ = ((imageChartIso f₀ g₀ e₀ h w₀).hom ≫ b) ≫ image.ι g₁ :=
      (Category.assoc _ _ _).symm

/-- Finite charts canonically transport the cokernel of the same image-step inclusion. -/
def imageCokernelIsoOfCharts : cokernel a ≅ cokernel b :=
  cokernel.mapIso (f := a) b (imageChartIso f₀ g₀ e₀ h w₀)
    (imageChartIso f₁ g₁ e₁ h w₁)
    (imageSteps_chart_square (ha := ha) (hb := hb) f₀ f₁ g₀ g₁ a b e₀ e₁ h w₀ w₁)

end CategoryTheory.Subobject
