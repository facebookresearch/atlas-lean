/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Detecting a kernel by maps into a product

The kernel of the composite into a product is the intersection of the
kernels of its coordinates. The comparison leaves the original kernel
unchanged precisely when its map out of the original image is monic.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B D : C}

/-- The map out of the image of `f` is monic precisely when composing
`f` with that map leaves its kernel subobject unchanged. -/
theorem mono_image_ι_comp_iff_kernelSubobject_comp_eq (f : A ⟶ B) (g : B ⟶ D) :
    Mono (image.ι f ≫ g) ↔ kernelSubobject (f ≫ g) = kernelSubobject f := by
  let e := factorThruImage f
  let i := image.ι f
  letI : Mono i := inferInstanceAs (Mono (image.ι f))
  have hfac : e ≫ i = f := image.fac f
  constructor
  · intro hm
    letI : Mono (i ≫ g) := hm
    refine le_antisymm (le_kernelSubobject f _ ?_) (kernelSubobject_comp_le f g)
    let k := (kernelSubobject (f ≫ g)).arrow
    have hk : k ≫ (f ≫ g) = 0 := kernelSubobject_arrow_comp (f ≫ g)
    have he : k ≫ e = 0 := by
      apply (cancel_mono (i ≫ g)).1
      rw [Category.assoc k e (i ≫ g), ← Category.assoc e i g, hfac, hk, zero_comp]
    change k ≫ f = 0
    calc
      _ = (k ≫ e) ≫ i :=
        (congrArg (fun t => k ≫ t) hfac.symm).trans (Category.assoc k e i).symm
      _ = _ := by rw [he, zero_comp]
  · intro h
    apply Preadditive.mono_of_cancel_zero
    intro T x hx
    change x ≫ (i ≫ g) = 0 at hx
    let a := pullback.fst x e
    let b := pullback.snd x e
    have w : a ≫ x = b ≫ e := pullback.condition
    letI : Epi e := inferInstanceAs (Epi (factorThruImage f))
    letI : Epi a := inferInstanceAs (Epi (pullback.fst x e))
    have hbg : b ≫ (f ≫ g) = 0 := by
      calc
        _ = (b ≫ e) ≫ (i ≫ g) := by
          rw [Category.assoc b e (i ≫ g), ← Category.assoc e i g, hfac]
        _ = a ≫ (x ≫ (i ≫ g)) :=
          (congrArg (fun t => t ≫ (i ≫ g)) w.symm).trans (Category.assoc a x (i ≫ g))
        _ = _ := by rw [hx, comp_zero]
    have hbf : b ≫ f = 0 := by
      apply (kernelSubobject_factors_iff f b).1
      rw [← h]
      exact kernelSubobject_factors (f ≫ g) b hbg
    have hax : (a ≫ x) ≫ i = 0 := by
      calc
        _ = (b ≫ e) ≫ i := congrArg (fun t => t ≫ i) w
        _ = b ≫ f := (Category.assoc b e i).trans (congrArg (fun t => b ≫ t) hfac)
        _ = _ := hbf
    exact zero_of_epi_comp a (zero_of_comp_mono i hax)

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
  [HasCoproducts.{w} C]

/-- The coordinate kernels intersect in the kernel of the composite
with the product lift. -/
theorem iInf_kernelSubobject_comp_piLift {ι : Type*} {Y : ι → C} [HasProduct Y]
    (f : A ⟶ B) (g : ∀ j, B ⟶ Y j) :
    (⨅ j, kernelSubobject (f ≫ g j)) = kernelSubobject (f ≫ Pi.lift g) := by
  let J := ⨅ j, kernelSubobject (f ≫ g j)
  change J = _
  apply le_antisymm
  · apply le_kernelSubobject
    apply Pi.hom_ext
    intro j
    have hj : J ≤ kernelSubobject (f ≫ g j) :=
      iInf_le (fun j => kernelSubobject (f ≫ g j)) j
    have hz : J.arrow ≫ (f ≫ g j) = 0 := by
      rw [← Subobject.ofLE_arrow hj, Category.assoc, kernelSubobject_arrow_comp, comp_zero]
    simpa only [Category.assoc, Pi.lift_comp_π, zero_comp] using hz
  · apply le_iInf
    intro j
    apply le_kernelSubobject
    have hz := congrArg (fun t => t ≫ Pi.π Y j)
      (kernelSubobject_arrow_comp (f ≫ Pi.lift g))
    simpa only [Category.assoc, Pi.lift_comp_π, zero_comp] using hz

end CategoryTheory.Limits
