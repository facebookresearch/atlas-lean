/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Kernels of homology maps from a common short complex

An epimorphism in the preceding degree permits removal of a boundary after
refinement. A condition on the kernel in the middle degree then compares the
kernels of the induced homology maps.
-/

public section

namespace CategoryTheory.ShortComplex

open CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T U : ShortComplex C}

/-- If `f` is epic in the preceding degree and `g` carries the middle kernel
of `f` into the boundaries of its target, the homology kernel of `f` is
contained in the homology kernel of `g`. -/
theorem kernelSubobject_homologyMap_le_of_middle_kernel
    (f : S ⟶ T) (g : S ⟶ U) [Epi f.τ₁]
    (h : kernel.ι f.τ₂ ≫ g.τ₂ ≫ U.pOpcycles = 0) :
    kernelSubobject (homologyMap f) ≤ kernelSubobject (homologyMap g) := by
  apply le_kernelSubobject
  let γ := (kernelSubobject (homologyMap f)).arrow
  change γ ≫ homologyMap g = 0
  have hγ : γ ≫ homologyMap f = 0 := kernelSubobject_arrow_comp _
  obtain ⟨Z, e, he, z, hz⟩ := surjective_up_to_refinements_of_epi S.homologyπ γ
  have hzF : (z ≫ cyclesMap f) ≫ T.homologyπ = 0 := by
    rw [Category.assoc, ← homologyπ_naturality f, ← Category.assoc, ← hz,
      Category.assoc, hγ, comp_zero]
  obtain ⟨Y, ep, hep, y, hy⟩ :=
    (comp_homologyπ_eq_zero_iff_up_to_refinements (S := T) (z ≫ cyclesMap f)).mp hzF
  obtain ⟨W, u, hu, w, hw⟩ := surjective_up_to_refinements_of_epi f.τ₁ y
  letI : Epi e := he
  letI : Epi ep := hep
  letI : Epi u := hu
  let zz := u ≫ ep ≫ z - w ≫ S.toCycles
  have hBoundary :
      (u ≫ ep ≫ z) ≫ cyclesMap f = (w ≫ S.toCycles) ≫ cyclesMap f := by
    calc
      (u ≫ ep ≫ z) ≫ cyclesMap f = u ≫ (ep ≫ (z ≫ cyclesMap f)) := by
        simp only [Category.assoc]
      _ = u ≫ (y ≫ T.toCycles) := congrArg (fun m => u ≫ m) hy
      _ = (u ≫ y) ≫ T.toCycles := (Category.assoc _ _ _).symm
      _ = (w ≫ f.τ₁) ≫ T.toCycles := congrArg (fun m => m ≫ T.toCycles) hw
      _ = w ≫ f.τ₁ ≫ T.toCycles := Category.assoc _ _ _
      _ = w ≫ S.toCycles ≫ cyclesMap f :=
        congrArg (fun m => w ≫ m) (toCycles_naturality f).symm
      _ = (w ≫ S.toCycles) ≫ cyclesMap f := (Category.assoc _ _ _).symm
  have hzKernel : zz ≫ cyclesMap f = 0 := by
    change ((u ≫ ep ≫ z) - (w ≫ S.toCycles)) ≫ cyclesMap f = 0
    rw [Preadditive.sub_comp, hBoundary, sub_self]
  have hMiddle : (zz ≫ S.iCycles) ≫ f.τ₂ = 0 := by
    rw [Category.assoc, ← cyclesMap_i f, ← Category.assoc, hzKernel, zero_comp]
  let k := kernel.lift f.τ₂ (zz ≫ S.iCycles) hMiddle
  have hk : k ≫ kernel.ι f.τ₂ = zz ≫ S.iCycles := kernel.lift_ι _ _ _
  have hReadout : (zz ≫ S.homologyπ) ≫ homologyMap g = 0 := by
    apply (cancel_mono U.homologyι).1
    have hRead :
        ((zz ≫ S.homologyπ) ≫ homologyMap g) ≫ U.homologyι =
          (zz ≫ S.iCycles) ≫ (g.τ₂ ≫ U.pOpcycles) := by
      simpa only [Category.assoc] using
        congrArg (fun m => zz ≫ m) (π_homologyMap_ι g)
    rw [hRead, ← hk, Category.assoc, h, comp_zero, zero_comp]
  have hRep : zz ≫ S.homologyπ = (u ≫ ep ≫ e) ≫ γ := by
    change ((u ≫ ep ≫ z) - (w ≫ S.toCycles)) ≫ S.homologyπ = _
    simp only [Preadditive.sub_comp, Category.assoc, S.toCycles_comp_homologyπ,
      comp_zero, sub_zero, ← hz]
  rw [hRep] at hReadout
  exact (cancel_epi (u ≫ ep ≫ e)).1
    (by simpa only [Category.assoc, comp_zero] using hReadout)

end CategoryTheory.ShortComplex
