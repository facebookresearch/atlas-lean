/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductDifferenceComparisonKernelStability
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual range lifts for product-difference cokernel maps

For an original square f;p = p;g, the map of cokernels sends the class
of x to the class of p(x). A class in the kernel is therefore detected
by an actual lift p(x)=g(y), and it is zero exactly when x lies in the
original range of f. These are primitive source/target equations, not
an expected injectivity assumption on a comparison map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.Pi

variable {R : Type u} [Ring R]

private lemma cokernel_projection_zero_iff_range
    {A B : ModuleCat.{v} R} (f : A ⟶ B) (y : B) :
    cokernel.π f y = 0 ↔ y ∈ LinearMap.range f.hom := by
  have h := congrArg (fun g : B ⟶ ModuleCat.of R (B ⧸ LinearMap.range f.hom) => g y)
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom f)
  have hval : (ModuleCat.cokernelIsoRangeQuotient f).hom (cokernel.π f y) =
      (LinearMap.range f.hom).mkQ y := by
    simpa only [ModuleCat.comp_apply] using h
  constructor
  · intro hy
    rw [hy, map_zero] at hval
    exact Submodule.Quotient.mk_eq_zero.mp hval.symm
  · intro hy
    apply (ModuleCat.cokernelIsoRangeQuotient f).toLinearEquiv.injective
    rw [map_zero, hval]
    exact Submodule.Quotient.mk_eq_zero.mpr hy

/-- Let f : A → A, g : B → B and p : A → B form the actual square
f ≫ p = p ≫ g. The native cokernel map kills the original class of x
exactly when p(x) is in the original range of g. The statement uses
the native quotient chart and the original square, not an outcome premise. -/
private lemma cokernelMap_class_zero_iff_original_range
    {A B : ModuleCat.{v} R} (f : A ⟶ A) (g : B ⟶ B) (p : A ⟶ B)
    (w : f ≫ p = p ≫ g) (x : A) :
    cokernel.map f g p p w (cokernel.π f x) = 0 ↔
      p x ∈ LinearMap.range g.hom := by
  have h := congrArg (fun a : A ⟶ cokernel g => a x)
    (cokernel.π_desc f (p ≫ cokernel.π g) (by simp [w]))
  change cokernel.map f g p p w (cokernel.π f x) = cokernel.π g (p x) at h
  rw [h, cokernel_projection_zero_iff_range]

/-- For the same original square, a killed class [x] is zero precisely
when x lies in the original range of f. The criterion for every x is
equivalent to monicity of the native cokernel map, because its original
projection is surjective and its native target is a genuine range quotient. -/
private lemma cokernelMap_mono_iff_original_range_reflection
    {A B : ModuleCat.{v} R} (f : A ⟶ A) (g : B ⟶ B) (p : A ⟶ B)
    (w : f ≫ p = p ≫ g) :
    Mono (cokernel.map f g p p w) ↔
      ∀ x : A, p x ∈ LinearMap.range g.hom → x ∈ LinearMap.range f.hom := by
  rw [ModuleCat.mono_iff_injective]
  constructor
  · intro h x hx
    have hz : cokernel.map f g p p w (cokernel.π f x) =
        cokernel.map f g p p w 0 := by
      rw [map_zero]
      exact (cokernelMap_class_zero_iff_original_range f g p w x).mpr hx
    exact (cokernel_projection_zero_iff_range f x).mp (h hz)
  · intro h u v huv
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (cokernel.π f)).mp inferInstance (u - v)
    have hz : cokernel.map f g p p w (cokernel.π f x) = 0 := by
      rw [hx, map_sub, huv, sub_self]
    have hr := h x ((cokernelMap_class_zero_iff_original_range f g p w x).mp hz)
    have hp := (cokernel_projection_zero_iff_range f x).mpr hr
    rw [hx] at hp
    exact sub_eq_zero.mp hp

/-- Let X,b be the actual sequential family and H additive. The native
cokernel map of the product-comparison square is monic exactly when
every original x whose product-comparison value is a δ_H-boundary is
already an Hδ-boundary. This separates actual range reflection from
mere surjectivity of the product comparison or a flatness premise. -/
lemma productDifferenceCokernelMap_mono_iff_original_boundaries
    {S : Type u} [Ring S]
    (H : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [H.Additive]
    (X : ℕ → ModuleCat.{u} R) [HasProduct X]
    [HasProduct (fun n => H.obj (X n))] (b : ∀ n, X (n + 1) ⟶ X n) :
    Mono (cokernel.map _ _ (piComparison H X) (piComparison H X)
      (piComparison_reindexedDifference H X Nat.succ b)) ↔
      ∀ x : H.obj (∏ᶜ X),
        piComparison H X x ∈ LinearMap.range
          (reindexedDifference (fun n => H.obj (X n)) Nat.succ (fun n => H.map (b n))).hom →
            x ∈ LinearMap.range (H.map (reindexedDifference X Nat.succ b)).hom :=
  cokernelMap_mono_iff_original_range_reflection _ _ _ _


end ModuleCat
