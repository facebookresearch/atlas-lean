/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductDifferenceComparisonPostcomposition
public import MathlibExt.CategoryTheory.Limits.Shapes.ProductDifferenceComparisonKernelStability
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Original kernel lifts for a product-difference comparison

In module categories the product-comparison square gives an actual map
of difference kernels. Its epimorphism condition is exactly the ability
to lift an original target solution through the original product map
while retaining the original source difference equation. A lift of the
underlying product element alone need not have the required zero defect.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.Pi

variable {R S : Type u} [Ring R] [Ring S]

/-- Let f : A → B and g : A' → B' be actual module maps, and let
p,q form the original square f ≫ q = p ≫ g. The native kernel.map
is epi exactly when every original g-kernel element y lifts through p
to an original f-kernel element x. No target model or kernel-isomorphism
outcome is assumed; both equations concern actual elements and maps. -/
private lemma kernelMap_epi_iff_original_lifts
    {A B A' B' : ModuleCat.{v} R} (f : A ⟶ B) (g : A' ⟶ B')
    (p : A ⟶ A') (q : B ⟶ B') (w : f ≫ q = p ≫ g) :
    Epi (kernel.map f g p q w) ↔
      ∀ y : A', g y = 0 → ∃ x : A, f x = 0 ∧ p x = y := by
  rw [ModuleCat.epi_iff_surjective]
  constructor
  · intro h y hy
    let ky : kernel g := (ModuleCat.kernelIsoKer g).inv ⟨y, hy⟩
    obtain ⟨kx, hkx⟩ := h ky
    refine ⟨kernel.ι f kx, ?_, ?_⟩
    · have hz := congrArg (fun a : kernel f ⟶ B => a kx) (kernel.condition f)
      simpa only [ModuleCat.comp_apply] using hz
    · have hι := congrArg (fun a : kernel f ⟶ A' => a kx)
        (kernel.lift_ι g (kernel.ι f ≫ p) (by simp [← w]))
      have hky := congrArg (fun a => a ⟨y, hy⟩) (ModuleCat.kernelIsoKer_inv_kernel_ι g)
      change p (kernel.ι f kx) = y
      change kernel.ι g ((kernel.map f g p q w) kx) = p (kernel.ι f kx) at hι
      rw [hkx] at hι
      exact hι.symm.trans (by simpa only [ky, ModuleCat.comp_apply] using hky)
  · intro h ky
    have hy : g (kernel.ι g ky) = 0 := by
      have hz := congrArg (fun a : kernel g ⟶ B' => a ky) (kernel.condition g)
      simpa only [ModuleCat.comp_apply] using hz
    obtain ⟨x, hx, hp⟩ := h (kernel.ι g ky) hy
    let kx : kernel f := (ModuleCat.kernelIsoKer f).inv ⟨x, hx⟩
    refine ⟨kx, ?_⟩
    apply (ModuleCat.mono_iff_injective (kernel.ι g)).mp inferInstance
    have hι := congrArg (fun a : kernel f ⟶ A' => a kx)
      (kernel.lift_ι g (kernel.ι f ≫ p) (by simp [← w]))
    have hkx := congrArg (fun a => a ⟨x, hx⟩) (ModuleCat.kernelIsoKer_inv_kernel_ι f)
    change kernel.ι g ((kernel.map f g p q w) kx) = p (kernel.ι f kx) at hι
    rw [show kernel.ι f kx = x by simpa only [kx, ModuleCat.comp_apply] using hkx] at hι
    exact hι.trans hp

/-- Let H : ModuleCat R ⥤ ModuleCat S be additive, and let the actual
product comparison of a family X intertwine its original difference δ
with δ_H. The native kernel map is epi exactly when every target
completion element has an original lift x in H(∏X) with Hδ(x)=0 and
π_H(x)=y. This retains the necessary source-difference equation. -/
lemma productDifferenceKernelMap_epi_iff_original_lifts
    (H : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [H.Additive]
    (X : ℕ → ModuleCat.{u} R) [HasProduct X]
    [HasProduct (fun n => H.obj (X n))]
    (b : ∀ n, X (n + 1) ⟶ X n) :
    Epi (kernel.map _ _ (piComparison H X) (piComparison H X)
      (piComparison_reindexedDifference H X Nat.succ b)) ↔
      ∀ y : ∏ᶜ (fun n => H.obj (X n)),
        reindexedDifference (fun n => H.obj (X n)) Nat.succ (fun n => H.map (b n)) y = 0 →
          ∃ x : H.obj (∏ᶜ X), H.map (reindexedDifference X Nat.succ b) x = 0 ∧
            piComparison H X x = y :=
  kernelMap_epi_iff_original_lifts _ _ _ _ _

/-- Let f,g,p,q be an actual square of module maps, with p=q and f,g
endomorphisms. If p is epi and f acts epimorphically on ker p, every
g-kernel element y has an original f-kernel lift. An arbitrary lift x₀
has defect f(x₀) in ker p; lifting that defect along the actual restricted
f and subtracting its inclusion produces the required x. -/
private lemma original_kernel_lifts_of_epic_defect
    {A B : ModuleCat.{v} R} (f : A ⟶ A) (g : B ⟶ B) (p : A ⟶ B)
    (w : f ≫ p = p ≫ g) [Epi p]
    [Epi (kernel.map p p f g w.symm)] :
    ∀ y : B, g y = 0 → ∃ x : A, f x = 0 ∧ p x = y := by
  intro y hy
  obtain ⟨x₀, hx₀⟩ := (ModuleCat.epi_iff_surjective p).mp inferInstance y
  have hf : p (f x₀) = 0 := by
    have hw := congrArg (fun a : A ⟶ B => a x₀) w
    change p (f x₀) = g (p x₀) at hw
    rw [hx₀, hy] at hw
    exact hw
  let defect : kernel p := (ModuleCat.kernelIsoKer p).inv ⟨f x₀, hf⟩
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (kernel.map p p f g w.symm)).mp
    inferInstance defect
  refine ⟨x₀ - kernel.ι p z, ?_, ?_⟩
  · have hi := congrArg (fun a : kernel p ⟶ A => a z)
      (kernel.lift_ι p (kernel.ι p ≫ f) (by simp [w]))
    change kernel.ι p ((kernel.map p p f g w.symm) z) = f (kernel.ι p z) at hi
    have hd := congrArg (fun a => a ⟨f x₀, hf⟩) (ModuleCat.kernelIsoKer_inv_kernel_ι p)
    have hid : kernel.ι p defect = f x₀ := by
      simpa only [defect, ModuleCat.comp_apply] using hd
    rw [hz, hid] at hi
    rw [map_sub, ← hi, sub_self]
  · have hpz := congrArg (fun a : kernel p ⟶ B => a z) (kernel.condition p)
    change p (kernel.ι p z) = 0 at hpz
    rw [map_sub, hx₀, hpz, sub_zero]

/-- For the original family X,b and additive H, suppose the actual
product comparison π_H is epi and its actual kernel difference is epi.
Then the native map of difference kernels is epi. These are primitive
product-lift and defect-correction hypotheses; the conclusion is derived
by correcting an original lift, not supplied as an expected comparison. -/
lemma productDifferenceKernelMap_epi_of_epic_product_and_defect
    (H : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [H.Additive]
    (X : ℕ → ModuleCat.{u} R) [HasProduct X]
    [HasProduct (fun n => H.obj (X n))]
    (b : ∀ n, X (n + 1) ⟶ X n)
    [Epi (piComparison H X)]
    [Epi (productComparisonKernelDifference H X Nat.succ b)] :
    Epi (kernel.map _ _ (piComparison H X) (piComparison H X)
      (piComparison_reindexedDifference H X Nat.succ b)) := by
  apply (productDifferenceKernelMap_epi_iff_original_lifts H X b).mpr
  exact original_kernel_lifts_of_epic_defect _ _ _
    (piComparison_reindexedDifference H X Nat.succ b)

/-- If adjacent original bonds compose to zero and the actual product
comparison π_H is epi, the difference-kernel map is epi. The previous
square-zero defect theorem supplies the correction operator isomorphism,
so no product preservation or coefficient flatness is additionally needed. -/
lemma productDifferenceKernelMap_epi_of_squareZero_and_epic_product
    (H : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [H.Additive]
    (X : ℕ → ModuleCat.{u} R) [HasProduct X]
    [HasProduct (fun n => H.obj (X n))]
    (b : ∀ n, X (n + 1) ⟶ X n) (hb : ∀ n, b (n + 1) ≫ b n = 0)
    [Epi (piComparison H X)] :
    Epi (kernel.map _ _ (piComparison H X) (piComparison H X)
      (piComparison_reindexedDifference H X Nat.succ b)) := by
  letI := productComparisonKernelDifference_squareZero_isIso H X b hb
  apply productDifferenceKernelMap_epi_of_epic_product_and_defect

end ModuleCat
