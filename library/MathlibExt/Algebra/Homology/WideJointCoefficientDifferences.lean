/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelCoefficientMaps
public import MathlibExt.Algebra.Homology.WideJointCokernelCoefficientMaps
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Original compatible coefficient differences act on the actual wide objects

In a preadditive category, zero and differences of the original compatible
coefficient squares induce zero and differences of the actual joint maps.
The laws retain every independent original component. Native mono/epi
universality supplies the proof; no scalar-functor linearity is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type u} [Category.{v} C] [Preadditive C]
  {X X' : C} {Y Y' : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]

/-- Original zero coefficients give the zero map of actual heterogeneous joint kernels. -/
theorem wideJointKernelMap_zero (hL : ∀ i, IsLimit (L i)) :
    wideJointKernelMap f K g L hL 0 (fun i => 0)
      (by intro i; rw [comp_zero, zero_comp]) = 0 := by
  apply wideJointKernel_hom_ext g L hL
  rw [wideJointKernelMap_ι, comp_zero, zero_comp]

/-- Original compatible coefficient differences give the difference of actual joint-kernel maps. -/
theorem wideJointKernelMap_sub (hL : ∀ i, IsLimit (L i))
    (p p' : X ⟶ X') (q q' : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) (w' : ∀ i, f i ≫ q' i = p' ≫ g i) :
    wideJointKernelMap f K g L hL (p - p') (fun i => q i - q' i)
      (by intro i; rw [Preadditive.comp_sub, Preadditive.sub_comp, w i, w' i]) =
        wideJointKernelMap f K g L hL p q w - wideJointKernelMap f K g L hL p' q' w' := by
  apply wideJointKernel_hom_ext g L hL
  simp only [wideJointKernelMap_ι, Preadditive.sub_comp, Preadditive.comp_sub]

/-- Actual equality of original common coefficients detects equality of joint-kernel maps. -/
theorem wideJointKernelMap_eq_of_common (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q q' : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) (w' : ∀ i, f i ≫ q' i = p ≫ g i) :
    wideJointKernelMap f K g L hL p q w = wideJointKernelMap f K g L hL p q' w' := by
  apply wideJointKernel_hom_ext g L hL
  rw [wideJointKernelMap_ι, wideJointKernelMap_ι]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]

/-- Original zero image coefficients give the zero map of actual heterogeneous joint quotients. -/
theorem wideJointCokernelMap_zero (hQ : ∀ i, IsColimit (Q i)) :
    wideJointCokernelMap f Q g S hQ (fun i => 0) 0
      (by intro i; rw [comp_zero, zero_comp]) = 0 := by
  apply wideJointCokernel_hom_ext f Q hQ
  rw [wideJointCokernelπ_map, zero_comp, comp_zero]

/-- Actual compatible image-coefficient differences give the difference of original joint maps. -/
theorem wideJointCokernelMap_sub (hQ : ∀ i, IsColimit (Q i))
    (p p' : ∀ i, Y i ⟶ Y' i) (q q' : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) (w' : ∀ i, f i ≫ q' = p' i ≫ g i) :
    wideJointCokernelMap f Q g S hQ (fun i => p i - p' i) (q - q')
      (by intro i; rw [Preadditive.comp_sub, Preadditive.sub_comp, w i, w' i]) =
        wideJointCokernelMap f Q g S hQ p q w - wideJointCokernelMap f Q g S hQ p' q' w' := by
  apply wideJointCokernel_hom_ext f Q hQ
  simp only [wideJointCokernelπ_map, Preadditive.comp_sub, Preadditive.sub_comp]

/-- Actual equality of original common coefficients detects equality of joint-quotient maps. -/
theorem wideJointCokernelMap_eq_of_common (hQ : ∀ i, IsColimit (Q i))
    (p p' : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) (w' : ∀ i, f i ≫ q = p' i ≫ g i) :
    wideJointCokernelMap f Q g S hQ p q w = wideJointCokernelMap f Q g S hQ p' q w' := by
  apply wideJointCokernel_hom_ext f Q hQ
  rw [wideJointCokernelπ_map, wideJointCokernelπ_map]

end Cokernel

end CategoryTheory.Limits.JointEquations

