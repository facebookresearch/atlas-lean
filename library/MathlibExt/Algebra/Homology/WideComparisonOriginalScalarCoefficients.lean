/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideKernelComparisonRowMaps
public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowMaps
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Original integer coefficients retain scalar maps on the actual comparison rows

Scalar multiples of the original common and family identities satisfy
the original coefficient squares. Kernel-inclusion and quotient-projection
cancellation identify their actual wide maps with the same scalar identity.
An additive functor retains the coefficient on every comparison-row term,
and the native additive homology map retains it on actual row homology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive] {X : C} {Y : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))]

/-- Original scalar coefficients earn the same scalar identity on the actual joint kernel. -/
theorem wideJointKernelMap_scalar_identity (hK : ∀ i, IsLimit (K i)) (n : ℤ) :
    wideJointKernelMap f K f K hK (n • 𝟙 X) (fun i => n • 𝟙 (Y i))
      (by intro i; simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp]) = n • 𝟙 (wideJointKernel f K) := by
  letI := wideJointKernelι_mono f K hK
  apply (cancel_mono (wideJointKernelι f K)).mp
  rw [wideJointKernelMap_ι]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

/-- Additive mapping retains original scalar coefficients on the actual kernel comparison row. -/
theorem wideKernelComparisonRowMap_scalar_identity (hK : ∀ i, IsLimit (K i)) (n : ℤ) :
    wideKernelComparisonRowMap F f K f K hK (n • 𝟙 X) (fun i => n • 𝟙 (Y i))
      (by intro i; simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp]) = n • 𝟙 (wideKernelComparisonRow F f K) := by
  let e₁ : (wideKernelComparisonRow F f K ⟶ wideKernelComparisonRow F f K) →+
      (F.obj (wideJointKernel f K) ⟶ F.obj (wideJointKernel f K)) :=
    AddMonoidHom.mk' (fun a => a.τ₁) (fun _ _ => rfl)
  let e₂ : (wideKernelComparisonRow F f K ⟶ wideKernelComparisonRow F f K) →+
      (F.obj X ⟶ F.obj X) := AddMonoidHom.mk' (fun a => a.τ₂) (fun _ _ => rfl)
  let e₃ : (wideKernelComparisonRow F f K ⟶ wideKernelComparisonRow F f K) →+
      (∏ᶜ (fun i => F.obj (Y i)) ⟶ ∏ᶜ (fun i => F.obj (Y i))) :=
    AddMonoidHom.mk' (fun a => a.τ₃) (fun _ _ => rfl)
  apply ShortComplex.hom_ext
  · change F.map _ = e₁ (n • 𝟙 _)
    rw [e₁.map_zsmul, wideJointKernelMap_scalar_identity, F.map_zsmul, F.map_id]
    all_goals rfl
  · change F.map (n • 𝟙 X) = e₂ (n • 𝟙 _)
    rw [e₂.map_zsmul, F.map_zsmul, F.map_id]
    all_goals rfl
  · change Pi.map (fun i => F.map (n • 𝟙 (Y i))) = e₃ (n • 𝟙 _)
    rw [e₃.map_zsmul]
    change Pi.map (fun i => F.map (n • 𝟙 (Y i))) = n • 𝟙 _
    apply Pi.hom_ext
    intro i
    simp only [Pi.map_π, F.map_zsmul, F.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.comp_id, Category.id_comp]

/-- Native homology retains original integer kernel-row coefficients through additive mapping. -/
theorem wideKernelComparisonHomologyMap_scalar_identity
    [(wideKernelComparisonRow F f K).HasHomology] (hK : ∀ i, IsLimit (K i)) (n : ℤ) :
    ShortComplex.homologyMap (wideKernelComparisonRowMap F f K f K hK
      (n • 𝟙 X) (fun i => n • 𝟙 (Y i))
      (by intro i; simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp])) =
      n • 𝟙 (wideKernelComparisonRow F f K).homology := by
  rw [wideKernelComparisonRowMap_scalar_identity]
  let h : (wideKernelComparisonRow F f K ⟶ wideKernelComparisonRow F f K) →+
      ((wideKernelComparisonRow F f K).homology ⟶ (wideKernelComparisonRow F f K).homology) :=
    AddMonoidHom.mk' ShortComplex.homologyMap (fun a b => ShortComplex.homologyMap_add)
  exact (h.map_zsmul n (𝟙 _)).trans
    (congrArg (fun m => n • m) (ShortComplex.homologyMap_id _))

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))]

/-- Original scalar coefficients retain scalar identity on the actual joint quotient. -/
theorem wideJointCokernelMap_scalar_identity (hQ : ∀ i, IsColimit (Q i)) (n : ℤ) :
    wideJointCokernelMap f Q f Q hQ (fun i => n • 𝟙 (Y i)) (n • 𝟙 X)
      (by intro i; simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp]) = n • 𝟙 (wideJointCokernel f Q) := by
  letI := wideJointCokernelπ_epi f Q hQ
  apply (cancel_epi (wideJointCokernelπ f Q)).mp
  rw [wideJointCokernelπ_map]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

/-- Additive mapping retains original scalar coefficients on the actual quotient row. -/
theorem wideCokernelComparisonRowMap_scalar_identity (hQ : ∀ i, IsColimit (Q i)) (n : ℤ) :
    wideCokernelComparisonRowMap F f Q f Q hQ (fun i => n • 𝟙 (Y i)) (n • 𝟙 X)
      (by intro i; simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp]) = n • 𝟙 (wideCokernelComparisonRow F f Q) := by
  let e₁ : (wideCokernelComparisonRow F f Q ⟶ wideCokernelComparisonRow F f Q) →+
      (∐ (fun i => F.obj (Y i)) ⟶ ∐ (fun i => F.obj (Y i))) :=
    AddMonoidHom.mk' (fun a => a.τ₁) (fun _ _ => rfl)
  let e₂ : (wideCokernelComparisonRow F f Q ⟶ wideCokernelComparisonRow F f Q) →+
      (F.obj X ⟶ F.obj X) := AddMonoidHom.mk' (fun a => a.τ₂) (fun _ _ => rfl)
  let e₃ : (wideCokernelComparisonRow F f Q ⟶ wideCokernelComparisonRow F f Q) →+
      (F.obj (wideJointCokernel f Q) ⟶ F.obj (wideJointCokernel f Q)) :=
    AddMonoidHom.mk' (fun a => a.τ₃) (fun _ _ => rfl)
  apply ShortComplex.hom_ext
  · change Sigma.map (fun i => F.map (n • 𝟙 (Y i))) = e₁ (n • 𝟙 _)
    rw [e₁.map_zsmul]
    change Sigma.map (fun i => F.map (n • 𝟙 (Y i))) = n • 𝟙 _
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_map, F.map_zsmul, F.map_id, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, Category.comp_id, Category.id_comp]
  · change F.map (n • 𝟙 X) = e₂ (n • 𝟙 _)
    rw [e₂.map_zsmul, F.map_zsmul, F.map_id]
    all_goals rfl
  · change F.map _ = e₃ (n • 𝟙 _)
    rw [e₃.map_zsmul, wideJointCokernelMap_scalar_identity, F.map_zsmul, F.map_id]
    all_goals rfl

/-- Native quotient-row homology retains the original integer coefficients. -/
theorem wideCokernelComparisonHomologyMap_scalar_identity
    [(wideCokernelComparisonRow F f Q).HasHomology] (hQ : ∀ i, IsColimit (Q i)) (n : ℤ) :
    ShortComplex.homologyMap (wideCokernelComparisonRowMap F f Q f Q hQ
      (fun i => n • 𝟙 (Y i)) (n • 𝟙 X)
      (by intro i; simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
        Category.comp_id, Category.id_comp])) =
      n • 𝟙 (wideCokernelComparisonRow F f Q).homology := by
  rw [wideCokernelComparisonRowMap_scalar_identity]
  let h : (wideCokernelComparisonRow F f Q ⟶ wideCokernelComparisonRow F f Q) →+
      ((wideCokernelComparisonRow F f Q).homology ⟶ (wideCokernelComparisonRow F f Q).homology) :=
    AddMonoidHom.mk' ShortComplex.homologyMap (fun a b => ShortComplex.homologyMap_add)
  exact (h.map_zsmul n (𝟙 _)).trans
    (congrArg (fun m => n • m) (ShortComplex.homologyMap_id _))

end Cokernel

end CategoryTheory.Limits.JointEquations
