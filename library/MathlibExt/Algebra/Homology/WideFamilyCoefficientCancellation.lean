/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideJointKernelCoefficientMaps
public import MathlibExt.Algebra.Homology.WideJointCokernelCoefficientMaps

/-!
# Original common coefficients earn native wide-map cancellation

A monic original common-source coefficient gives a monic joint-kernel map.
An epic common-target coefficient gives an epic joint-quotient map.
An invertible common coefficient and monic target equations or epic source
equations earn the inverse through original wide universality.

Every coefficient square and original kernel or quotient point is retained;
no resulting-map monicity, epicity or Iso is supplied as an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w u v

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X X' : C} {Y Y' : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]

/-- Monicity of the original common coefficient earns monicity of the actual wide-kernel map. -/
theorem wideJointKernelMap_mono (hK : ∀ i, IsLimit (K i)) (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) [Mono p] :
    Mono (wideJointKernelMap f K g L hL p q w) := by
  letI := wideJointKernelι_mono f K hK
  refine ⟨fun {T} a b hab => ?_⟩
  apply (cancel_mono (wideJointKernelι f K)).mp
  apply (cancel_mono p).mp
  have h := congrArg (fun m => m ≫ wideJointKernelι g L) hab
  simpa only [Category.assoc, wideJointKernelMap_ι, wideJointKernelMap_ι_assoc] using h

/-- Actual zero joint-kernel transport is exactly zero of the original restricted common
coefficient. -/
theorem wideJointKernelMap_eq_zero_iff (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i) :
    wideJointKernelMap f K g L hL p q w = 0 ↔ wideJointKernelι f K ≫ p = 0 := by
  letI := wideJointKernelι_mono g L hL
  constructor
  · intro h
    rw [← wideJointKernelMap_ι f K g L hL p q w, h, zero_comp]
  · intro h
    apply (cancel_mono (wideJointKernelι g L)).mp
    simpa only [wideJointKernelMap_ι, zero_comp] using h

/-- An invertible common coefficient and original monic target components earn the native
inverse. -/
theorem wideJointKernelMap_isIso_of_components
    (hK : ∀ i, IsLimit (K i)) (hL : ∀ i, IsLimit (L i))
    (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i) (w : ∀ i, f i ≫ q i = p ≫ g i)
    [IsIso p] (hq : ∀ i, Mono (q i)) : IsIso (wideJointKernelMap f K g L hL p q w) := by
  let a := wideJointKernelLift f K hK (wideJointKernelι g L ≫ inv p)
    (by
      intro i
      letI := hq i
      apply (cancel_mono (q i)).mp
      simp only [Category.assoc, zero_comp]
      rw [w i, IsIso.inv_hom_id_assoc, wideJointKernelι_component])
  refine ⟨a, ?_, ?_⟩
  · apply wideJointKernel_hom_ext f K hK
    change (wideJointKernelMap f K g L hL p q w ≫ a) ≫ wideJointKernelι f K =
      𝟙 _ ≫ wideJointKernelι f K
    simp only [a, Category.assoc, wideJointKernelLift_ι, wideJointKernelMap_ι_assoc,
      IsIso.hom_inv_id, IsIso.hom_inv_id_assoc, Category.comp_id, Category.id_comp]
  · apply wideJointKernel_hom_ext g L hL
    change (a ≫ wideJointKernelMap f K g L hL p q w) ≫ wideJointKernelι g L =
      𝟙 _ ≫ wideJointKernelι g L
    simp only [a, Category.assoc, wideJointKernelMap_ι, wideJointKernelLift_ι_assoc,
      IsIso.inv_hom_id, IsIso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]

/-- Epicity of the original common coefficient earns epicity of the actual wide-quotient map. -/
theorem wideJointCokernelMap_epi (hQ : ∀ i, IsColimit (Q i)) (hS : ∀ i, IsColimit (S i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) [Epi q] :
    Epi (wideJointCokernelMap f Q g S hQ p q w) := by
  letI := wideJointCokernelπ_epi g S hS
  refine ⟨fun {T} a b hab => ?_⟩
  apply (cancel_epi (wideJointCokernelπ g S)).mp
  apply (cancel_epi q).mp
  have h := congrArg (fun m => wideJointCokernelπ f Q ≫ m) hab
  simpa only [Category.assoc, wideJointCokernelπ_map, wideJointCokernelπ_map_assoc] using h

/-- Actual zero joint-quotient transport is exactly zero of the original common coefficient
class. -/
theorem wideJointCokernelMap_eq_zero_iff (hQ : ∀ i, IsColimit (Q i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i) :
    wideJointCokernelMap f Q g S hQ p q w = 0 ↔ q ≫ wideJointCokernelπ g S = 0 := by
  letI := wideJointCokernelπ_epi f Q hQ
  constructor
  · intro h
    rw [← wideJointCokernelπ_map f Q g S hQ p q w, h, comp_zero]
  · intro h
    apply (cancel_epi (wideJointCokernelπ f Q)).mp
    simpa only [wideJointCokernelπ_map, comp_zero] using h

/-- Original epic source components and an invertible common target coefficient earn the inverse. -/
theorem wideJointCokernelMap_isIso_of_components
    (hQ : ∀ i, IsColimit (Q i)) (hS : ∀ i, IsColimit (S i))
    (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X') (w : ∀ i, f i ≫ q = p i ≫ g i)
    [IsIso q] (hp : ∀ i, Epi (p i)) : IsIso (wideJointCokernelMap f Q g S hQ p q w) := by
  let a := wideJointCokernelDesc g S hS (inv q ≫ wideJointCokernelπ f Q)
    (by
      intro i
      letI := hp i
      apply (cancel_epi (p i)).mp
      have h : (p i ≫ g i) ≫ inv q ≫ wideJointCokernelπ f Q = 0 := by
        rw [← w i]
        simp only [Category.assoc, IsIso.hom_inv_id_assoc, wideJointCokernel_component_π]
      simpa only [Category.assoc, comp_zero] using h)
  refine ⟨a, ?_, ?_⟩
  · apply wideJointCokernel_hom_ext f Q hQ
    change wideJointCokernelπ f Q ≫ (wideJointCokernelMap f Q g S hQ p q w ≫ a) =
      wideJointCokernelπ f Q ≫ 𝟙 _
    simp only [a, Category.assoc, wideJointCokernelπ_map_assoc, wideJointCokernelπ_desc,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · apply wideJointCokernel_hom_ext g S hS
    change wideJointCokernelπ g S ≫ (a ≫ wideJointCokernelMap f Q g S hQ p q w) =
      wideJointCokernelπ g S ≫ 𝟙 _
    simp only [a, Category.assoc, wideJointCokernelπ_desc_assoc, wideJointCokernelπ_map,
      IsIso.inv_hom_id_assoc, Category.comp_id]

end Cokernel

end CategoryTheory.Limits.JointEquations

