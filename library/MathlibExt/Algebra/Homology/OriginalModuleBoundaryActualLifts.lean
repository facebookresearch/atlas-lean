/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalModuleSplitBoundaryKernelRange
public import MathlibExt.Algebra.Homology.NativeModuleCokernelRangeReaders
public import MathlibExt.Algebra.Homology.OriginalDoubleKernelCokernelOuterExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual finite original module lifts from boundary and primitive criteria

Native exactness of the original kernel/cokernel boundary sequence
earns actual endpoint lifts. For split original rows, the primitive
range criterion specifies exactly when an endpoint kernel element
lifts through the preceding kernel map. Two such lifts differ by the
original first kernel map. The target class criterion is stated in
the range of the original middle coefficient map, without assuming
any desired lift or global compatible family.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R]
  {S₀ S₁ : ShortComplex (ModuleCat.{v} R)}

private theorem actualModuleCokernelMapValue
    {M₀ M₁ N₀ N₁ : ModuleCat.{v} R} (f : M₀ ⟶ M₁) (g : N₀ ⟶ N₁)
    (p : M₀ ⟶ N₀) (q : M₁ ⟶ N₁) (w : f ≫ q = p ≫ g) (x : M₁) :
    (cokernel.map f g p q w).hom ((cokernel.π f).hom x) =
      (cokernel.π g).hom (q.hom x) := by
  have h := congrArg (fun m => m.hom x)
    (show cokernel.π f ≫ cokernel.map f g p q w = q ≫ cokernel.π g by
      simp only [cokernel.map, cokernel.π_desc])
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h

/-- **Actual original endpoint kernel lift is equivalent to the primitive range criterion.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix arbitrary $R$ with independent module universe, original $\psi:S_0\to S_1$,
row splittings $s_0,s_1$, and $x\in\operatorname{ker}\psi_3$.
Then $\rho(x)\in\operatorname{range}\psi_1$ iff there is an actual
$y\in\operatorname{ker}\psi_2$ with $K(g_0,g_1)(y)=x$.
Native exactness and the original primitive quotient chart construct the lift;
no desired lift is supplied as a premise.

Source: derived here.
-/
theorem originalModuleBoundary_actual_kernel_lift_iff (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) (x : kernel ψ.τ₃) :
    (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom x ∈ ψ.τ₁.hom.range ↔
      ∃ y : kernel ψ.τ₂, (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃).hom y = x := by
  have hE := originalKernelDoubleBoundary_exact ψ s₀.shortExact s₁.shortExact
  constructor
  · intro hx
    exact (ShortComplex.moduleCat_exact_iff.mp hE) x
      ((originalModuleSplitBoundary_eq_zero_iff ψ s₀ s₁ x).mpr hx)
  · rintro ⟨y, rfl⟩
    apply (originalModuleSplitBoundary_eq_zero_iff ψ s₀ s₁ _).mp
    have h := congrArg (fun q => q.hom y)
      (originalKernelMap_comp_doubleBoundary ψ s₀.shortExact s₁.shortExact)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using h

/-- **Two actual original kernel lifts differ by the original first kernel map.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,\psi$ as above and actual short exactness proofs $h_0,h_1$ for both original rows.
For $y,z\in\operatorname{ker}\psi_2$, equality of their original images in
$\operatorname{ker}\psi_3$ is equivalent to
$y-z=K(f_0,f_1)(w)$ for some actual $w\in\operatorname{ker}\psi_1$.
The original kernel-row exactness earns this fibre classification.

Source: derived here.
-/
theorem originalModuleKernelLift_fibre_iff (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) (y z : kernel ψ.τ₂) :
    (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃).hom y =
        (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃).hom z ↔
      ∃ w : kernel ψ.τ₁,
        (kernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂).hom w = y - z := by
  have hE := originalComponentKernelRow_exact ψ h₀ h₁
  constructor
  · intro hyz
    apply (ShortComplex.moduleCat_exact_iff.mp hE) (y - z)
    simp only [map_sub, hyz, sub_self]
  · rintro ⟨w, hw⟩
    have h := congrArg (fun q => q.hom w) (originalComponentKernelRow_zero ψ)
    have hz :
        (kernel.map ψ.τ₂ ψ.τ₃ S₀.g S₁.g ψ.comm₂₃).hom (y - z) = 0 := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hw, ModuleCat.hom_zero,
        LinearMap.zero_apply] using h
    simpa only [map_sub, sub_eq_zero] using hz

/-- **Actual original middle-range criterion constructs a kernel endpoint lifting a target class.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,\psi,s_0,s_1,\rho$ as above and $y\in S_1.X_1$.
Then $S_1.f(y)\in\operatorname{range}\psi_2$ iff some actual
$x\in\operatorname{ker}\psi_3$ has $\rho(x)-y\in\operatorname{range}\psi_1$.
The native boundary exactness constructs $x$, with the actual primitive class representing
the original target quotient. No expected lift or outcome square is a premise.

Source: derived here.
-/
theorem originalModuleBoundary_actual_target_lift_iff (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) (y : S₁.X₁) :
    S₁.f.hom y ∈ ψ.τ₂.hom.range ↔
      ∃ x : kernel ψ.τ₃,
        (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom x - y ∈ ψ.τ₁.hom.range := by
  let f := cokernel.map ψ.τ₁ ψ.τ₂ S₀.f S₁.f ψ.comm₁₂
  have hE := originalDoubleBoundaryCokernel_exact ψ s₀.shortExact s₁.shortExact
  constructor
  · intro hy
    have hz : f.hom ((cokernel.π ψ.τ₁).hom y) = 0 := by
      rw [actualModuleCokernelMapValue]
      exact (nativeModuleCokernelπ_eq_zero_iff_range ψ.τ₂ (S₁.f.hom y)).mpr hy
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff.mp hE)
      ((cokernel.π ψ.τ₁).hom y) hz
    refine ⟨x, (nativeModuleCokernelπ_eq_iff_range ψ.τ₁ _ y).mp ?_⟩
    rw [← originalModuleSplitBoundary_value]
    exact hx
  · rintro ⟨x, hx⟩
    have hclass :
        (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom x =
          (cokernel.π ψ.τ₁).hom y := by
      rw [originalModuleSplitBoundary_value]
      exact (nativeModuleCokernelπ_eq_iff_range ψ.τ₁ _ y).mpr hx
    have h := congrArg (fun q => q.hom x)
      (originalDoubleBoundary_comp_cokernelMap ψ s₀.shortExact s₁.shortExact)
    have hz : f.hom ((cokernel.π ψ.τ₁).hom y) = 0 := by
      simpa only [f, ModuleCat.hom_comp, LinearMap.comp_apply, hclass,
        ModuleCat.hom_zero, LinearMap.zero_apply] using h
    rw [actualModuleCokernelMapValue] at hz
    exact (nativeModuleCokernelπ_eq_zero_iff_range ψ.τ₂ (S₁.f.hom y)).mp hz

end CategoryTheory.Limits
