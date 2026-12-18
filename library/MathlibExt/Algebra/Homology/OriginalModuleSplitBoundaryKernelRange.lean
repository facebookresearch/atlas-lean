/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalModuleSplitBoundaryRange

/-!
# Actual original split-boundary kernel and surjectivity range criteria

The native module boundary quotient chart identifies its kernel with
the pullback of the original component range under the actual primitive.
It identifies boundary surjectivity with the sum of the primitive range
and original component range being the full original target module.
These are actual submodule criteria, with arbitrary Ring coefficients
and no expected outcome premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R]
  {S₀ S₁ : ShortComplex (ModuleCat.{v} R)}

/-- **Actual original split-boundary kernel is a primitive-range pullback.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix arbitrary $R$ with independent module universe, original $\psi:S_0\to S_1$
and actual row splittings $s_0,s_1$. For the native boundary $\partial_\psi$ and original
primitive $\rho$, the actual submodule satisfies
$\operatorname{ker}(\partial_\psi)=\rho^{-1}(\operatorname{range}\psi_1)$
inside the actual chosen endpoint kernel module.

Source: derived here.
-/
theorem originalModuleSplitBoundary_kernel (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom.ker =
      ψ.τ₁.hom.range.comap (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom := by
  apply Submodule.ext
  intro x
  change (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom x = 0 ↔
    (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom x ∈ ψ.τ₁.hom.range
  exact originalModuleSplitBoundary_eq_zero_iff ψ s₀ s₁ x

/-- **Actual original module quotient chart gives the primitive's exact linear composition.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,\psi,s_0,s_1,\partial_\psi,\rho$ as above and the native cokernel/range Iso $e$.
Then the actual linear maps satisfy
$e^{hom}\circ\partial_\psi=\operatorname{mkQ}_{\operatorname{range}\psi_1}\circ\rho$.
The native module primitive and original component range remain unchanged.

Source: derived here.
-/
theorem originalModuleSplitBoundary_linear_quotient (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    (ModuleCat.cokernelIsoRangeQuotient ψ.τ₁).hom.hom.comp
        (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom =
      ψ.τ₁.hom.range.mkQ.comp (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom := by
  have h := congrArg (fun q => q.hom) (originalModuleSplitBoundary_quotient_chart ψ s₀ s₁)
  simpa only [ModuleCat.hom_comp] using h

/-- **Actual original split-boundary surjectivity is an original range-sum criterion.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,\psi,s_0,s_1,\partial_\psi,\rho$ as above.
The actual native boundary is surjective iff
$\operatorname{range}\psi_1+\operatorname{range}\rho=S_1.X_1$.
The native quotient chart and original submodule map criterion prove this equivalence;
surjectivity is a conclusion criterion, not an assumed expected boundary property.

Source: derived here.
-/
theorem originalModuleSplitBoundary_surjective_iff (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    Function.Surjective (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom ↔
      ψ.τ₁.hom.range ⊔ (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom.range = ⊤ := by
  let e := ModuleCat.cokernelIsoRangeQuotient ψ.τ₁
  let f := (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom
  let g := (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom
  have hs : Function.Surjective f ↔ Function.Surjective (e.hom.hom.comp f) := by
    constructor
    · intro hf
      exact e.toLinearEquiv.surjective.comp hf
    · intro hf y
      obtain ⟨x, hx⟩ := hf (e.hom.hom y)
      exact ⟨x, e.toLinearEquiv.injective hx⟩
  calc
    _ ↔ (e.hom.hom.comp f).range = ⊤ := hs.trans LinearMap.range_eq_top.symm
    _ ↔ (ψ.τ₁.hom.range.mkQ.comp g).range = ⊤ := by
      rw [originalModuleSplitBoundary_linear_quotient]
    _ ↔ g.range.map ψ.τ₁.hom.range.mkQ = ⊤ := by rw [LinearMap.range_comp]
    _ ↔ _ := by rw [Submodule.map_mkQ_eq_top]

end CategoryTheory.Limits
