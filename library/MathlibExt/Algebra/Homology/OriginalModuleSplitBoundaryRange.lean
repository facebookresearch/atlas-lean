/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalSplitRowBoundaryFormula
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual original module split-boundary primitive and range criteria

The original row section and retraction give a native linear primitive
on the actual kernel endpoint. The native cokernel/range quotient Iso
identifies its actual boundary class. Vanishing and equality of boundary
values are therefore membership criteria in the range of the original
component map, with arbitrary Ring coefficients and independent module
universes. No desired quotient or boundary equality is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R]
  {S₀ S₁ : ShortComplex (ModuleCat.{v} R)}

/-- **Actual original split-row module primitive.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix arbitrary ring $R$ with module universe independent of its ring universe,
original short complexes $S_0,S_1$ in $\operatorname{ModuleCat}_R$,
actual $\psi:S_0\to S_1$ and row splittings $s_0,s_1$.
The native primitive $\rho:\operatorname{ker}\psi_3\to S_1.X_1$ is
$\iota_{\psi_3};s_0.s;\psi_2;s_1.r$, using only the original linear maps.

Source: derived here.
-/
def originalModuleSplitBoundaryPrimitive (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) : kernel ψ.τ₃ ⟶ S₁.X₁ :=
  kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂ ≫ s₁.r

/-- **Actual original module boundary has its native range-quotient chart.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,S_0,S_1,\psi,s_0,s_1,\rho$ as above.
The actual boundary $\partial_\psi:\operatorname{ker}\psi_3\to\operatorname{coker}\psi_1$
followed by native cokernelIsoRangeQuotient is the primitive followed by
the original range quotient $\operatorname{mkQ}_{\operatorname{range}\psi_1}$.

Source: derived here.
-/
theorem originalModuleSplitBoundary_quotient_chart (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact ≫
        (ModuleCat.cokernelIsoRangeQuotient ψ.τ₁).hom =
      originalModuleSplitBoundaryPrimitive ψ s₀ s₁ ≫
        ModuleCat.ofHom ψ.τ₁.hom.range.mkQ := by
  simp only [originalDoubleKernelCokernelBoundary_split_formula,
    originalModuleSplitBoundaryPrimitive, Category.assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom]

/-- **The actual original module boundary is the quotient of its actual primitive.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,S_0,S_1,\psi,s_0,s_1$ as above and the chosen native kernel element $x$.
The actual value satisfies $\partial_\psi(x)=\pi_{\psi_1}(\rho(x))$.

Source: derived here.
-/
theorem originalModuleSplitBoundary_value (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) (x : kernel ψ.τ₃) :
    (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom x =
      (cokernel.π ψ.τ₁).hom ((originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom x) := by
  have h := congrArg (fun q => q.hom x)
    (originalDoubleKernelCokernelBoundary_split_formula ψ s₀ s₁)
  simpa only [originalModuleSplitBoundaryPrimitive, ModuleCat.hom_comp,
    LinearMap.comp_apply] using h

/-- **Actual original boundary vanishing is the primitive's original range-membership criterion.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,S_0,S_1,\psi,s_0,s_1,\rho,\partial_\psi$ as above and
$x\in\operatorname{ker}\psi_3$ in the actual chosen native kernel object.
Then $\partial_\psi(x)=0$ iff $\rho(x)\in\operatorname{range}(\psi_1)$.
The native range quotient and its proved chart give the equivalence.

Source: derived here.
-/
theorem originalModuleSplitBoundary_eq_zero_iff (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) (x : kernel ψ.τ₃) :
    (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom x = 0 ↔
      (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom x ∈ ψ.τ₁.hom.range := by
  let e := ModuleCat.cokernelIsoRangeQuotient ψ.τ₁
  let y := (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom x
  let z := (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom x
  have hc : e.hom.hom y = ψ.τ₁.hom.range.mkQ z := by
    have h := congrArg (fun q => q.hom x) (originalModuleSplitBoundary_quotient_chart ψ s₀ s₁)
    simpa only [e, y, z, ModuleCat.hom_comp, LinearMap.comp_apply] using h
  constructor
  · intro hy
    have hz : ψ.τ₁.hom.range.mkQ z = 0 := by rw [← hc, hy, map_zero]
    change (Submodule.Quotient.mk z : S₁.X₁ ⧸ ψ.τ₁.hom.range) = 0 at hz
    exact Submodule.Quotient.mk_eq_zero.mp hz
  · intro hz
    have hq : ψ.τ₁.hom.range.mkQ z = 0 := by
      change (Submodule.Quotient.mk z : S₁.X₁ ⧸ ψ.τ₁.hom.range) = 0
      exact Submodule.Quotient.mk_eq_zero.mpr hz
    have he : e.hom.hom y = 0 := hc.trans hq
    have hi : e.inv.hom (e.hom.hom y) = y := by
      have h := congrArg (fun q => q.hom y) e.hom_inv_id
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] using h
    have h := congrArg e.inv.hom he
    simpa only [hi, map_zero] using h

/-- **Actual original boundary-value equality is the primitive difference range criterion.**
Local data: $R$ is an arbitrary ring with independent module universe $v$.
The original rows $S_0,S_1$ lie in $\operatorname{ModuleCat}_R^v$ and $\psi:S_0\to S_1$ is actual.
Let $f_i=\psi.\tau_i$, $K_i=\operatorname{ker}f_i$, $L_i=\operatorname{coker}f_i$.
Where supplied, $s_0,s_1$ are actual row splittings, $h_0,h_1$ are original short exactness proofs,
and $\rho=\iota_3;s_0.s;f_2;s_1.r$ gives the native boundary $\partial_\psi=\rho;\pi_1$.

Fix $R,S_0,S_1,\psi,s_0,s_1,\rho,\partial_\psi$ as above and
$x,y\in\operatorname{ker}\psi_3$. Then
$\partial_\psi(x)=\partial_\psi(y)$ iff $\rho(x)-\rho(y)\in\operatorname{range}(\psi_1)$.
The actual native linear maps, original range and chosen kernel object remain explicit.

Source: derived here.
-/
theorem originalModuleSplitBoundary_eq_iff (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) (x y : kernel ψ.τ₃) :
    (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom x =
        (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact).hom y ↔
      (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom x -
          (originalModuleSplitBoundaryPrimitive ψ s₀ s₁).hom y ∈ ψ.τ₁.hom.range := by
  simpa only [map_sub, sub_eq_zero] using
    originalModuleSplitBoundary_eq_zero_iff ψ s₀ s₁ (x - y)

end CategoryTheory.Limits
