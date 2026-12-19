/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.LinearAlgebra.QuotientKernelRangeSquare
public import MathlibExt.Algebra.Homology.OriginalDoubleBoundaryNaturality

/-!
# Actual boundary range charts and coefficient-square naturality

In ModuleCat R, two short exact rows and an actual map between them give the
native boundary from the kernel of the third vertical map to the cokernel of
the first. A commuting coefficient square gives the actual maps between these
kernels and cokernels. Native boundary naturality makes that a square of linear
maps, so its quotient-by-kernel map and range map commute with the native first
isomorphism charts.

The construction keeps the original boundary and all row maps. No boundary
isomorphism, expected range formula or invertibility of coefficient maps is
assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe u v

variable {R : Type u} [Ring R]
  {S₀ S₁ T₀ T₁ : ShortComplex (ModuleCat.{v} R)}
  (ψ : S₀ ⟶ S₁) (φ : T₀ ⟶ T₁)
  (α : S₀ ⟶ T₀) (β : S₁ ⟶ T₁) (w : ψ ≫ β = α ≫ φ)
  (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact)
  (k₀ : T₀.ShortExact) (k₁ : T₁.ShortExact)

/-- **The actual coefficient square gives its original kernel map in degree three.**
Let $R$ be a ring and let $\psi:S_0\to S_1$, $\varphi:T_0\to T_1$ be maps
of short exact rows in $\operatorname{ModuleCat}_R^v$. Actual row maps
$\alpha:S_0\to T_0$ and $\beta:S_1\to T_1$ satisfy
$\psi;\beta=\alpha;\varphi$. The induced map is the native
$\ker\psi_3\to\ker\varphi_3$, without a coefficient-map isomorphism premise.

Source: derived here.
-/
def originalBoundaryCoefficientKernelMap : kernel ψ.τ₃ ⟶ kernel φ.τ₃ :=
  kernel.map ψ.τ₃ φ.τ₃ α.τ₃ β.τ₃
    (by simpa only [ShortComplex.comp_τ₃] using
      congrArg (fun q : S₀ ⟶ T₁ => q.τ₃) w)

/-- **The actual coefficient square gives its original cokernel map in degree one.**
For the same $R,\psi,\varphi,\alpha,\beta,w$, the induced map is the native
$\operatorname{coker}\psi_1\to\operatorname{coker}\varphi_1$.
The source and target coefficient objects are the actual first components.

Source: derived here.
-/
def originalBoundaryCoefficientCokernelMap : cokernel ψ.τ₁ ⟶ cokernel φ.τ₁ :=
  cokernel.map ψ.τ₁ φ.τ₁ α.τ₁ β.τ₁
    (by simpa only [ShortComplex.comp_τ₁] using
      congrArg (fun q : S₀ ⟶ T₁ => q.τ₁) w)

/-- **The original native boundary square is a commuting square of actual linear maps.**
With all four original rows short exact, let $\partial_\psi,\partial_\varphi$
be their native kernel-to-cokernel boundaries. Let $a$ and $b$ be the actual
kernel and cokernel coefficient maps above. Then
$b\circ\partial_\psi=\partial_\varphi\circ a$ in the native ModuleCat carriers.

Source: derived here.
-/
theorem originalBoundaryCoefficient_linear_square :
    (originalBoundaryCoefficientCokernelMap ψ φ α β w).hom.comp
        (originalDoubleKernelCokernelBoundary ψ h₀ h₁).hom =
      (originalDoubleKernelCokernelBoundary φ k₀ k₁).hom.comp
        (originalBoundaryCoefficientKernelMap ψ φ α β w).hom := by
  have h := originalDoubleKernelCokernelBoundary_naturality
    (ψ := ψ) (φ := φ) α β w h₀ h₁ k₀ k₁
  exact congrArg
    (fun q : kernel ψ.τ₃ ⟶ cokernel φ.τ₁ => q.hom) h

/-- **The actual coefficient square maps the quotient by the original boundary kernel.**
For the actual native boundaries $\partial_\psi,\partial_\varphi$, the original
kernel coefficient map induces
$\ker\psi_3/\ker\partial_\psi\to_R\ker\varphi_3/\ker\partial_\varphi$.
Its preservation of the boundary kernel is proved by native naturality.

Source: derived here.
-/
def originalBoundaryKernelQuotientMap :
    (kernel ψ.τ₃ ⧸ (originalDoubleKernelCokernelBoundary ψ h₀ h₁).hom.ker) →ₗ[R]
      kernel φ.τ₃ ⧸ (originalDoubleKernelCokernelBoundary φ k₀ k₁).hom.ker :=
  LinearMap.actualSquareQuotientMap
    (originalDoubleKernelCokernelBoundary ψ h₀ h₁).hom
    (originalDoubleKernelCokernelBoundary φ k₀ k₁).hom
    (originalBoundaryCoefficientKernelMap ψ φ α β w).hom
    (originalBoundaryCoefficientCokernelMap ψ φ α β w).hom
    (originalBoundaryCoefficient_linear_square ψ φ α β w h₀ h₁ k₀ k₁)

/-- **The actual coefficient square maps the original boundary range.**
For the same original rows, the native cokernel coefficient map restricts to
$\operatorname{range}\partial_\psi\to_R\operatorname{range}\partial_\varphi$.
No exactness of a coefficient functor or surjectivity of that map is required.

Source: derived here.
-/
def originalBoundaryRangeMap :
    (originalDoubleKernelCokernelBoundary ψ h₀ h₁).hom.range →ₗ[R]
      (originalDoubleKernelCokernelBoundary φ k₀ k₁).hom.range :=
  LinearMap.actualSquareRangeMap
    (originalDoubleKernelCokernelBoundary ψ h₀ h₁).hom
    (originalDoubleKernelCokernelBoundary φ k₀ k₁).hom
    (originalBoundaryCoefficientKernelMap ψ φ α β w).hom
    (originalBoundaryCoefficientCokernelMap ψ φ α β w).hom
    (originalBoundaryCoefficient_linear_square ψ φ α β w h₀ h₁ k₀ k₁)

/-- **The original boundary quotient chart is natural under actual coefficient squares.**
Let $\partial_\psi,\partial_\varphi$ be the native boundaries of the four short
exact ModuleCat rows above. The native charts
$\ker\psi_3/\ker\partial_\psi\simeq_R\operatorname{range}\partial_\psi$ and
$\ker\varphi_3/\ker\partial_\varphi\simeq_R\operatorname{range}\partial_\varphi$
commute with the actual coefficient quotient and range maps.
This conclusion is derived from the original native boundary square.

Source: derived here.
-/
theorem originalBoundary_quotKerEquivRange_naturality :
    (originalBoundaryRangeMap ψ φ α β w h₀ h₁ k₀ k₁).comp
        (originalDoubleKernelCokernelBoundary ψ h₀ h₁).hom.quotKerEquivRange.toLinearMap =
      (originalDoubleKernelCokernelBoundary φ k₀ k₁).hom.quotKerEquivRange.toLinearMap.comp
        (originalBoundaryKernelQuotientMap ψ φ α β w h₀ h₁ k₀ k₁) :=
  LinearMap.actualSquare_quotKerEquivRange_naturality
    (originalDoubleKernelCokernelBoundary ψ h₀ h₁).hom
    (originalDoubleKernelCokernelBoundary φ k₀ k₁).hom
    (originalBoundaryCoefficientKernelMap ψ φ α β w).hom
    (originalBoundaryCoefficientCokernelMap ψ φ α β w).hom
    (originalBoundaryCoefficient_linear_square ψ φ α β w h₀ h₁ k₀ k₁)

end CategoryTheory
