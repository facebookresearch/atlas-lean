/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalSplitRowBoundaryFormula

/-!
# Actual additive-functor comparison for original split-row boundaries

An arbitrary additive functor carries the original row splittings
to actual target splittings. The derived original split-row boundary
formula then proves the native kernel/cokernel comparison square.
The directions of the two native comparisons are retained, with no
kernel, cokernel or homology preservation or expected boundary equality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]
  {S₀ S₁ : ShortComplex C}

/-- **Actual additive-functor comparison square for original split-row kernel/cokernel boundaries.**
Local data: $C,D$ are abelian with independent universes and $F:C\to D$ is arbitrary additive.
The original map is $\psi:S_0\to S_1$ with actual row splittings $s_0,s_1$.
Their native images under $F$ are actual target splittings.
For $f_i=\psi.\tau_i$, $\kappa_{F,f_3}:F(\operatorname{ker}f_3)\to\operatorname{ker}(Ff_3)$
and $\lambda_{F,f_1}:\operatorname{coker}(Ff_1)\to F(\operatorname{coker}f_1)$ retain native
directions.

Fix abelian $C,D$ with independent universes, arbitrary additive $F:C\to D$, original
$\psi:S_0\to S_1$ and actual row splittings $s_0,s_1$.
The native mapped row splittings give the actual target boundary $\partial_{F\psi}$.
Then $\kappa_{F,f_3};\partial_{F\psi};\lambda_{F,f_1}=F(\partial_\psi)$,
where $f_i=\psi.\tau_i$, $\kappa$ is native kernelComparison and $\lambda$ native
cokernelComparison. No expected comparison Iso or boundary square is an input.

Source: derived here.
-/
theorem originalSplitBoundary_additiveFunctor_square (ψ : S₀ ⟶ S₁)
    (s₀ : S₀.Splitting) (s₁ : S₁.Splitting) :
    kernelComparison ψ.τ₃ F ≫
        originalDoubleKernelCokernelBoundary ((F.mapShortComplex).map ψ)
          (s₀.map F).shortExact (s₁.map F).shortExact ≫
        cokernelComparison ψ.τ₁ F =
      F.map (originalDoubleKernelCokernelBoundary ψ s₀.shortExact s₁.shortExact) := by
  rw [originalDoubleKernelCokernelBoundary_split_formula,
    originalDoubleKernelCokernelBoundary_split_formula]
  simp only [Category.assoc]
  change kernelComparison ψ.τ₃ F ≫ kernel.ι (F.map ψ.τ₃) ≫
      F.map s₀.s ≫ F.map ψ.τ₂ ≫ F.map s₁.r ≫
      cokernel.π (F.map ψ.τ₁) ≫ cokernelComparison ψ.τ₁ F =
    F.map (kernel.ι ψ.τ₃ ≫ s₀.s ≫ ψ.τ₂ ≫ s₁.r ≫ cokernel.π ψ.τ₁)
  simp only [Category.assoc, kernelComparison_comp_ι_assoc,
    π_comp_cokernelComparison, F.map_comp]

end HomologicalComplex
