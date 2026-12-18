/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.OriginalArrowKernelCokernelFunctors

/-!
# Actual native functor comparisons of original-arrow kernels and cokernels

For a zero-preserving functor, the native kernel comparison has the
forward image-kernel direction and the native cokernel comparison has
the reverse image-cokernel direction. The existing native commuting
square laws give natural transformations on the original Arrow category.
No additive, exact or kernel/cokernel-preserving functor is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **Actual native original-arrow kernel comparison natural transformation.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix categories $C,D$ with zero morphisms, kernels and independent universes,
and arbitrary zero-preserving $F:C\to D$. Let $K_C,K_D$ be the actual native
kernel functors on original arrows. The native maps form
$K_C;F\to F_{\mathrm{Arrow}};K_D$ with component
$F(\operatorname{ker}a)\to\operatorname{ker}(F(a))$.
Kernel preservation is not assumed.

Source: derived here.
-/
def originalArrowKernelComparisonNatTrans [HasKernels C] [HasKernels D] :
    originalArrowKernelFunctor C ⋙ F ⟶ F.mapArrow ⋙ originalArrowKernelFunctor D :=
  { app := fun a => kernelComparison a.hom F
    naturality := by
      intro a b σ
      change F.map (kernel.map a.hom b.hom σ.left σ.right (Arrow.w σ).symm) ≫
          kernelComparison b.hom F =
        kernelComparison a.hom F ≫
          kernel.map (F.map a.hom) (F.map b.hom) (F.map σ.left) (F.map σ.right)
            (by simpa only [← F.map_comp] using F.congr_map (Arrow.w σ).symm)
      exact (kernelComparison_comp_kernel_map (G := F)
        a.hom b.hom σ.left σ.right (Arrow.w σ).symm).symm }

/-- **Actual original-arrow kernel comparison retains its original inclusion.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix $C,D,F,K_C,K_D$ as above and native original arrow $a$.
The natural component satisfies
$\kappa_a;\iota_{F(a)}=F(\iota_a)$, with both original kernel objects explicit.

Source: derived here.
-/
@[reassoc]
theorem originalArrowKernelComparisonNatTrans_inclusion [HasKernels C] [HasKernels D]
    (a : Arrow C) :
    (originalArrowKernelComparisonNatTrans F).app a ≫ kernel.ι (F.map a.hom) =
      F.map (kernel.ι a.hom) :=
  kernelComparison_comp_ι a.hom F

/-- **Actual native original-arrow cokernel comparison natural transformation.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix categories $C,D$ with zero morphisms, cokernels and independent universes,
and arbitrary zero-preserving $F:C\to D$. Let $L_C,L_D$ be the actual native
cokernel functors. The native maps form
$F_{\mathrm{Arrow}};L_D\to L_C;F$ with component
$\operatorname{coker}(F(a))\to F(\operatorname{coker}a)$.
The reverse direction is retained; no inverse or cokernel preservation is assumed.

Source: derived here.
-/
def originalArrowCokernelComparisonNatTrans [HasCokernels C] [HasCokernels D] :
    F.mapArrow ⋙ originalArrowCokernelFunctor D ⟶ originalArrowCokernelFunctor C ⋙ F :=
  { app := fun a => cokernelComparison a.hom F
    naturality := by
      intro a b σ
      change cokernel.map (F.map a.hom) (F.map b.hom) (F.map σ.left) (F.map σ.right)
          (by simpa only [← F.map_comp] using F.congr_map (Arrow.w σ).symm) ≫
        cokernelComparison b.hom F =
        cokernelComparison a.hom F ≫
          F.map (cokernel.map a.hom b.hom σ.left σ.right (Arrow.w σ).symm)
      exact cokernel_map_comp_cokernelComparison (G := F)
        a.hom b.hom σ.left σ.right (Arrow.w σ).symm }

/-- **Actual original-arrow cokernel comparison retains the original image quotient.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix $C,D,F,L_C,L_D$ as above and native original arrow $a$.
The actual component satisfies
$\pi_{F(a)};\lambda_a=F(\pi_a)$ with both original native cokernel objects explicit.

Source: derived here.
-/
@[reassoc]
theorem originalArrowCokernelComparisonNatTrans_projection [HasCokernels C] [HasCokernels D]
    (a : Arrow C) :
    cokernel.π (F.map a.hom) ≫ (originalArrowCokernelComparisonNatTrans F).app a =
      F.map (cokernel.π a.hom) :=
  π_comp_cokernelComparison a.hom F

end CategoryTheory.Limits
