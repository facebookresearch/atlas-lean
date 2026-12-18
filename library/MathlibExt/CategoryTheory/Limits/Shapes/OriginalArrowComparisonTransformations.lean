/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.OriginalArrowKernelCokernelFunctorComparisons

/-!
# Actual original-arrow comparisons under noninvertible coefficient transformations

Arbitrary transformations between zero-preserving functors induce
native original-arrow kernel and cokernel maps. They retain the native
comparison maps in the correct two directions. The proof uses only
native kernel inclusions, cokernel projections and transformation
naturality on those original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- **Arbitrary coefficient transformations retain actual original-arrow kernel comparisons.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix categories $C,D$ with zero morphisms and kernels, arbitrary zero-preserving
$F,G:C\to D$, noninvertible $\theta:F\to G$ and original arrow $a$.
The native kernel map induced by $(\theta_{a.left},\theta_{a.right})$ satisfies
$\kappa_{F,a};\operatorname{ker}(\theta_a)
=\theta_{\operatorname{ker}a};\kappa_{G,a}$.
No kernel preservation or transformation Iso is assumed.

Source: derived here.
-/
theorem originalArrowKernelComparison_transformation [HasKernels C] [HasKernels D]
    (θ : F ⟶ G) (a : Arrow C) :
    kernelComparison a.hom F ≫
        kernel.map (F.map a.hom) (G.map a.hom) (θ.app a.left) (θ.app a.right)
          (θ.naturality a.hom) =
      θ.app (kernel a.hom) ≫ kernelComparison a.hom G := by
  apply (cancel_mono (kernel.ι (G.map a.hom))).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι,
    kernelComparison_comp_ι_assoc, kernelComparison_comp_ι]
  exact θ.naturality (kernel.ι a.hom)

/-- **Arbitrary coefficient transformations retain actual original-arrow cokernel comparisons.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix categories $C,D$ with zero morphisms and cokernels, arbitrary zero-preserving
$F,G:C\to D$, noninvertible $\theta:F\to G$ and original arrow $a$.
The native cokernel map induced by $(\theta_{a.left},\theta_{a.right})$ satisfies
$\operatorname{coker}(\theta_a);\lambda_{G,a}
=\lambda_{F,a};\theta_{\operatorname{coker}a}$.
The reverse native comparison direction remains explicit; no inverse is assumed.

Source: derived here.
-/
theorem originalArrowCokernelComparison_transformation [HasCokernels C] [HasCokernels D]
    (θ : F ⟶ G) (a : Arrow C) :
    cokernel.map (F.map a.hom) (G.map a.hom) (θ.app a.left) (θ.app a.right)
        (θ.naturality a.hom) ≫ cokernelComparison a.hom G =
      cokernelComparison a.hom F ≫ θ.app (cokernel a.hom) := by
  apply (cancel_epi (cokernel.π (F.map a.hom))).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    π_comp_cokernelComparison, π_comp_cokernelComparison_assoc]
  exact (θ.naturality (cokernel.π a.hom)).symm

end CategoryTheory.Limits
