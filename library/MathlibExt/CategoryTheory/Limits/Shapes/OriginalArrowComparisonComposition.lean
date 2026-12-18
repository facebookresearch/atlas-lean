/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.OriginalArrowKernelCokernelFunctorComparisons

/-!
# Actual identity and composition coherence of native original-arrow comparisons

The native kernel and cokernel comparisons retain zero-preserving
coefficient-functor identity and composition in their two actual
directions. The proof uses native kernel inclusions and cokernel
projections, with no preservation-of-limits premise and no expected
comparison Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u v uD vD uE vE

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]

/-- **Actual native original-arrow kernel comparison is identity for the identity functor.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix category $C$ with zero morphisms and an original arrow $a$ whose kernel exists.
The actual map $\kappa_{1,a}:\operatorname{ker}a\to\operatorname{ker}a$ is the identity.

Source: derived here.
-/
theorem originalArrowKernelComparison_id (a : Arrow C) [HasKernel a.hom] :
    kernelComparison a.hom (𝟭 C) = 𝟙 (kernel a.hom) := by
  apply (cancel_mono (kernel.ι a.hom)).1
  rw [kernelComparison_comp_ι]
  simp only [Functor.id_map, Category.id_comp]

/-- **Actual native original-arrow cokernel comparison is identity for the identity functor.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix $C,a$ as above with an actual cokernel instead.
The native map $\lambda_{1,a}:\operatorname{coker}a\to\operatorname{coker}a$ is identity.

Source: derived here.
-/
theorem originalArrowCokernelComparison_id (a : Arrow C) [HasCokernel a.hom] :
    cokernelComparison a.hom (𝟭 C) = 𝟙 (cokernel a.hom) := by
  apply (cancel_epi (cokernel.π a.hom)).1
  rw [π_comp_cokernelComparison]
  simp only [Functor.id_map, Category.comp_id]

/-- **Actual native original-arrow kernel comparisons compose for arbitrary zero-preserving
functors.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix categories $C,D,E$ with zero morphisms and independent universes, zero-preserving
$F:C\to D$, $G:D\to E$ and original arrow $a$. Assume only the kernels of
$a,F(a),GF(a)$ exist. The actual comparisons satisfy
$\kappa_{F;G,a}=G(\kappa_{F,a});\kappa_{G,F(a)}$.
Neither functor is assumed to preserve kernels or additive structure.

Source: derived here.
-/
theorem originalArrowKernelComparison_comp (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (a : Arrow C)
    [HasKernel a.hom] [HasKernel (F.map a.hom)] [HasKernel (G.map (F.map a.hom))] :
    kernelComparison a.hom (F ⋙ G) =
      G.map (kernelComparison a.hom F) ≫ kernelComparison (F.map a.hom) G := by
  apply (cancel_mono (kernel.ι (G.map (F.map a.hom)))).1
  simp only [Category.assoc, kernelComparison_comp_ι, ← G.map_comp, Functor.comp_map]

/-- **Actual native original-arrow cokernel comparisons compose in their reverse direction.**
Local data: $C,D$ (and $E$ if named) have zero morphisms and independent universes.
Each named functor $F,G$ preserves zero morphisms; $\theta:F\to G$ is arbitrary when named.
For an original arrow $a$, $\kappa_{F,a}$ and $\lambda_{F,a}$ are the native kernel/cokernel
comparisons.

Fix $C,D,E,F,G,a$ as above and assume only the cokernels of $a,F(a),GF(a)$ exist.
The native comparisons satisfy
$\lambda_{F;G,a}=\lambda_{G,F(a)};G(\lambda_{F,a})$,
retaining the reverse direction $\operatorname{coker}(GF(a))\to GF(\operatorname{coker}a)$.
Neither functor is assumed to preserve cokernels.

Source: derived here.
-/
theorem originalArrowCokernelComparison_comp (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (a : Arrow C)
    [HasCokernel a.hom] [HasCokernel (F.map a.hom)] [HasCokernel (G.map (F.map a.hom))] :
    cokernelComparison a.hom (F ⋙ G) =
      cokernelComparison (F.map a.hom) G ≫ G.map (cokernelComparison a.hom F) := by
  apply (cancel_epi (cokernel.π (G.map (F.map a.hom)))).1
  simp only [Category.assoc, π_comp_cokernelComparison_assoc,
    π_comp_cokernelComparison, ← G.map_comp, Functor.comp_map]

end CategoryTheory.Limits
