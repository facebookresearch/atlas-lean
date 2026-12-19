/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceComparisonCanonicalSequences
public import MathlibExt.Algebra.Homology.ShortComplex.ModuleCanonicalSequenceAdditive
public import MathlibExt.Algebra.Homology.ShortComplex.SequenceFunctorComplexShortExact

/-!
# The original source-comparison short exact sequences on complexes

Use arbitrary preadditive C, the actual retract arrow h, Ring A/B,
centralizer coefficients ρ,σ,χ and original v intertwining. The actual
source-comparison arrow functor is additive by postcomposition. The existing
kernel/range and range/cokernel functors therefore assemble short exact
complex sequences on every HomologicalComplex C c.

Native degreewise exactness earns the complex SES. Native homology connecting
maps are natural for every shape relation, and exact coefficient functors
retain actual mapped original SES. C is not assumed abelian or exact.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB uI

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual source-comparison arrow functor preserves sums of target maps.**
For the given preadditive C,h,ρ,σ,χ,hv and f,g:Z→W, both components
are the published opposite-linear postcomposition maps. Their sum formula
is the ordinary preadditive identity x;(f+g)=x;f+x;g. This earns Additive
for the original sourceComparisonModuleArrowFunctor, without extra source exactness.

Source: derived here.
-/
instance sourceComparisonModuleArrowFunctor_additive :
    (sourceComparisonModuleArrowFunctor h ρ σ χ hv).Additive where
  map_add {Z W f g} := by
    apply Arrow.hom_ext
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change x ≫ (f + g) = x ≫ f + x ≫ g
      exact Preadditive.comp_add _ _ _ x f g
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change x ≫ (f + g) = x ≫ f + x ≫ g
      exact Preadditive.comp_add _ _ _ x f g

/-- **The original source-comparison kernel/range sequence functor is additive.**
For actual h,ρ,σ,χ,hv, compose the earned additive original comparison
arrow functor with the existing additive moduleKernelRangeSequenceFunctor.
Every object is the same original canonical kernel/range sequence.

Source: derived here.
-/
instance sourceComparisonKernelRangeSequenceFunctor_additive :
    (sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv).Additive :=
  inferInstanceAs (sourceComparisonModuleArrowFunctor h ρ σ χ hv ⋙
    moduleKernelRangeSequenceFunctor).Additive

/-- **The original source-comparison range/cokernel sequence functor is additive.**
For the same h,ρ,σ,χ,hv, composition with the earned additive original
moduleRangeCokernelSequenceFunctor gives the original quotient sequence functor.
No change of the coefficient order, actual source arrow or quotient model is made.

Source: derived here.
-/
instance sourceComparisonRangeCokernelSequenceFunctor_additive :
    (sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv).Additive :=
  inferInstanceAs (sourceComparisonModuleArrowFunctor h ρ σ χ hv ⋙
    moduleRangeCokernelSequenceFunctor).Additive

variable {ι : Type uI} (c : ComplexShape ι)

/-- **The original comparison kernel/range sequences assemble on any source complex.**
For K:HomologicalComplex C c of arbitrary shape, use the actual three
components of sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv.
The native degreewise short exact criterion applied to the existing objectwise
comparison SES earns short exactness of the assembled complex sequence.

Source: derived here.
-/
theorem sourceComparisonKernelRangeComplex_shortExact (K : HomologicalComplex C c) :
    (sequenceFunctorComplex c
      (sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv) K).ShortExact :=
  sequenceFunctorComplex_shortExact c _
    (sourceComparisonKernelRangeSequence_shortExact h ρ σ χ hv) K

/-- **The original comparison range/cokernel sequences assemble on any source complex.**
For K:HomologicalComplex C c, each degree is the existing original comparison
range/cokernel SES. Earned additivity supplies its square-zero differentials,
and native degreewise exactness earns the actual short exact complex sequence.

Source: derived here.
-/
theorem sourceComparisonRangeCokernelComplex_shortExact (K : HomologicalComplex C c) :
    (sequenceFunctorComplex c
      (sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv) K).ShortExact :=
  sequenceFunctorComplex_shortExact c _
    (sourceComparisonRangeCokernelSequence_shortExact h ρ σ χ hv) K

/-- **Kernel/range homology δ is natural in the original complex maps for every shape.**
For actual f:K→K' and hij:c.Rel i j, the earned kernel/range complex SES
has native δ:Hᵢ(range complex)→Hⱼ(kernel complex). Its square uses the
first and third assembled images of the same f and the same opposite coefficients.

Source: derived here.
-/
theorem sourceComparisonKernelRangeComplex_delta_naturality
    {K K' : HomologicalComplex C c} (f : K ⟶ K')
    (i j : ι) (hij : c.Rel i j) :
    (sourceComparisonKernelRangeComplex_shortExact h ρ σ χ hv c K).δ i j hij ≫
        HomologicalComplex.homologyMap
          (sequenceFunctorComplexMap c
            (sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv) f).τ₁ j =
      HomologicalComplex.homologyMap
          (sequenceFunctorComplexMap c
            (sourceComparisonKernelRangeSequenceFunctor h ρ σ χ hv) f).τ₃ i ≫
        (sourceComparisonKernelRangeComplex_shortExact h ρ σ χ hv c K').δ i j hij :=
  sequenceFunctorComplex_delta_naturality c _
    (sourceComparisonKernelRangeSequence_shortExact h ρ σ χ hv) f i j hij

/-- **Range/cokernel homology δ is natural in the original complex maps for every shape.**
For the actual f and relation hij, the original quotient-complex homology
maps into range-complex homology by native δ. The canonical assembled first
and third components of f obey its native naturality square, without an expected
homology map or a replacement quotient/complex factory.

Source: derived here.
-/
theorem sourceComparisonRangeCokernelComplex_delta_naturality
    {K K' : HomologicalComplex C c} (f : K ⟶ K')
    (i j : ι) (hij : c.Rel i j) :
    (sourceComparisonRangeCokernelComplex_shortExact h ρ σ χ hv c K).δ i j hij ≫
        HomologicalComplex.homologyMap
          (sequenceFunctorComplexMap c
            (sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv) f).τ₁ j =
      HomologicalComplex.homologyMap
          (sequenceFunctorComplexMap c
            (sourceComparisonRangeCokernelSequenceFunctor h ρ σ χ hv) f).τ₃ i ≫
        (sourceComparisonRangeCokernelComplex_shortExact h ρ σ χ hv c K').δ i j hij :=
  sequenceFunctorComplex_delta_naturality c _
    (sourceComparisonRangeCokernelSequence_shortExact h ρ σ χ hv) f i j hij

end CategoryTheory.Limits.WeightedKernel
