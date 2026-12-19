/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionSequenceMaps

/-!
# Precise functor directions on the actual composition sequence

A functor preserving zero morphisms compares the kernel row forward and the
cokernel row backward. The individual first-cokernel preservation hypothesis
turns the positive boundary comparison into a forward map of the first
obstruction row. These are maps of the actual composition sequence, without
assuming that the functor preserves that sequence or all finite limits.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Abelian

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **The actual composite-kernel comparison retains the functor composition equation.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms, and
\(f:X\to Y\), \(g:Y\to Z\) be arbitrary. The native kernel comparison
and the actual equation \(F(fg)=F(f)F(g)\) give
\[\kappa_{fg}:F(\ker(fg))\longrightarrow\ker(F(f)F(g)).\]
Its second map is the native kernel map of the identity coefficient square.
No kernel-preservation hypothesis or output isomorphism is assumed.

Source: derived here.
-/
def normCompositeKernelFunctorComparison :
    F.obj (kernel (f ≫ g)) ⟶ kernel (F.map f ≫ F.map g) :=
  kernelComparison (f ≫ g) F ≫
    kernel.map (F.map (f ≫ g)) (F.map f ≫ F.map g) (𝟙 _) (𝟙 _)
      (by simp only [Category.comp_id, Category.id_comp, F.map_comp])

/-- **The actual composite-kernel comparison has the original inclusion characteristic.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and arbitrary
\(f:X\to Y\), \(g:Y\to Z\), the constructed map satisfies
\[\kappa_{fg};\iota_{F(f)F(g)}=F(\iota_{fg}).\]
The equation retains the actual composite morphism and the original kernel coordinate.

Source: derived here.
-/
theorem normCompositeKernelFunctorComparison_inclusion :
    normCompositeKernelFunctorComparison F f g ≫ kernel.ι (F.map f ≫ F.map g) =
      F.map (kernel.ι (f ≫ g)) := by
  rw [normCompositeKernelFunctorComparison, Category.assoc, kernel.map,
    kernel.lift_ι, Category.comp_id, kernelComparison_comp_ι]

/-- **The actual composite-cokernel comparison goes from mapped factors to mapped quotient.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms, and
\(f:X\to Y\), \(g:Y\to Z\) be arbitrary. The native quotient map and
\(F(fg)=F(f)F(g)\) construct
\[\chi_{fg}:\operatorname{coker}(F(f)F(g))\longrightarrow F(\operatorname{coker}(fg)).\]
Its direction is the native cokernel-comparison direction; no preservation
of this cokernel or inverse comparison is assumed.

Source: derived here.
-/
def normCompositeCokernelFunctorComparison :
    cokernel (F.map f ≫ F.map g) ⟶ F.obj (cokernel (f ≫ g)) :=
  cokernel.map (F.map f ≫ F.map g) (F.map (f ≫ g)) (𝟙 _) (𝟙 _)
      (by simp only [Category.comp_id, Category.id_comp, F.map_comp]) ≫
    cokernelComparison (f ≫ g) F

/-- **The backward quotient comparison retains the actual original projection.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and arbitrary
\(f:X\to Y\), \(g:Y\to Z\), the constructed comparison satisfies
\[\pi_{F(f)F(g)};\chi_{fg}=F(\pi_{fg}).\]
This characterizes the map through the existing native epic quotient projection.

Source: derived here.
-/
theorem normCompositeCokernelFunctorComparison_projection :
    cokernel.π (F.map f ≫ F.map g) ≫ normCompositeCokernelFunctorComparison F f g =
      F.map (cokernel.π (f ≫ g)) := by
  rw [normCompositeCokernelFunctorComparison, ← Category.assoc, cokernel.map,
    cokernel.π_desc, Category.id_comp, π_comp_cokernelComparison]

/-- **A functor preserving zero morphisms gives the actual forward kernel-row comparison.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms, and
\(f:X\to Y\), \(g:Y\to Z\) be arbitrary. There is a short-complex morphism
\[F[\ker f\to\ker(fg)\to\ker g]
 \longrightarrow[\ker F(f)\to\ker(F(f)F(g))\to\ker F(g)]\]
whose three components are the actual native kernel comparisons. The two
squares follow from their inclusion characteristics and the functor composition law.

Source: derived here.
-/
def normCompositeKernelRowFunctorComparison :
    (normCompositeKernelRow f g).map F ⟶ normCompositeKernelRow (F.map f) (F.map g) where
  τ₁ := kernelComparison f F
  τ₂ := normCompositeKernelFunctorComparison F f g
  τ₃ := kernelComparison g F
  comm₁₂ := by
    apply (cancel_mono (kernel.ι (F.map f ≫ F.map g))).mp
    change (kernelComparison f F ≫ normCompositeKernelInclusion (F.map f) (F.map g)) ≫
        kernel.ι (F.map f ≫ F.map g) =
      (F.map (normCompositeKernelInclusion f g) ≫
        normCompositeKernelFunctorComparison F f g) ≫ kernel.ι (F.map f ≫ F.map g)
    simp only [Category.assoc, normCompositeKernelInclusion_inclusion,
      normCompositeKernelFunctorComparison_inclusion, kernelComparison_comp_ι]
    rw [← F.map_comp, normCompositeKernelInclusion_inclusion]
  comm₂₃ := by
    apply (cancel_mono (kernel.ι (F.map g))).mp
    change (normCompositeKernelFunctorComparison F f g ≫
        normCompositeKernelMap (F.map f) (F.map g)) ≫ kernel.ι (F.map g) =
      (F.map (normCompositeKernelMap f g) ≫ kernelComparison g F) ≫ kernel.ι (F.map g)
    calc
      (normCompositeKernelFunctorComparison F f g ≫
          normCompositeKernelMap (F.map f) (F.map g)) ≫ kernel.ι (F.map g) =
        (normCompositeKernelFunctorComparison F f g ≫
          kernel.ι (F.map f ≫ F.map g)) ≫ F.map f := by
            rw [Category.assoc, normCompositeKernelMap_inclusion, ← Category.assoc]
      _ = F.map (kernel.ι (f ≫ g)) ≫ F.map f := by
        rw [normCompositeKernelFunctorComparison_inclusion]
      _ = F.map (kernel.ι (f ≫ g) ≫ f) := (F.map_comp _ _).symm
      _ = F.map (normCompositeKernelMap f g ≫ kernel.ι g) := by
        rw [normCompositeKernelMap_inclusion]
      _ = (F.map (normCompositeKernelMap f g) ≫ kernelComparison g F) ≫
          kernel.ι (F.map g) := by
        rw [Category.assoc, kernelComparison_comp_ι, ← F.map_comp]

/-- **A functor preserving zero morphisms gives the actual backward cokernel-row comparison.**
For abelian \(C,D\), zero-preserving \(F:C\to D\), and arbitrary
\(f:X\to Y\), \(g:Y\to Z\), the actual short-complex morphism is
\[[\operatorname{coker}F(f)\to\operatorname{coker}(F(f)F(g))\to\operatorname{coker}F(g)]
 \longrightarrow F[\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g].\]
The components are the native cokernel comparisons. Their projection equations
give the two squares, with no colimit-preservation hypothesis.

Source: derived here.
-/
def normCompositeCokernelRowFunctorComparison :
    normCompositeCokernelRow (F.map f) (F.map g) ⟶ (normCompositeCokernelRow f g).map F where
  τ₁ := cokernelComparison f F
  τ₂ := normCompositeCokernelFunctorComparison F f g
  τ₃ := cokernelComparison g F
  comm₁₂ := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    change cokernel.π (F.map f) ≫
        (cokernelComparison f F ≫ F.map (normCompositeCokernelMap f g)) =
      cokernel.π (F.map f) ≫
        (normCompositeCokernelMap (F.map f) (F.map g) ≫
          normCompositeCokernelFunctorComparison F f g)
    calc
      cokernel.π (F.map f) ≫
          (cokernelComparison f F ≫ F.map (normCompositeCokernelMap f g)) =
        F.map (cokernel.π f ≫ normCompositeCokernelMap f g) := by
          rw [← Category.assoc, π_comp_cokernelComparison, ← F.map_comp]
      _ = F.map g ≫ F.map (cokernel.π (f ≫ g)) := by
        rw [normCompositeCokernelMap_projection, F.map_comp]
      _ = cokernel.π (F.map f) ≫
          (normCompositeCokernelMap (F.map f) (F.map g) ≫
            normCompositeCokernelFunctorComparison F f g) := by
        rw [← Category.assoc, normCompositeCokernelMap_projection, Category.assoc,
          normCompositeCokernelFunctorComparison_projection]
  comm₂₃ := by
    apply (cancel_epi (cokernel.π (F.map f ≫ F.map g))).mp
    change cokernel.π (F.map f ≫ F.map g) ≫
        (normCompositeCokernelFunctorComparison F f g ≫
          F.map (normCompositeCokernelProjection f g)) =
      cokernel.π (F.map f ≫ F.map g) ≫
        (normCompositeCokernelProjection (F.map f) (F.map g) ≫ cokernelComparison g F)
    rw [← Category.assoc, normCompositeCokernelFunctorComparison_projection,
      ← F.map_comp, normCompositeCokernelProjection_projection,
      ← Category.assoc, normCompositeCokernelProjection_projection,
      π_comp_cokernelComparison]

/-- **Individual first-cokernel preservation gives the actual forward obstruction-row map.**
Let \(C,D\) be abelian, \(F:C\to D\) preserve zero morphisms, and
\(f:X\to Y\), \(g:Y\to Z\) be arbitrary. Assume only that \(F\) preserves
the colimit of the individual parallel pair \((f,0)\). Then the actual morphism
\[F[\ker(fg)\to\ker g\to\operatorname{coker}f]
 \longrightarrow[\ker(F(f)F(g))\to\ker F(g)\to\operatorname{coker}F(f)]\]
has the two native kernel comparisons and the preserved-cokernel isomorphism
as components. Its connecting square is the original positive boundary triangle.

Source: derived here.
-/
def normCompositeFirstObstructionFunctorComparison
    [PreservesColimit (parallelPair f 0) F] :
    (normCompositeFirstObstructionRow f g).map F ⟶
      normCompositeFirstObstructionRow (F.map f) (F.map g) where
  τ₁ := normCompositeKernelFunctorComparison F f g
  τ₂ := kernelComparison g F
  τ₃ := (PreservesCokernel.iso F f).hom
  comm₁₂ := (normCompositeKernelRowFunctorComparison F f g).comm₂₃
  comm₂₃ := normCompositeBoundary_functor_triangle f g F

end CategoryTheory.Abelian
