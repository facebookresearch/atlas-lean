/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonCoefficientTransformationCubes
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Actual original coefficient cubes descend to native comparison-row homology

The native homology map carries both coefficient/natural-transformation
row cubes to the corresponding homology cubes. Every component is the
original native map; the proof uses composition and the earned row cube.
No homology compatibility square or homology isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X X' : C} {Y Y' : I → C}

section Kernel

variable (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  (g : ∀ i, X' ⟶ Y' i) (L : ∀ i, KernelFork (g i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasWidePullback X' (fun i => (L i).pt) (fun i => (L i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => F.obj (Y' i))]
  [HasProduct (fun i => G.obj (Y i))] [HasProduct (fun i => G.obj (Y' i))]
  [(wideKernelComparisonRow F f K).HasHomology]
  [(wideKernelComparisonRow F g L).HasHomology]
  [(wideKernelComparisonRow G f K).HasHomology]
  [(wideKernelComparisonRow G g L).HasHomology]

/-- The earned original kernel coefficient cube retains its actual native homology maps. -/
theorem wideKernelComparisonHomology_coefficient_cube (a : F ⟶ G)
    (hL : ∀ i, IsLimit (L i)) (p : X ⟶ X') (q : ∀ i, Y i ⟶ Y' i)
    (w : ∀ i, f i ≫ q i = p ≫ g i) :
    ShortComplex.homologyMap (wideKernelComparisonRowMap F f K g L hL p q w) ≫
      ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G g L a) =
        ShortComplex.homologyMap (wideKernelComparisonRowTransformation F G f K a) ≫
          ShortComplex.homologyMap (wideKernelComparisonRowMap G f K g L hL p q w) := by
  simpa only [ShortComplex.homologyMap_comp] using
    congrArg ShortComplex.homologyMap
      (wideKernelComparisonRow_coefficient_cube F G f K g L a hL p q w)

end Kernel

section Cokernel

variable (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => F.obj (Y' i))]
  [HasCoproduct (fun i => G.obj (Y i))] [HasCoproduct (fun i => G.obj (Y' i))]
  [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow F g S).HasHomology]
  [(wideCokernelComparisonRow G f Q).HasHomology]
  [(wideCokernelComparisonRow G g S).HasHomology]

/-- The earned original image coefficient cube retains the actual native homology maps. -/
theorem wideCokernelComparisonHomology_coefficient_cube (a : F ⟶ G)
    (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    ShortComplex.homologyMap (wideCokernelComparisonRowMap F f Q g S hQ p q w) ≫
      ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G g S a) =
        ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G f Q a) ≫
          ShortComplex.homologyMap (wideCokernelComparisonRowMap G f Q g S hQ p q w) := by
  simpa only [ShortComplex.homologyMap_comp] using
    congrArg ShortComplex.homologyMap
      (wideCokernelComparisonRow_coefficient_cube F G f Q g S a hQ p q w)

end Cokernel

end CategoryTheory.Limits.JointEquations
