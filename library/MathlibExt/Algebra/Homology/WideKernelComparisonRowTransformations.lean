/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideFamilyComparisonRows
public import MathlibExt.Algebra.Homology.WideJointKernelCoefficientMaps
public import Mathlib.Algebra.Homology.ShortComplex.Basic

/-!
# Actual natural transformations act on the original wide-kernel comparison rows

A natural transformation between zero-preserving functors acts on the
original mapped wide point, common source and target-family product.
Native naturality earns both actual row squares. Identity and composition
retain the original components, with no given row-isomorphism premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C} (f : ∀ i, X ⟶ Y i) (K : ∀ i, KernelFork (f i))
  [HasWidePullback X (fun i => (K i).pt) (fun i => (K i).ι)]
  [HasProduct (fun i => F.obj (Y i))] [HasProduct (fun i => G.obj (Y i))]

/-- Actual natural-transformation components give the original native kernel comparison-row map. -/
def wideKernelComparisonRowTransformation (a : F ⟶ G) :
    wideKernelComparisonRow F f K ⟶ wideKernelComparisonRow G f K where
  τ₁ := a.app (wideJointKernel f K)
  τ₂ := a.app X
  τ₃ := Pi.map (fun i => a.app (Y i))
  comm₁₂ := (a.naturality (wideJointKernelι f K)).symm
  comm₂₃ := by
    exact (familyProduct_coefficient_square _ _ _ _ (fun i => a.naturality (f i))).symm

/-- The native row transformation retains its actual original wide-point component. -/
theorem wideKernelComparisonRowTransformation_τ₁ (a : F ⟶ G) :
    (wideKernelComparisonRowTransformation F G f K a).τ₁ =
      a.app (wideJointKernel f K) := rfl

/-- The native row transformation retains the actual original common-source component. -/
theorem wideKernelComparisonRowTransformation_τ₂ (a : F ⟶ G) :
    (wideKernelComparisonRowTransformation F G f K a).τ₂ = a.app X := rfl

/-- Actual identity natural transformations give the original identity kernel comparison-row map. -/
theorem wideKernelComparisonRowTransformation_id :
    wideKernelComparisonRowTransformation F F f K (𝟙 F) = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · change Pi.map (fun i => 𝟙 (F.obj (Y i))) = 𝟙 _
    exact Pi.map_id

section Composition

variable (H : C ⥤ D) [Functor.PreservesZeroMorphisms H]
  [HasProduct (fun i => H.obj (Y i))]

/-- Actual original natural-transformation composition is retained on the kernel comparison rows. -/
theorem wideKernelComparisonRowTransformation_comp (a : F ⟶ G) (b : G ⟶ H) :
    wideKernelComparisonRowTransformation F G f K a ≫
      wideKernelComparisonRowTransformation G H f K b =
        wideKernelComparisonRowTransformation F H f K (a ≫ b) := by
  apply ShortComplex.hom_ext
  · rfl
  · rfl
  · change Pi.map (fun i => a.app (Y i)) ≫ Pi.map (fun i => b.app (Y i)) = _
    exact Pi.map_comp_map _ _

end Composition

end CategoryTheory.Limits.JointEquations

