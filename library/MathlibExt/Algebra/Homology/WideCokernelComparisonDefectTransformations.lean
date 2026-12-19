/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideCokernelComparisonRowTransformations
public import MathlibExt.Algebra.Homology.WideCokernelComparisonHomologyDefect

/-!
# Original natural components transport actual wide-quotient comparison defects

Chosen native right homology data sends the actual row transformation
to the original comparison kernel. Identity and composition retain those
maps. Equality depends only on the common-target natural component,
and the existing native kernel chart identifies actual homology transport.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (F G : C ⥤ D) [Functor.PreservesZeroMorphisms F] [Functor.PreservesZeroMorphisms G]
  {X : C} {Y : I → C} (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => G.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => F.map (f i)))]
  [HasCokernel (Sigma.desc (fun i => G.map (f i)))]
  [HasKernel (wideJointCokernelComparison F f Q)]
  [HasKernel (wideJointCokernelComparison G f Q)]

/-- Actual natural components act on the original comparison kernel through native right
homology. -/
def wideCokernelComparisonDefectTransformation (a : F ⟶ G) :
    kernel (wideJointCokernelComparison F f Q) ⟶ kernel (wideJointCokernelComparison G f Q) :=
  ShortComplex.rightHomologyMap' (wideCokernelComparisonRowTransformation F G f Q a)
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow F f Q))
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow G f Q))

/-- Actual identity natural components give identity on the original quotient-comparison defect. -/
theorem wideCokernelComparisonDefectTransformation_id :
    wideCokernelComparisonDefectTransformation F F f Q (𝟙 F) = 𝟙 _ := by
  simp only [wideCokernelComparisonDefectTransformation, wideCokernelComparisonRowTransformation_id,
    ShortComplex.rightHomologyMap'_id]

/-- Equal original common-target components give equal actual quotient-defect maps. -/
theorem wideCokernelComparisonDefectTransformation_eq_of_common
    (a b : F ⟶ G) (h : a.app X = b.app X) :
    wideCokernelComparisonDefectTransformation F G f Q a =
      wideCokernelComparisonDefectTransformation F G f Q b := by
  let h₁ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow F f Q)
  let h₂ := ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel
    (wideCokernelComparisonRow G f Q)
  let a' := wideCokernelComparisonRowTransformation F G f Q a
  let b' := wideCokernelComparisonRowTransformation F G f Q b
  have hc : ShortComplex.opcyclesMap' a' h₁ h₂ = ShortComplex.opcyclesMap' b' h₁ h₂ := by
    apply (cancel_epi h₁.p).mp
    exact (ShortComplex.p_opcyclesMap' a' h₁ h₂).trans
      ((congrArg (fun m => m ≫ h₂.p) h).trans
        (ShortComplex.p_opcyclesMap' b' h₁ h₂).symm)
  apply (cancel_mono h₂.ι).mp
  exact (ShortComplex.rightHomologyι_naturality' a' h₁ h₂).trans
    ((congrArg (fun m => h₁.ι ≫ m) hc).trans
      (ShortComplex.rightHomologyι_naturality' b' h₁ h₂).symm)

section Composition

variable (H : C ⥤ D) [Functor.PreservesZeroMorphisms H]
  [HasCoproduct (fun i => H.obj (Y i))]
  [HasCokernel (Sigma.desc (fun i => H.map (f i)))]
  [HasKernel (wideJointCokernelComparison H f Q)]

/-- Actual natural composition retains the original native quotient-comparison kernel maps. -/
theorem wideCokernelComparisonDefectTransformation_comp (a : F ⟶ G) (b : G ⟶ H) :
    wideCokernelComparisonDefectTransformation F G f Q a ≫
      wideCokernelComparisonDefectTransformation G H f Q b =
        wideCokernelComparisonDefectTransformation F H f Q (a ≫ b) := by
  simp only [wideCokernelComparisonDefectTransformation,
    ← ShortComplex.rightHomologyMap'_comp, wideCokernelComparisonRowTransformation_comp]

end Composition

section Homology

variable [(wideCokernelComparisonRow F f Q).HasHomology]
  [(wideCokernelComparisonRow G f Q).HasHomology]

/-- The existing native kernel chart identifies the actual original natural defect map. -/
theorem wideCokernelComparisonDefectTransformation_homology (a : F ⟶ G) :
    (wideCokernelComparisonRow F f Q).homologyIsoKernelDesc.hom ≫
      wideCokernelComparisonDefectTransformation F G f Q a =
        ShortComplex.homologyMap (wideCokernelComparisonRowTransformation F G f Q a) ≫
          (wideCokernelComparisonRow G f Q).homologyIsoKernelDesc.hom :=
  ShortComplex.RightHomologyData.rightHomologyIso_hom_naturality
    (wideCokernelComparisonRowTransformation F G f Q a)
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow F f Q))
    (ShortComplex.RightHomologyData.ofHasCokernelOfHasKernel (wideCokernelComparisonRow G f Q))

end Homology

end CategoryTheory.Limits.JointEquations
