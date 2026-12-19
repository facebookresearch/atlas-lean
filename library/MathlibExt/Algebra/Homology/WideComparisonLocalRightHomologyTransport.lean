/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.WideComparisonLocalPreservedHomologyTransport
public import MathlibExt.Algebra.Homology.WideComparisonStructuralLocalHomology

/-!
# The original quotient-row transport uses native local right homology

The quotient row has native right homology data from the original
coproduct-desc cokernel and the actual comparison kernel. The native
right homology chart gives the original transport and its coefficient
naturality. When both local charts are preserved, native compatibility
identifies the left and right versions of this same transport.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w uC vC uD vD uE vE

namespace CategoryTheory.Limits.JointEquations

variable {I : Type w} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E]
  (F : C ⥤ D) [Functor.PreservesZeroMorphisms F]
  (H : D ⥤ E) [Functor.PreservesZeroMorphisms H]
  {X X' : C} {Y Y' : I → C}
  (f : ∀ i, Y i ⟶ X) (Q : ∀ i, CokernelCofork (f i))
  [HasWidePushout X (fun i => (Q i).pt) (fun i => (Q i).π)]
  [HasCoproduct (fun i => F.obj (Y i))] [HasCoproduct (fun i => H.obj (F.obj (Y i)))]
  [(wideCokernelComparisonRow F f Q).HasHomology]
  [((wideCokernelComparisonRow F f Q).map H).HasHomology]
  [(wideCokernelComparisonRow (F ⋙ H) f Q).HasHomology]
  [H.PreservesRightHomologyOf (wideCokernelComparisonRow F f Q)]

/-- The native local right homology chart gives original quotient-row postcomposition transport. -/
def wideCokernelComparisonLocalRightHomologyTransport :
    (wideCokernelComparisonRow (F ⋙ H) f Q).homology ⟶
      H.obj (wideCokernelComparisonRow F f Q).homology :=
  ShortComplex.homologyMap (wideCokernelComparisonRowPostcompose F H f Q) ≫
    ((wideCokernelComparisonRow F f Q).mapHomologyIso' H).hom

/-- Original coproduct-comparison epicity earns invertibility of actual right-chart transport. -/
theorem wideCokernelComparisonLocalRightHomologyTransport_isIso
    [Epi (sigmaComparison H (fun i => F.obj (Y i)))] :
    IsIso (wideCokernelComparisonLocalRightHomologyTransport F H f Q) := by
  letI := wideCokernelComparisonRowPostcompose_homology_isIso F H f Q
  unfold wideCokernelComparisonLocalRightHomologyTransport
  infer_instance

/-- Native local chart compatibility retains the same original left and right quotient transport. -/
theorem wideCokernelComparisonLocalRightHomologyTransport_eq_left
    [H.PreservesLeftHomologyOf (wideCokernelComparisonRow F f Q)] :
    wideCokernelComparisonLocalRightHomologyTransport F H f Q =
      wideCokernelComparisonLocalHomologyTransport F H f Q := by
  simp only [wideCokernelComparisonLocalRightHomologyTransport,
    wideCokernelComparisonLocalHomologyTransport, ShortComplex.mapHomologyIso'_eq_mapHomologyIso]

variable (g : ∀ i, Y' i ⟶ X') (S : ∀ i, CokernelCofork (g i))
  [HasWidePushout X' (fun i => (S i).pt) (fun i => (S i).π)]
  [HasCoproduct (fun i => F.obj (Y' i))] [HasCoproduct (fun i => H.obj (F.obj (Y' i)))]
  [(wideCokernelComparisonRow F g S).HasHomology]
  [((wideCokernelComparisonRow F g S).map H).HasHomology]
  [(wideCokernelComparisonRow (F ⋙ H) g S).HasHomology]
  [H.PreservesRightHomologyOf (wideCokernelComparisonRow F g S)]

/-- Native local right-chart transport retains actual original independent image coefficients. -/
theorem wideCokernelComparisonLocalRightHomologyTransport_coefficient
    (hQ : ∀ i, IsColimit (Q i)) (p : ∀ i, Y i ⟶ Y' i) (q : X ⟶ X')
    (w : ∀ i, f i ≫ q = p i ≫ g i) :
    ShortComplex.homologyMap (wideCokernelComparisonRowMap (F ⋙ H) f Q g S hQ p q w) ≫
      wideCokernelComparisonLocalRightHomologyTransport F H g S =
        wideCokernelComparisonLocalRightHomologyTransport F H f Q ≫
          H.map (ShortComplex.homologyMap (wideCokernelComparisonRowMap F f Q g S hQ p q w)) := by
  unfold wideCokernelComparisonLocalRightHomologyTransport
  rw [← Category.assoc, ← ShortComplex.homologyMap_comp,
    wideCokernelComparisonRowPostcompose_coefficient_cube, ShortComplex.homologyMap_comp,
    Category.assoc, ShortComplex.mapHomologyIso'_hom_naturality, ← Category.assoc]

end CategoryTheory.Limits.JointEquations
