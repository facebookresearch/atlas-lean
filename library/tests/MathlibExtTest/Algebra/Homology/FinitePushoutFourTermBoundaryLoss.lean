/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryColimits
public import MathlibExtTest.Algebra.Homology.FourTermTensorBoundaryLoss
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Kernel loss in a finite pushout of exact four-term rows

The modulo-four exact row is pushed out along multiplication by two on both legs.
Its aggregate boundary is epic but not monic. The difference of the two unit injections
has a nonzero quotient class, separated by a universal pushout readout, and the boundary
kills this class. This finite diagram does not satisfy the filtered-colimit hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits FourTermTensorBoundaryLoss

namespace FinitePushoutFourTermBoundaryLoss

/-- Multiplication by two on a modulo-two endpoint is zero on both span legs. -/
def endpointDiagram : WalkingSpan ⥤ ModuleCat ℤ :=
  span (0 : M₂ ⟶ M₂) (0 : M₂ ⟶ M₂)

/-- The two interior span legs are the same multiplication-by-two map. -/
def middleDiagram : WalkingSpan ⥤ ModuleCat ℤ := span d d

/-- The order-two inclusions give a natural map of the endpoint and interior spans. -/
def firstNat : endpointDiagram ⟶ middleDiagram :=
  spanHomMk u u u
    (by change (0 : M₂ ⟶ M₂) ≫ u = u ≫ d
        rw [zero_comp, ModFourModTwoComparisonConnecting.fourKernelRow.zero])
    (by change (0 : M₂ ⟶ M₂) ≫ u = u ≫ d
        rw [zero_comp, ModFourModTwoComparisonConnecting.fourKernelRow.zero])

/-- Multiplication by two commutes with both identical interior span legs. -/
def middleNat : middleDiagram ⟶ middleDiagram :=
  spanHomMk d d d (by change d ≫ d = d ≫ d; rfl)
    (by change d ≫ d = d ≫ d; rfl)

/-- Reduction modulo two commutes with the zero endpoint legs. -/
def lastNat : middleDiagram ⟶ endpointDiagram :=
  spanHomMk q q q
    (by change d ≫ q = q ≫ (0 : M₂ ⟶ M₂); rw [d_q_zero, comp_zero])
    (by change d ≫ q = q ≫ (0 : M₂ ⟶ M₂); rw [d_q_zero, comp_zero])

/-- The finite span is a sequence of natural transformations between the four terms. -/
def spanSequence : ComposableArrows (WalkingSpan ⥤ ModuleCat ℤ) 3 :=
  .mk₃ firstNat middleNat lastNat

/-- Every evaluated row is the original modulo-four exact row. -/
theorem spanSequence_exact : spanSequence.Exact := by
  apply (ComposableArrows.exact_iff_evaluation spanSequence).2
  rintro (_ | _ | _)
  all_goals exact S_exact

/-- The last natural transformation is epic at all three objects. -/
instance lastNat_epi : Epi lastNat :=
  (NatTrans.epi_iff_epi_app lastNat).2 (by rintro (_ | _ | _); all_goals infer_instance)

/-- The aggregate coefficient functor is the native finite-span colimit. -/
abbrev H := colim (J := WalkingSpan) (C := ModuleCat ℤ)

/-- The first aggregate map is induced by the two order-two inclusions. -/
def aggregateFirst : colimit endpointDiagram ⟶ colimit middleDiagram := H.map firstNat

/-- The middle aggregate map is induced by multiplication by two on each leg. -/
def aggregateMiddle : colimit middleDiagram ⟶ colimit middleDiagram := H.map middleNat

/-- The last aggregate map is induced by reduction modulo two on each leg. -/
def aggregateLast : colimit middleDiagram ⟶ colimit endpointDiagram := H.map lastNat

/-- The boundary comparison is obtained from the actual exact span sequence. -/
def comparison : cokernel aggregateFirst ⟶ kernel aggregateLast :=
  spanSequence_exact.fourTermBoundaryTransport H

/-- The first aggregate map sends the left endpoint injection to the left order-two class. -/
@[reassoc]
theorem inl_aggregateFirst :
    pushout.inl (0 : M₂ ⟶ M₂) 0 ≫ aggregateFirst = u ≫ pushout.inl d d :=
  colimit.ι_map firstNat WalkingSpan.left

/-- The first aggregate map sends the right endpoint injection to the right order-two class. -/
@[reassoc]
theorem inr_aggregateFirst :
    pushout.inr (0 : M₂ ⟶ M₂) 0 ≫ aggregateFirst = u ≫ pushout.inr d d :=
  colimit.ι_map firstNat WalkingSpan.right

/-- The middle aggregate map respects the left multiplication-by-two representative. -/
@[reassoc]
theorem inl_aggregateMiddle :
    pushout.inl d d ≫ aggregateMiddle = d ≫ pushout.inl d d :=
  colimit.ι_map middleNat WalkingSpan.left

/-- The middle aggregate map respects the right multiplication-by-two representative. -/
@[reassoc]
theorem inr_aggregateMiddle :
    pushout.inr d d ≫ aggregateMiddle = d ≫ pushout.inr d d :=
  colimit.ι_map middleNat WalkingSpan.right

/-- A pushout readout records only the left representative modulo two. -/
def leftReadout : colimit middleDiagram ⟶ M₂ :=
  pushout.desc q 0 (by rw [d_q_zero, comp_zero])

/-- The readout on the left injection is the original quotient. -/
@[reassoc]
theorem inl_leftReadout : pushout.inl d d ≫ leftReadout = q :=
  pushout.inl_desc _ _ _

/-- The readout kills the right injection. -/
@[reassoc]
theorem inr_leftReadout : pushout.inr d d ≫ leftReadout = 0 :=
  pushout.inr_desc _ _ _

/-- The readout kills both aggregate order-two inclusions. -/
theorem aggregateFirst_leftReadout_zero : aggregateFirst ≫ leftReadout = 0 := by
  apply pushout.hom_ext
  · rw [← Category.assoc, inl_aggregateFirst, Category.assoc, inl_leftReadout,
      u_q_zero, comp_zero]
  · rw [← Category.assoc, inr_aggregateFirst, Category.assoc, inr_leftReadout,
      comp_zero, comp_zero]

/-- The actual pushout readout descends to the first aggregate quotient. -/
def quotientReadout : cokernel aggregateFirst ⟶ M₂ :=
  cokernel.desc aggregateFirst leftReadout aggregateFirst_leftReadout_zero

/-- The quotient readout retains the prescribed values on pushout representatives. -/
@[reassoc]
theorem π_quotientReadout : cokernel.π aggregateFirst ≫ quotientReadout = leftReadout :=
  cokernel.π_desc _ _ _

/-- The difference of the two unit injections is a middle pushout representative. -/
def middleDifference : colimit middleDiagram :=
  (pushout.inl d d) (1 : ZMod 4) - (pushout.inr d d) (1 : ZMod 4)

/-- The readout separates the two unit injections. -/
theorem middleDifference_readout : leftReadout middleDifference = (1 : ZMod 2) := by
  rw [middleDifference, map_sub]
  have hl := congrArg (fun f : M₄ ⟶ M₂ => f (1 : ZMod 4)) inl_leftReadout
  have hr := congrArg (fun f : M₄ ⟶ M₂ => f (1 : ZMod 4)) inr_leftReadout
  change leftReadout ((pushout.inl d d) (1 : ZMod 4)) = q (1 : ZMod 4) at hl
  change leftReadout ((pushout.inr d d) (1 : ZMod 4)) = 0 at hr
  rw [hl, hr, sub_zero]
  rfl

/-- The pushout relation identifies the two doubled unit injections. -/
theorem middleDifference_middle_zero : aggregateMiddle middleDifference = 0 := by
  rw [middleDifference, map_sub]
  have hl := congrArg (fun f : M₄ ⟶ colimit middleDiagram => f (1 : ZMod 4))
    inl_aggregateMiddle
  have hr := congrArg (fun f : M₄ ⟶ colimit middleDiagram => f (1 : ZMod 4))
    inr_aggregateMiddle
  change aggregateMiddle ((pushout.inl d d) (1 : ZMod 4)) =
    (pushout.inl d d) (d (1 : ZMod 4)) at hl
  change aggregateMiddle ((pushout.inr d d) (1 : ZMod 4)) =
    (pushout.inr d d) (d (1 : ZMod 4)) at hr
  rw [hl, hr, sub_eq_zero]
  exact congrArg (fun f : M₄ ⟶ colimit middleDiagram => f (1 : ZMod 4))
    (pushout.condition (f := d) (g := d))

/-- The nontrivial difference gives a class in the first aggregate cokernel. -/
def discrepancyClass : cokernel aggregateFirst :=
  (cokernel.π aggregateFirst) middleDifference

/-- Its quotient readout is the nonzero modulo-two unit. -/
theorem discrepancyClass_readout : quotientReadout discrepancyClass = (1 : ZMod 2) := by
  have h := congrArg (fun f : colimit middleDiagram ⟶ M₂ => f middleDifference)
    π_quotientReadout
  change quotientReadout discrepancyClass = leftReadout middleDifference at h
  rw [h, middleDifference_readout]

/-- The discrepancy class is nonzero by the universal readout. -/
theorem discrepancyClass_ne_zero : discrepancyClass ≠ 0 := by
  intro h
  have hr := congrArg quotientReadout h
  rw [discrepancyClass_readout, map_zero] at hr
  exact one_ne_zero hr

/-- The representative equation forces the aggregate boundary to kill the nonzero class. -/
theorem discrepancyClass_comparison_zero : comparison discrepancyClass = 0 := by
  have h := congrArg
    (fun f : colimit middleDiagram ⟶ colimit middleDiagram => f middleDifference)
    (spanSequence_exact.fourTermBoundaryTransport_π_ι H)
  change (kernel.ι aggregateLast) (comparison discrepancyClass) =
    aggregateMiddle middleDifference at h
  rw [middleDifference_middle_zero] at h
  exact ((ModuleCat.mono_iff_injective (kernel.ι aggregateLast)).1 inferInstance)
    (by simpa only [map_zero] using h)

/-- The second aggregate row stays exact because colimits preserve its cokernel. -/
theorem second_aggregate_row_exact : ((spanSequence_exact.sc' 1 2 3).map H).Exact :=
  (spanSequence_exact.exact' 1 2 3).map_of_epi_of_preservesCokernel H
    inferInstance inferInstance

/-- The aggregate boundary is epic by exactness at its second interior object. -/
instance comparison_epi : Epi comparison :=
  (spanSequence_exact.fourTermBoundaryTransport_epi_iff H).2 second_aggregate_row_exact

/-- The aggregate boundary is not monic, as the explicit quotient discrepancy shows. -/
theorem comparison_not_mono : ¬Mono comparison := by
  intro h
  apply discrepancyClass_ne_zero
  apply (ModuleCat.mono_iff_injective comparison).1 h
  simpa only [map_zero] using discrepancyClass_comparison_zero

/-- The first aggregate row fails exactness although every original row is exact. -/
theorem first_aggregate_row_not_exact : ¬((spanSequence_exact.sc' 0 1 2).map H).Exact := by
  intro h
  exact comparison_not_mono ((spanSequence_exact.fourTermBoundaryTransport_mono_iff H).2 h)

/-- This finite colimit does not preserve the last family kernel monomorphically. -/
theorem last_kernel_comparison_not_mono : ¬Mono (kernelComparison lastNat H) := by
  intro h
  letI : Mono (kernelComparison lastNat H) := h
  haveI : Mono comparison := by
    dsimp [comparison, ComposableArrows.Exact.fourTermBoundaryTransport]
    infer_instance
  exact comparison_not_mono inferInstance

end FinitePushoutFourTermBoundaryLoss
