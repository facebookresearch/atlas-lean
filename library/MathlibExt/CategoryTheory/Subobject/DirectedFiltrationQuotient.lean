/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.DirectedFiltration
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Quotients of stationary cycle and boundary families

The families are indexed by a directed preorder. An increasing boundary
family contained pointwise in a decreasing cycle family defines a quotient of
their supremum and infimum. If both families are stationary above a stage, the
quotient is canonically isomorphic to the quotient at that stage. The limits use the native complete lattice of
subobjects constructed from small wide pullbacks and coproducts.
-/

@[expose] public noncomputable section

universe u v w z

namespace CategoryTheory.Subobject.DirectedFiltration

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {X : C} {ι : Type w}

section Stage

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The quotient at an original stage, before any stationarity comparison. -/
def stageQuotient (B Z : ι → Subobject X) (h : ∀ i, B i ≤ Z i) (i : ι) : C :=
  cokernel (Subobject.ofLE (B i) (Z i) (h i))

private lemma cokernel_ofLE_eq {B Z B' Z' : Subobject X}
    (h : B ≤ Z) (h' : B' ≤ Z') (hB : B = B') (hZ : Z = Z') :
    cokernel (Subobject.ofLE B Z h) = cokernel (Subobject.ofLE B' Z' h') := by
  cases hB
  cases hZ
  rfl

end Stage

variable [LocallySmall.{z} C] [WellPowered.{z} C] [HasWidePullbacks.{z} C]
  [HasImages C] [HasCoproducts.{z} C] [InitialMonoClass C]
  [Preorder ι] [IsDirectedOrder ι]

/-- Boundary-to-cycle containment persists after taking the two lattice limits. -/
lemma boundaryLimit_le_cycleLimit {B Z : ι → Subobject X}
    (hB : Monotone B) (hZ : Antitone Z) (h : ∀ i, B i ≤ Z i) :
    (⨆ i, B i) ≤ ⨅ i, Z i :=
  Order.DirectedFiltration.iSup_le_iInf_of_monotone_antitone
    (α := Subobject X) hB hZ h

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The actual quotient of the limiting boundary and cycle subobjects. -/
def limitQuotient (B Z : ι → Subobject X)
    (hB : Monotone B) (hZ : Antitone Z) (h : ∀ i, B i ≤ Z i) : C :=
  cokernel (Subobject.ofLE (⨆ i, B i) (⨅ i, Z i)
    (boundaryLimit_le_cycleLimit hB hZ h))

/-- Stationarity earns equality of the actual limiting and finite-stage quotients. -/
lemma limitQuotient_eq_stageQuotient (B Z : ι → Subobject X)
    (hB : Monotone B) (hZ : Antitone Z) (h : ∀ i, B i ≤ Z i) (i₀ : ι)
    (hB₀ : ∀ i, i₀ ≤ i → B i = B i₀)
    (hZ₀ : ∀ i, i₀ ≤ i → Z i = Z i₀) :
    limitQuotient B Z hB hZ h = stageQuotient B Z h i₀ := by
  exact cokernel_ofLE_eq (boundaryLimit_le_cycleLimit hB hZ h) (h i₀)
    (Order.DirectedFiltration.iSup_eq_of_stationary (α := Subobject X) hB i₀ hB₀)
    (Order.DirectedFiltration.iInf_eq_of_stationary (α := Subobject X) hZ i₀ hZ₀)

/-- The canonical comparison is constructed from the two stationary subobject families. -/
def limitQuotientIsoStageQuotient (B Z : ι → Subobject X)
    (hB : Monotone B) (hZ : Antitone Z) (h : ∀ i, B i ≤ Z i) (i₀ : ι)
    (hB₀ : ∀ i, i₀ ≤ i → B i = B i₀)
    (hZ₀ : ∀ i, i₀ ≤ i → Z i = Z i₀) :
    limitQuotient B Z hB hZ h ≅ stageQuotient B Z h i₀ :=
  eqToIso (limitQuotient_eq_stageQuotient B Z hB hZ h i₀ hB₀ hZ₀)

end CategoryTheory.Subobject.DirectedFiltration
