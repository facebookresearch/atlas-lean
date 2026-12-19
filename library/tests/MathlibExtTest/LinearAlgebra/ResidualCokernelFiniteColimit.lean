/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelDiagramCoefficients
public import MathlibExtTest.LinearAlgebra.FilteredCompositionCokernelInteger
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Two independent classes in a finite cokernel colimit

The original integer comparison has chosen cokernel isomorphic to the
integers. A diagram with two copies of that comparison retains two distinct
nonzero quotient classes. Its two readout cocones distinguish the classes
and the doubled class, and its quotient chart is the colimit chart built
from the original pointwise cokernel projections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open FilteredCompositionIntegerDiagonal FilteredCompositionCokernelInteger

namespace ResidualCokernelFiniteColimit

abbrev Index := Discrete Bool
abbrev Source := ModuleCat.of ℤ (first.StrictnessObstruction sourceFiltration diagonal)
abbrev Target := ModuleCat.of ℤ
  ((second.comp first).StrictnessObstruction sourceFiltration targetFiltration)

/-- The two source objects are the original comparison source. -/
def sourceDiagram : Index ⥤ ModuleCat ℤ := (Functor.const Index).obj Source

/-- The two target objects are the original composite obstruction. -/
def targetDiagram : Index ⥤ ModuleCat ℤ := (Functor.const Index).obj Target

/-- The two quotient objects are the native chosen cokernel of the original comparison. -/
def quotientDiagram : Index ⥤ ModuleCat ℤ := (Functor.const Index).obj chosenCokernel

/-- Both component maps are the original integer comparison. -/
def comparisonNatTrans : sourceDiagram ⟶ targetDiagram :=
  (Functor.const Index).map comparison

/-- Both projection legs are the original native cokernel projection. -/
def projectionNatTrans : targetDiagram ⟶ quotientDiagram :=
  (Functor.const Index).map (cokernel.π comparison)

/-- The finite diagram retains the original comparison's zero composite. -/
def quotientCofork : CokernelCofork comparisonNatTrans :=
  CokernelCofork.ofπ projectionNatTrans (by
    apply NatTrans.ext
    funext j
    exact cokernel.condition comparison)

/-- Every pointwise cofork is the original native cokernel cofork. -/
def quotientCoforkIsColimit (j : Index) :
    IsColimit (quotientCofork.map ((evaluation Index (ModuleCat ℤ)).obj j)) := by
  simpa only [quotientCofork, CokernelCofork.map, comparisonNatTrans,
    projectionNatTrans] using cokernelIsCokernel comparison

/-- The colimit quotient is the cokernel of the finite diagram comparison on colimits. -/
def finiteChart : cokernel (colim.map comparisonNatTrans) ≅ colimit quotientDiagram :=
  CokernelDiagram.colimitPointIso quotientCofork quotientCoforkIsColimit

/-- A readout cocone keeps one component and kills the other. -/
def readoutCocone (side : Bool) : Cocone quotientDiagram where
  pt := chosenCokernel
  ι := Discrete.natTrans fun j => if j.as = side then 𝟙 _ else 0

/-- The selected colimit readout is induced by its two explicit legs. -/
def readout (side : Bool) : colimit quotientDiagram ⟶ chosenCokernel :=
  colimit.desc quotientDiagram (readoutCocone side)

/-- The two inclusions are the native colimit cocone legs. -/
def inclusion (side : Bool) : chosenCokernel ⟶ colimit quotientDiagram :=
  colimit.ι quotientDiagram (Discrete.mk side)

/-- A component inclusion followed by its readout is the identity. -/
theorem inclusion_readout_same (side : Bool) : inclusion side ≫ readout side = 𝟙 _ := by
  simp [inclusion, readout, readoutCocone]

/-- The first readout kills the second component. -/
theorem inclusion_true_readout_false : inclusion true ≫ readout false = 0 := by
  simp [inclusion, readout, readoutCocone]

/-- The second readout kills the first component. -/
theorem inclusion_false_readout_true : inclusion false ≫ readout true = 0 := by
  simp [inclusion, readout, readoutCocone]

/-- The same-component identity holds on every original chosen-cokernel element. -/
theorem readout_inclusion_apply (side : Bool) (x : chosenCokernel) :
    readout side (inclusion side x) = x :=
  congrArg (fun f => f x) (inclusion_readout_same side)

/-- The first readout annihilates all values from the second component. -/
theorem readout_false_inclusion_true_apply (x : chosenCokernel) :
    readout false (inclusion true x) = 0 :=
  congrArg (fun f => f x) inclusion_true_readout_false

/-- The second readout annihilates all values from the first component. -/
theorem readout_true_inclusion_false_apply (x : chosenCokernel) :
    readout true (inclusion false x) = 0 :=
  congrArg (fun f => f x) inclusion_false_readout_true

/-- The first nonzero class is the first inclusion of the original integer witness. -/
def leftWitness : colimit quotientDiagram := inclusion false chosenWitness

/-- The second nonzero class is the second inclusion of the same original witness. -/
def rightWitness : colimit quotientDiagram := inclusion true chosenWitness

/-- The first class is nonzero because its readout is the original nonzero integer class. -/
theorem leftWitness_ne_zero : leftWitness ≠ 0 := by
  intro h
  apply chosenWitness_ne_zero
  have hv := congrArg (fun x => readout false x) h
  change readout false (inclusion false chosenWitness) = readout false 0 at hv
  simpa only [readout_inclusion_apply, map_zero] using hv

/-- The second class is likewise nonzero. -/
theorem rightWitness_ne_zero : rightWitness ≠ 0 := by
  intro h
  apply chosenWitness_ne_zero
  have hv := congrArg (fun x => readout true x) h
  change readout true (inclusion true chosenWitness) = readout true 0 at hv
  simpa only [readout_inclusion_apply, map_zero] using hv

/-- The readout cocones distinguish the two nonzero classes. -/
theorem leftWitness_ne_rightWitness : leftWitness ≠ rightWitness := by
  intro h
  apply chosenWitness_ne_zero
  have hv := congrArg (fun x => readout false x) h
  change readout false (inclusion false chosenWitness) =
    readout false (inclusion true chosenWitness) at hv
  simpa only [readout_inclusion_apply, readout_false_inclusion_true_apply] using hv

/-- Doubling the first component remains detectable by the first readout. -/
theorem doubled_left_readout :
    readout false (inclusion false (chosenDouble chosenWitness)) = chosenDouble chosenWitness :=
  readout_inclusion_apply false (chosenDouble chosenWitness)

/-- The doubled chosen class is nonzero by the original injectivity control. -/
theorem chosenDouble_witness_ne_zero : chosenDouble chosenWitness ≠ 0 := by
  intro h
  apply chosenWitness_ne_zero
  apply chosenDouble_injective
  simpa only [map_zero] using h

/-- The finite colimit retains the doubled nonzero class. -/
theorem doubled_left_ne_zero : inclusion false (chosenDouble chosenWitness) ≠ 0 := by
  intro h
  apply chosenDouble_witness_ne_zero
  have hv := congrArg (fun x => readout false x) h
  simpa only [readout_inclusion_apply, map_zero] using hv

/-- The finite quotient chart sends the comparison projection
to the pointwise quotient projection. -/
theorem finiteChart_π :
    cokernel.π (colim.map comparisonNatTrans) ≫ finiteChart.hom = colim.map projectionNatTrans :=
  CokernelDiagram.π_colimitPointIso_hom quotientCofork quotientCoforkIsColimit

end ResidualCokernelFiniteColimit
