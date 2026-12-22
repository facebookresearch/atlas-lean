/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.InitialSegment
import MathlibExtTest.CategoryTheory.StructuralSetTheory.InternalGraph
import Batteries.Tactic.Lint

/-! Concrete initial subgraphs and diagnostics for initial internal subgraphs. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.StructuralSetTheory
  InternalGraphTests

noncomputable section

-- The empty subobject is a proper initial segment of the nonempty edgeless graph.
example : (⊥ : Subobject emptyGraph.vertices) ≠ ⊤ := by
  intro h
  change (⊥ : Subobject PUnit) = ⊤ at h
  have hf : (⊤ : Subobject PUnit).Factors unitPoint := Subobject.top_factors unitPoint
  rw [← h] at hf
  exact not_bot_factors unitPoint hf

example : emptyGraph.IsInitialSegment ⊥ := by
  intro x y hxy _
  exact (emptyGraph_not_rel x y hxy).elim

-- Restriction to the whole vertex object has the expected empty relation.
example (x y : ⊤_ (Type 0) ⟶ ((⊤ : Subobject emptyGraph.vertices) : Type)) :
    ¬ (emptyGraph.restrict ⊤).Rel x y := by
  intro h
  exact emptyGraph_not_rel _ _ ((InternalGraph.restrict_rel_iff ⊤ x y).mp h)

-- Restriction to the whole vertex object retains the loop edge.
example (x y : ⊤_ (Type 0) ⟶ ((⊤ : Subobject loopGraph.vertices) : Type)) :
    (loopGraph.restrict ⊤).Rel x y := by
  apply (InternalGraph.restrict_rel_iff ⊤ x y).mpr
  exact Subobject.top_factors _

-- Extensionality holds on the proper initial segment, using the public restriction theorem.
example : (emptyGraph.restrict ⊥).IsExtensional := by
  apply emptyGraph_extensional.restrict
  intro x y hxy _
  exact (emptyGraph_not_rel x y hxy).elim

#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.restrict_rel_iff
#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.IsExtensional.restrict

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.InitialSegment
