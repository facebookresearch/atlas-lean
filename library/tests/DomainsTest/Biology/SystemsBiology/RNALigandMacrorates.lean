/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.RNALigandMacrorates
import Mathlib.Tactic.NormNum

/-! # Ligand exchange with one pocket and uphill folding between two pocket conformations -/

@[expose] public section

open FiniteKinetics RNALigand Function

private noncomputable def model : Landscape Bool where
  pocket x := x = true
  moves := ⊤
  energy _ := 0
  binding := ⟨-2, by norm_num⟩
  invTemp := ⟨1, by norm_num⟩
  folding := 7
  association := 4
  dissociation := 3

private def boundIndex : {x // model.pocket x} := ⟨true, rfl⟩

-- A free non-pocket conformation cannot bind, even though it neighbors the binding conformation.
example : model.microRate (.inl false) (.inr boundIndex) = 0 := by
  rw [model.association_microRate]
  simp [boundIndex]

-- Half of the free equilibrium mass has a pocket, while all the bound mass can dissociate.
example : coarseRate model.weight model.microRate
    (({false, true} : Finset Bool).map Embedding.inl) (({boundIndex} : Finset _).map Embedding.inr) = 2 := by
  rw [model.association_coarseRate]
  norm_num [Landscape.partition, Landscape.weight, Landscape.stateEnergy, model, boundIndex]

example : coarseRate model.weight model.microRate (({boundIndex} : Finset _).map Embedding.inr)
    (({false, true} : Finset Bool).map Embedding.inl) = 3 * Real.exp (-2) := by
  rw [model.dissociation_coarseRate]
  norm_num [Landscape.partition, Landscape.weight, Landscape.stateEnergy, model, boundIndex]

-- Both endpoints of the folding edge now have pockets. Its energies are 1 → 3 in the free
-- layer and -1 → 1 in the bound layer. At b = 2 the uphill activation factor is exp(-4).
private noncomputable def twoPocket : Landscape Bool :=
  { model with
    pocket := fun _ => True
    energy := fun x => if x then 3 else 1
    invTemp := ⟨2, by norm_num⟩ }

example : twoPocket.microRate (.inl false) (.inl true) = 7 * Real.exp (-4) ∧
    twoPocket.microRate (.inr ⟨false, trivial⟩) (.inr ⟨true, trivial⟩) = 7 * Real.exp (-4) := by
  constructor <;> norm_num [Landscape.microRate, Landscape.stateEnergy, twoPocket, model,
    SimpleGraph.top_adj]
