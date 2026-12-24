/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.LabellableNetworks
import Mathlib.Data.Fin.VecNotation

/-! Tests for labellable phylogenetic networks and their covers: the relation on finite sets,
including a cycle of three sets; a network with one reticulation that is a rooted phylogenetic
network, labellable, with an explicit labelling, its cover, the cover's labelling order, a
support tree; and a cover whose reduced form has a fence. -/

namespace DomainsTest.Biology.Phylogenetics.LabellableNetworks

open Domains.Biology.Phylogenetics.LabellableNetworks

/-- Unique existence over a finite type with decidable equality is decidable. -/
private instance decidableExistsUniqueFin {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop)
    [DecidablePred p] : Decidable (∃! x, p x) :=
  decidable_of_iff (∃ x, p x ∧ ∀ y, p y → y = x) Iff.rfl

/-! ### The relation on finite sets -/

example : Precedes {1} {1, 2} := by decide

example : Precedes {1, 3} {2} ∧ ¬ Precedes {2} {1, 3} := by decide

/-- A proper superset never precedes its subset. -/
example : ¬ Precedes {1, 2} {1} := by decide

/-- The relation is not transitive: three sets form a cycle. -/
example : Precedes {1, 4} {1, 2, 4} ∧ Precedes {1, 2, 4} {1, 3} ∧ Precedes {1, 3} {1, 4} := by
  decide

/-! ### A network with one reticulation

The root `0` has children `1` and `2`; vertex `3`, a child of both, is a reticulation whose only
child is the leaf `6`; the leaves `4`, `5`, `6` are labelled `1`, `2`, `3`. -/

/-- The arcs of the example network. -/
private def arcs : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 5), (3, 6)}

/-- The example network. -/
private def net : Network (Fin 7) where
  G := ⟨fun u v => (u, v) ∈ arcs⟩
  root := 0
  leaf := fun i => if i = 1 then 4 else if i = 2 then 5 else 6

private instance : DecidableRel net.G.Adj := fun u v => by
  change Decidable ((u, v) ∈ arcs); infer_instance

/-- The labelling: leaves `4, 5, 6` get `1, 2, 3`, then `3, 1, 2` get `4, 5, 6`. -/
private def lab : Fin 7 → ℕ := ![0, 5, 6, 4, 1, 2, 3]

/-- Every arc of the example goes to a larger vertex. -/
private theorem lt_of_adj {u v : Fin 7} (h : net.G.Adj u v) : u < v := by
  revert u v; decide

example : net.IsNetwork 3 :=
  ⟨Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 7).symm)
    fun _ _ h => lt_of_adj h, by decide +kernel⟩

example : net.IsLabellable := by
  unfold Network.IsLabellable; decide +kernel

example : net.IsLabelling 3 lab := by
  unfold Network.IsLabelling
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

example : net.cover lab = {{3}, {1, 4}, {2, 4}, {5, 6}} := by decide +kernel

example : IsExpanding 6 (net.cover lab) := by
  unfold IsExpanding IsCover; decide +kernel

example : IsLabellingOrder 6 (net.cover lab) [{3}, {1, 4}, {2, 4}, {5, 6}] := by
  unfold IsLabellingOrder; decide +kernel

/-- In this labelling order, the sets other than the last are labelled `4, 5, 6`. -/
example : labelOf 6 (net.cover lab) [{3}, {1, 4}, {2, 4}, {5, 6}] {2, 4} = some 6 ∧
    labelOf 6 (net.cover lab) [{3}, {1, 4}, {2, 4}, {5, 6}] {5, 6} = none := by decide +kernel

/-- A backtrack for the integer `3` (the leaf labelled `3`). -/
example : IsBacktrack 6 (net.cover lab) [{3}, {1, 4}, {2, 4}, {5, 6}] 3 [{1, 4}, {5, 6}] := by
  unfold IsBacktrack; decide +kernel

/-- The arcs of a support tree of the example network: all arcs but `2 → 3`. -/
private def treeArcs : Finset (Fin 7 × Fin 7) :=
  {(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 6)}

/-- Every arc of the support tree goes to a larger vertex. -/
private theorem lt_of_mem_treeArcs {u v : Fin 7} (h : (u, v) ∈ treeArcs) : u < v := by
  revert u v; decide

example : net.IsTreeBased := by
  refine ⟨⟨fun u v => (u, v) ∈ treeArcs⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u v h; revert u v; decide
  · exact Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 7).symm)
      fun _ _ h => lt_of_mem_treeArcs h
  · intro u; revert u; decide
  · intro v; revert v; decide +kernel
  · intro v
    have step : ∀ a b, (a, b) ∈ treeArcs → Relation.ReflTransGen
        (fun u v => (u, v) ∈ treeArcs) a b := fun a b h => Relation.ReflTransGen.single h
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact step 0 1 (by decide)
    · exact step 0 2 (by decide)
    · exact (step 0 1 (by decide)).tail (show ((1 : Fin 7), (3 : Fin 7)) ∈ treeArcs by decide)
    · exact (step 0 1 (by decide)).tail (show ((1 : Fin 7), (4 : Fin 7)) ∈ treeArcs by decide)
    · exact (step 0 2 (by decide)).tail (show ((2 : Fin 7), (5 : Fin 7)) ∈ treeArcs by decide)
    · exact ((step 0 1 (by decide)).tail
        (show ((1 : Fin 7), (3 : Fin 7)) ∈ treeArcs by decide)).tail
          (show ((3 : Fin 7), (6 : Fin 7)) ∈ treeArcs by decide)
  · intro v; revert v; decide

/-! ### A fence -/

/-- The family `{1, 3}, {2, 3}` has no singleton set, so it is its own reduced form. -/
example : IsSingletonReduction {{1, 3}, {2, 3}} id := by
  refine ⟨Relation.ReflTransGen.refl, ?_⟩
  rintro g ⟨B, hB, a, ha, -⟩
  have hBa : B = {a} := ha
  have mem : ∀ x ∈ B, x = a := fun x hx => Finset.mem_singleton.mp (hBa ▸ hx)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl
  · have h1 := mem 1 (by decide)
    have h3 := mem 3 (by decide)
    omega
  · have h2 := mem 2 (by decide)
    have h3 := mem 3 (by decide)
    omega

/-- The two sets `{1, 3}, {2, 3}` form a fence of length `1`, its repeated integer being `3`. -/
example : IsFence {{1, 3}, {2, 3}} id {{1, 3}, {2, 3}} ∧ fenceLength {{1, 3}, {2, 3}} = 1 := by
  refine ⟨⟨1, le_rfl, fun j => if j = 0 then 1 else if j = 1 then 3 else 2,
    fun j => if j = 0 then {1, 3} else {2, 3}, ?_, ?_, ?_⟩, by decide +kernel⟩
  · intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> decide +kernel
  · intro i hi j hj h
    simp only [Set.mem_Iic] at hi hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;>
      first | rfl | exact absurd h (by decide +kernel)
  · decide +kernel

end DomainsTest.Biology.Phylogenetics.LabellableNetworks
