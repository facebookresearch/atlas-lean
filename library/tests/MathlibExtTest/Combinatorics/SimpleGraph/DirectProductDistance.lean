/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.DirectProductDistance
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

open SimpleGraph SimpleGraph.DirectProduct

local notation "graph" => MetaMathlibExt.formulaProduct (fun e f _ _ => e && f)

private abbrev tri := completeGraph (Fin 3)
private abbrev seg := completeGraph (Fin 2)
private def zeroSide : Fin 3 × Fin 2 := (0, 0)
private def oneSide : Fin 3 × Fin 2 := (0, 1)

-- Successive residues modulo three and two advance together around the six-cycle.
private def residue (i : Fin 6) : Fin 3 × Fin 2 := (Fin.ofNat 3 i.val, Fin.ofNat 2 i.val)
private noncomputable def hexagon : cycleGraph 6 ≃g graph tri seg := by
  let e := Equiv.ofBijective residue (by
    constructor
    · exact (by decide +kernel : ∀ i j, residue i = residue j → i = j)
    · exact (by decide +kernel : ∀ y, ∃ i, residue i = y))
  exact ⟨e, by
    intro i j; rw [adj_iff]
    exact (by decide +kernel : ∀ i j, (tri.Adj (residue i).1 (residue j).1 ∧
      seg.Adj (residue i).2 (residue j).2) ↔ (cycleGraph 6).Adj i j) i j⟩

-- The two copies of vertex zero are opposite in C₆. The coordinate distances are 0
-- and 1, but no common walk length below 3 exists. The chosen witness is an actual walk.
example : parityCode tri 0 0 0 = some 0 ∧ parityCode tri 1 0 0 = some 3 ∧
    parityCode seg 0 0 1 = none ∧ parityCode seg 1 0 1 = some 1 := by decide +kernel
example : evaluate tri seg zeroSide oneSide = some 3 := by decide +kernel
example : (graph tri seg).edist zeroSide oneSide = 3 := by
  rw [← evaluate_spec, show evaluate tri seg zeroSide oneSide = some 3 by decide +kernel]; rfl
example : ((shortest tri seg [0, 1, 2] [0, 1] zeroSide oneSide).map Walk.support) =
    some [(0, 0), (1, 1), (2, 0), (0, 1)] := by decide +kernel
example : ((graph tri seg).finsetWalkLength 3 zeroSide oneSide).card = 2 := by
  rw [count_length]; decide +kernel
example : (graph tri seg).Connected := hexagon.connected_iff.mp (by decide +kernel)

-- In P₃ × P₃ the equality and inequality classes have 5 and 4 vertices respectively:
-- both are nonempty and the two components need not even have the same order.
private abbrev p3 := pathGraph 3
private def colors : p3.Coloring (Fin 2) := Coloring.mk (fun x => Fin.ofNat 2 x.val) (by
  exact (by decide +kernel : ∀ x y, p3.Adj x y → Fin.ofNat 2 x.val ≠ Fin.ofNat 2 y.val) _ _)
example : (Finset.univ.filter (fun x => label p3 p3 colors colors x = true)).card = 5 ∧
    (Finset.univ.filter (fun x => label p3 p3 colors colors x = false)).card = 4 := by
  decide +kernel
example : Nat.card (graph p3 p3).ConnectedComponent = 2 :=
  (component_count p3 p3 (by decide +kernel) (by decide +kernel)).1 ⟨⟨colors⟩, ⟨colors⟩⟩
example : evaluate p3 p3 (0, 0) (0, 1) = none ∧ evaluate p3 p3 (0, 0) (2, 0) = some 2 := by
  decide +kernel

-- Isolated-coordinate exception: the other coordinate has an even walk of length two,
-- but the singleton cannot move at all. The diagonal must still return zero.
private abbrev single := (⊥ : SimpleGraph (Fin 1))
example : evaluate single p3 (0, 0) (0, 2) = none ∧ evaluate single p3 (0, 0) (0, 0) = some 0 := by
  decide +kernel
