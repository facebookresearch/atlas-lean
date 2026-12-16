/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.WLIdentification
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
open CSLibExt.Computability.WLIdentification

namespace CSLibExtTest.Computability.WLIdentification

/-- The single edge on two vertices. -/
abbrev K2 : Graph := { order := 2, graph := ⊤ }

/-- Two vertices and no edge. -/
abbrev E2 : Graph := { order := 2, graph := ⊥ }

/-- The adjacency word lists both rows, diagonal entries included. -/
example : matrixWord K2 = [false, true, true, false] := by decide

example : matrixWord E2 = [false, false, false, false] := by decide

/-- The full encoding: two ones, a zero, the four matrix bits, then the dimension bits. -/
example : inputWord K2 [true, false] =
    [true, true, false, false, true, true, false, true, false] := by decide

/-- Binary values are read most-significant bit first. -/
example : binaryValue [true, false, true] = 5 := by decide

example : binaryValue [true, true, false] = 6 ∧ binaryValue [false, true] = 1 := by decide

example : binaryValue [] = 0 := by decide

/-- A dimension suffix with a leading zero is rejected. -/
example : inputWord K2 [false, true] ∉ dimensionLanguage :=
  inputWord_not_mem_dimensionLanguage_of_head_false K2 rfl

/-- Round-zero tuple colors record equalities and adjacencies of the tuple entries. -/
example : (tupleColor K2 2 0 ![0, 1]).1 0 1 = false ∧ (tupleColor K2 2 0 ![0, 1]).1 0 0 = true ∧
    (tupleColor K2 2 0 ![0, 1]).2 0 1 = true ∧ (tupleColor K2 2 0 ![0, 1]).2 0 0 = false := by
  decide

example : (tupleColor E2 2 0 ![0, 1]).2 0 1 = false := by decide

/-- A successor round keeps the old color. -/
example : (tupleColor K2 2 1 ![0, 1]).1 = tupleColor K2 2 0 ![0, 1] := rfl

/-- A successor round collects one whole replacement vector per vertex. -/
example : Multiset.card (tupleColor K2 2 1 ![0, 1]).2 = 2 := by
  change Multiset.card (Multiset.map _ (Finset.univ : Finset (Fin 2)).val) = 2
  rw [Multiset.card_map]
  rfl

/-- The replacement vector for the vertex `1` replaces entry `0` of `(0, 1)` by `1`, giving the
tuple `(1, 1)`, whose entries are equal. -/
example : ((fun i => tupleColor K2 2 0 (Function.update ![0, 1] i 1)) 0).1 0 1 = true := by
  decide

/-- The tuple histogram has one entry per ordered tuple. -/
example : Multiset.card (tupleHistogram K2 2 0) = 4 := by
  simp [tupleHistogram]

/-- At dimension `1`, equivalence compares the 1-dimensional color multisets. -/
example (G H : Graph) :
    Equivalent 1 G H ↔ ∀ s, wlColors G.graph (fun _ => ()) s = wlColors H.graph (fun _ => ()) s :=
  by simp [Equivalent]

/-- At dimension `2`, equivalence compares tuple histograms. -/
example (G H : Graph) : Equivalent 2 G H ↔ ∀ s, tupleHistogram G 2 s = tupleHistogram H 2 s := by
  simp [Equivalent]

/-- The single edge and the empty graph on two vertices already differ in their round-zero
tuple histograms. -/
example : ¬ Equivalent 2 K2 E2 := by
  intro h
  have h0 : tupleHistogram K2 2 0 = tupleHistogram E2 2 0 := by
    simpa [Equivalent] using h 0
  have hmem : tupleColor K2 2 0 ![0, 1] ∈ tupleHistogram E2 2 0 := by
    rw [← h0]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨v, -, hv⟩ := Multiset.mem_map.mp hmem
  have := congrArg (fun c : TupleColor 2 0 => c.2 0 1) hv
  simp [tupleColor, E2, K2] at this

end CSLibExtTest.Computability.WLIdentification
