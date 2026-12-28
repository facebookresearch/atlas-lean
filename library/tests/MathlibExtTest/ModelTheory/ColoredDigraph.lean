/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.ColoredDigraph
import Mathlib.ModelTheory.Graph
import Mathlib.Tactic

/-! # Tests for `MathlibExt.ModelTheory.ColoredDigraph`

The language of graphs, with one binary adjacency symbol, is a signature of coloured digraphs. In
it, the empty class and the class of all structures are monotone, the underlying graph of a simple
graph read as a structure is the graph itself, and so every simple graph belongs to the class of
underlying graphs of all structures. -/

open FirstOrder Language Structure FirstOrder.ColoredDigraph

namespace MathlibExtTest.ModelTheory.ColoredDigraph

/-- The language of graphs, with one binary adjacency symbol, as a signature of coloured
digraphs. -/
abbrev graphSignature : Signature where
  language := Language.graph
  isRelational := inferInstance
  isEmpty_relations := fun _ hn => ⟨fun r => by cases r; omega⟩

/-- The empty class of structures is monotone. -/
example : IsMonotone graphSignature (fun (_ : Type) _ => False) := by
  rw [isMonotone_iff]
  intro _ _ _ _ _ _ h
  exact h

/-- The class of all structures is monotone. -/
example : IsMonotone graphSignature (fun (_ : Type) _ => True) := by
  rw [isMonotone_iff]
  intro _ _ _ _ _ _ _
  trivial

/-- The underlying graph of a simple graph read as a structure in the language of graphs is the
graph itself: the adjacency tuples `(a, b)` give exactly the edges. -/
private theorem underlyingGraph_structure {V : Type} (G : SimpleGraph V) :
    @underlyingGraph graphSignature V G.structure = G := by
  ext a b
  rw [@underlyingGraph_adj graphSignature V G.structure]
  constructor
  · rintro ⟨hab, n, R, x, hR, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    cases R
    change G.Adj (x 0) (x 1) at hR
    fin_cases i <;> fin_cases j
    · exact absurd rfl hab
    · exact hR
    · exact hR.symm
    · exact absurd rfl hab
  · intro h
    exact ⟨h.ne, 2, Language.adj, ![a, b], h, ⟨0, rfl⟩, ⟨1, rfl⟩⟩

/-- A loop creates no edge of the underlying graph: no element is adjacent to itself. -/
example {V : Type} (G : SimpleGraph V) (a : V) :
    ¬ (@underlyingGraph graphSignature V G.structure).Adj a a :=
  fun h => ((@underlyingGraph_adj graphSignature V G.structure a a).mp h).1 rfl

/-- Every simple graph belongs to the class of underlying graphs of all structures in the language
of graphs. -/
example {V : Type} (G : SimpleGraph V) :
    underlyingClass graphSignature (fun (_ : Type) _ => True) V G :=
  (underlyingClass_iff _ _ _ _).mpr ⟨G.structure, trivial, underlyingGraph_structure G⟩

end MathlibExtTest.ModelTheory.ColoredDigraph
