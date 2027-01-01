/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Combinatorics.SimpleGraph.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

/-!
# CHROMATIC NUMBER for K₃,₃-free graphs: definitions

The definitions that the statements of
`WantedExt.Complexity.NPComplete.ChromaticNumberK33FreeWanted` use, moved here unchanged so that
their proofs can import them.

INSTANCE: a graph `G = (V, E)` with no subgraph homeomorphic to `K₃,₃`, and a positive integer
`K`. QUESTION: is the chromatic number of `G` at most `K`, i.e. is `G` `K`-colorable?

The instance type, `GraphColoring.Graph` and `GraphColoring.GraphColoringFeasible` are those of
GRAPH COLORING (`GraphColoringDefs`). A subgraph homeomorphic to `K₃,₃` is given by its six
branch vertices and its nine paths (`HasK33Subdivision`).

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide" (sixteenth edition), Journal
of Algorithms 6 (1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 and Section 3 (not read;
unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberK33Free

open MetaMathlibExt.Complexity.NPComplete.GraphColoring
  (GraphColoringInstance Graph GraphColoringFeasible)

/-- `G` has a subgraph homeomorphic to `K₃,₃`: distinct branch vertices `a i`, `b j`
(`i, j : Fin 3`) and paths `P i j` from `a i` to `b j`, pairwise internally disjoint, whose
interiors (`support.tail.dropLast`) avoid every branch vertex. -/
def HasK33Subdivision {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (a b : Fin 3 → V) (P : ∀ i j, G.Walk (a i) (b j)),
    Function.Injective (Sum.elim a b) ∧ (∀ i j, (P i j).IsPath) ∧
      (∀ i j i' j', (i, j) ≠ (i', j') → SimpleGraph.InternallyDisjoint (P i j) (P i' j')) ∧
      ∀ i j k, a k ∉ (P i j).support.tail.dropLast ∧ b k ∉ (P i j).support.tail.dropLast

/-- Well-formedness of an instance: the parent's simple edge list on vertices below `n`, `K` is
positive, and the graph has no subgraph homeomorphic to `K₃,₃`. -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ 0 < i.2.2 ∧ ¬ HasK33Subdivision (Graph i)

open Classical in
/-- CHROMATIC NUMBER for `K₃,₃`-free graphs as a decision problem over bitstrings. -/
noncomputable def chromaticNumberK33FreeDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberK33Free
