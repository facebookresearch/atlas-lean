/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeHardness

/-!
# SAT reduces to PARTITION INTO CLIQUES on graphs of maximum degree at most k, for k ≥ 3: tests

The theorem at `k = 3`. For the graph on two vertices with the one edge `01`, the gadget graph
has seven edges: two paths with three vertices and the edge path between them. Its line graph is
a path with seven vertices, with the bound `K + 3`. A cover with one vertex makes it a
yes-instance with the bound `4`, and a cover with no vertex a no-instance with the bound `3`.
Asking for more cover vertices than there are vertices gives the fixed no-instance, and a graph
without edges, asked for at most as many cover vertices as it has vertices, the fixed
yes-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeHardness

open MetaMathlibExt.Complexity.NPComplete
open PartitionIntoCliquesMaxDegree

-- The theorem, at the smallest degree bound.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (partitionIntoCliquesMaxDegreeDec 3) :=
  satDec_polyManyOneRed_partitionIntoCliquesMaxDegree 3 le_rfl

-- The gadget graph of the edge `01`: the paths of the vertices `0` and `1`, then the edge path.
example : rootEdges 2 [(0, 1)] = [((0, 0, 0), (0, 0, 1)), ((0, 0, 1), (0, 0, 2)),
    ((0, 1, 0), (0, 1, 1)), ((0, 1, 1), (0, 1, 2)), ((0, 0, 0), (1, 0, 0)),
    ((1, 0, 0), (1, 0, 1)), ((1, 0, 1), (0, 1, 0))] := by
  decide

-- Its line graph is the path `1, 0, 4, 5, 6, 2, 3`; one cover vertex gives the bound `4`.
example : gadgetC 2 2 [(0, 1)] 1 =
    (7, [(0, 1), (0, 4), (2, 3), (2, 6), (4, 5), (5, 6)], 4) := by
  decide

-- The cap on the number of paths changes nothing once it is at least the number of vertices.
example : gadgetC 10 2 [(0, 1)] 1 = gadgetC 2 2 [(0, 1)] 1 := by
  decide

-- A triangle with two cover vertices: `3 · 6 + 3 · 3 = 27` line-graph vertices, bound `14`.
example : (gadgetC 3 3 [(0, 1), (0, 2), (1, 2)] 2).1 = 27 ∧
    (gadgetC 3 3 [(0, 1), (0, 2), (1, 2)] 2).2.2 = 14 := by
  decide

-- More cover vertices than vertices: the fixed no-instance.
example : gadgetC 2 2 [(0, 1)] 3 = (0, [], 0) := by
  decide

-- No edges: the fixed yes-instance.
example : gadgetC 3 3 [] 2 = (1, [], 1) := by
  decide

private theorem edge_adj (a b : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).Adj a b ↔ (a.1, b.1) ∈ [(0, 1)] ∨ (b.1, a.1) ∈ [(0, 1)] := by
  fin_cases a <;> fin_cases b <;> simp

-- The edge has a cover with one vertex, so its instance with the bound `4` is a yes-instance.
example : WellFormed 3 (gadgetC 2 2 [(0, 1)] 1) ∧
    PartitionIntoCliques.PartitionIntoCliquesFeasible (gadgetC 2 2 [(0, 1)] 1) := by
  refine (main_iff le_rfl (by decide) ⊤ edge_adj).mp ⟨{0}, rfl, fun a b hab => ?_⟩
  fin_cases a <;> fin_cases b <;> simp_all

-- No cover has no vertex, so its instance with the bound `3` is a no-instance.
example : ¬(WellFormed 3 (gadgetC 2 2 [(0, 1)] 0) ∧
    PartitionIntoCliques.PartitionIntoCliquesFeasible (gadgetC 2 2 [(0, 1)] 0)) := by
  rw [← main_iff le_rfl (by decide) ⊤ edge_adj]
  rintro ⟨s, hs, hcov⟩
  rw [Finset.card_eq_zero] at hs
  subst hs
  simpa using @hcov 0 1 (by decide)

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeHardness
