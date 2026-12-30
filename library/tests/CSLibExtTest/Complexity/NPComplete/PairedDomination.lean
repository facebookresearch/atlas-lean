/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PairedDomination
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# Paired-domination examples

Check a dominating matched pair on a four-vertex path, rejection of odd bounds and isolated
vertices, and both consequences of the NP-completeness theorem.
-/

namespace CSLibExtTest.Complexity.NPComplete.PairedDomination

open MetaMathlibExt.Complexity.NPComplete.PairedDomination

private theorem path_formed : WellFormed (4, [(0, 1), (1, 2), (2, 3)], 2) := by
  unfold WellFormed Graph Cslib.Complexity.Karp.edgeGraph SimpleGraph.fromRel
  decide

private theorem odd_bound : ¬ WellFormed (4, [(0, 1), (1, 2), (2, 3)], 3) := by
  unfold WellFormed Graph Cslib.Complexity.Karp.edgeGraph SimpleGraph.fromRel
  decide

example : ¬ WellFormed (4, [(0, 1), (1, 2)], 2) := by
  unfold WellFormed Graph Cslib.Complexity.Karp.edgeGraph SimpleGraph.fromRel
  decide

private theorem path_feasible : PairedDominationFeasible (4, [(0, 1), (1, 2), (2, 3)], 2) := by
  let i : PairedDominationInstance := (4, [(0, 1), (1, 2), (2, 3)], 2)
  have ha : (Graph i).Adj 1 2 := by
    change (1 : Fin 4) ≠ 2 ∧ _
    decide
  refine ⟨{1, 2}, by decide, ?_, (Graph i).subgraphOfAdj ha, ?_, .subgraphOfAdj ha⟩
  · unfold SimpleGraph.IsDominating Graph Cslib.Complexity.Karp.edgeGraph SimpleGraph.fromRel
    decide
  · simp only [SimpleGraph.subgraphOfAdj_verts, Finset.coe_insert, Finset.coe_singleton]

example : pairedDominationDec (MetaMathlibExt.BitstringEncoding.bitEncode
    ((4, [(0, 1), (1, 2), (2, 3)], 2) : PairedDominationInstance)) = true := by
  classical
  simpa only [pairedDominationDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq] using And.intro path_formed path_feasible

example : pairedDominationDec (MetaMathlibExt.BitstringEncoding.bitEncode
    ((4, [(0, 1), (1, 2), (2, 3)], 3) : PairedDominationInstance)) = false := by
  classical
  simp only [pairedDominationDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_false_iff_not]
  exact fun h => odd_bound h.1

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∀ x, pairedDominationDec x ↔ ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) :=
  pairedDomination_npComplete.1

example : Cslib.CookLevin.PolyManyOneRed Cslib.Complexity.Karp.vertexCoverDec
    pairedDominationDec :=
  pairedDomination_npComplete.2 _ Cslib.Complexity.Karp.vertexCoverDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.PairedDomination
