/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal.ReductionGraph
import Mathlib.Tactic.FinCases

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutDegreeThreeReductionGraph

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal

-- Degenerate case: empty edge list on a single vertex is well-formed and accepted.
example : WellFormed (targetInstance 1 []) :=
  wellFormed_target (by decide) (by simp)

example : simpleMaxCutDegreeThreeDec (bitEncode (targetInstance 1 [])) = true := by
  rw [← target_correct (by decide) (by simp)]
  classical
  simp only [col3Dec, decide_eq_true_eq]
  refine ⟨1, [], rfl, by simp, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩⟩
  intro u v h
  exact absurd (Subsingleton.elim u v) h.ne

-- 3-colorable triangle K3 maps to a well-formed yes-instance of SIMPLE MAX CUT with max degree 3.
example : WellFormed (targetInstance 3 [(0, 1), (1, 2), (0, 2)]) :=
  wellFormed_target (by decide) (by decide)

example : simpleMaxCutDegreeThreeDec
    (bitEncode (targetInstance 3 [(0, 1), (1, 2), (0, 2)])) = true := by
  rw [← target_correct (by decide) (by decide)]
  classical
  simp only [col3Dec, decide_eq_true_eq]
  refine ⟨3, [(0, 1), (1, 2), (0, 2)], rfl, by decide, ⟨SimpleGraph.Coloring.mk id ?_⟩⟩
  intro u v h
  exact h.ne

-- Non-3-colorable K4 maps to a well-formed no-instance.
example : WellFormed
    (targetInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) :=
  wellFormed_target (by decide) (by decide)

example : simpleMaxCutDegreeThreeDec
    (bitEncode (targetInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false := by
  rw [← target_correct (by decide) (by decide)]
  classical
  simp only [col3Dec, decide_eq_false_iff_not]
  rintro ⟨n, es, henc, -, ⟨col⟩⟩
  have hdec := decodeE_encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  rw [← henc, decodeE_encodeE] at hdec
  injection hdec with hpair
  injection hpair with hn hes
  subst hn; subst hes
  have hadj : ∀ u v : Fin 4, u ≠ v →
      (edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]).Adj u v := by
    intro u v hne
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    refine ⟨hne, ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  have hinj : Function.Injective col := by
    intro u v heq
    by_contra hne
    exact col.valid (hadj u v hne) heq
  have hcard := Fintype.card_le_of_injective col hinj
  simp at hcard

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutDegreeThreeReductionGraph
