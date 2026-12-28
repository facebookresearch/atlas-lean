/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal.ReductionGraph
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree.Internal

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec simpleMaxCutDegreeThreeDec :=
  satDec_polyManyOneRed_simpleMaxCutDegreeThree

-- Degenerate case: empty edge list on a single vertex is well-formed and preserves acceptance.
example : WellFormed (targetInstance 1 []) :=
  wellFormed_target (by decide) (by simp)

example : simpleMaxCutDegreeThreeDec (bitEncode (targetInstance 1 [])) = true := by
  rw [← target_correct (by decide) (by simp)]
  classical
  simp only [col3Dec, decide_eq_true_eq]
  refine ⟨1, [], rfl, by simp, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩⟩
  intro u v h
  exact absurd (Subsingleton.elim u v) h.ne

-- 3-colorable triangle K3 maps to a yes-instance of SIMPLE MAX CUT with max degree 3.
example : simpleMaxCutDegreeThreeDec
    (bitEncode (targetInstance 3 [(0, 1), (1, 2), (0, 2)])) = true := by
  rw [← target_correct (by decide) (by decide)]
  classical
  simp only [col3Dec, decide_eq_true_eq]
  refine ⟨3, [(0, 1), (1, 2), (0, 2)], rfl, by decide, ⟨SimpleGraph.Coloring.mk id ?_⟩⟩
  intro u v h
  exact h.ne

private theorem target_k4_false : simpleMaxCutDegreeThreeDec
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

-- Non-3-colorable K4 maps to a no-instance.
example : simpleMaxCutDegreeThreeDec
    (bitEncode (targetInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) = false :=
  target_k4_false

-- Malformed target bitstring `[true]` fails `bitDecode` and is rejected.
example : simpleMaxCutDegreeThreeDec [true] = false := by
  have h : bitDecode (α := SimpleMaxCutDegreeThreeInstance) [true] = none := rfl
  simp [simpleMaxCutDegreeThreeDec, h]

-- Malformed SAT input `[true]` fails `decodeCNF` and reduces to the rejected `K4` instance.
example : Cslib.CookLevin.satDec [true] = false := by
  have hdec : Cslib.CookLevin.decodeCNF [true] = none := rfl
  rw [satDec_eq_col3Dec_reduceCol, reduceCol, hdec, noCol,
    target_correct (by decide) (by decide)]
  exact target_k4_false

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutDegreeThreeHardness
