/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HullNumberBipartiteHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.ColorCorrect

/-!
# Testing the SAT reduction to HULL NUMBER on bipartite graphs

Executable checks of `emitInstance ∘ reduceCsp ∘ reduceCol` on yes-instances, no-instances, and
malformed bit strings, comparing decoded outputs with `colorInstance` and checking the public
reduction theorem `satDec_polyManyOneRed_hullNumberBipartite`.
-/

namespace CSLibExtTest.Complexity.NPComplete.HullNumberBipartiteHardness

open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite

private abbrev red : List Bool → List Bool :=
  emitInstance ∘ reduceCsp ∘ reduceCol

-- Decoded reduction output on the empty conjunction `encodeCNF []` matches `colorInstance`.
example : bitDecode (α := HullNumberBipartiteInstance) (red (encodeCNF [])) =
    some (colorInstance 3 [(1, 2), (0, 2), (0, 1)] 4) := by
  have hst : (colSt []).next = 3 ∧ (colSt []).em.reverse = [(1, 2), (0, 2), (0, 1)] ∧
      pOf 3 3 = 4 := by decide
  simp only [red, Function.comp_apply, reduceCol, decodeCNF_encodeCNF, toCol,
    hst.1, hst.2.1, reduceCsp, decodeE_encodeE, emitInstance_csp, bitDecode_bitEncode,
    List.length_cons, List.length_nil, hst.2.2]

-- Concrete vertex count and hull budget on the empty conjunction (base triangle, p = 4, K = 10).
example : ((colorInstance 3 [(1, 2), (0, 2), (0, 1)] 4).1,
    (colorInstance 3 [(1, 2), (0, 2), (0, 1)] 4).2.2) = (448, 10) := by
  decide

-- The empty conjunction reduces to a yes-instance of HULL NUMBER on bipartite graphs.
example : hullNumberBipartiteDec (red (encodeCNF [])) = true := by
  have hg := colGood_colSt []
  have h1 : hullNumberBipartiteDec (red (encodeCNF [])) = col3Dec (reduceCol (encodeCNF [])) := by
    simp only [red, Function.comp_apply, reduceCol, decodeCNF_encodeCNF, toCol]
    exact (correct_on_graph hg.three_le fun e he => hg.em_lt e (List.mem_reverse.mp he)).symm
  rw [h1, ← satDec_eq_col3Dec_reduceCol, satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

-- Decoded reduction output on an empty clause `encodeCNF [[]]` matches `colorInstance`.
example : bitDecode (α := HullNumberBipartiteInstance) (red (encodeCNF [[]])) =
    some (colorInstance 4 [(3, 2), (3, 1), (3, 0), (1, 2), (0, 2), (0, 1)] 5) := by
  have hst : (colSt [[]]).next = 4 ∧
      (colSt [[]]).em.reverse = [(3, 2), (3, 1), (3, 0), (1, 2), (0, 2), (0, 1)] ∧
      pOf 4 6 = 5 := by decide
  simp only [red, Function.comp_apply, reduceCol, decodeCNF_encodeCNF, toCol,
    hst.1, hst.2.1, reduceCsp, decodeE_encodeE, emitInstance_csp, bitDecode_bitEncode,
    List.length_cons, List.length_nil, hst.2.2]

-- Concrete vertex count and hull budget on an empty clause (K_4, p = 5, K = 13).
example : ((colorInstance 4 [(3, 2), (3, 1), (3, 0), (1, 2), (0, 2), (0, 1)] 5).1,
    (colorInstance 4 [(3, 2), (3, 1), (3, 0), (1, 2), (0, 2), (0, 1)] 5).2.2) = (1087, 13) := by
  decide

-- An empty clause reduces to a no-instance of HULL NUMBER on bipartite graphs.
example : hullNumberBipartiteDec (red (encodeCNF [[]])) = false := by
  have hg := colGood_colSt [[]]
  have h1 : hullNumberBipartiteDec (red (encodeCNF [[]])) =
      col3Dec (reduceCol (encodeCNF [[]])) := by
    simp only [red, Function.comp_apply, reduceCol, decodeCNF_encodeCNF, toCol]
    exact (correct_on_graph hg.three_le fun e he => hg.em_lt e (List.mem_reverse.mp he)).symm
  rw [h1, ← satDec_eq_col3Dec_reduceCol, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

-- Decoded reduction output on malformed input `[]` matches `colorInstance` on `K_4`.
example : bitDecode (α := HullNumberBipartiteInstance) (red []) =
    some (colorInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 5) := by
  have hnil : decodeCNF [] = none := rfl
  have hp : pOf 4 6 = 5 := by decide
  simp only [red, Function.comp_apply, reduceCol, hnil, noCol,
    reduceCsp, decodeE_encodeE, emitInstance_csp, bitDecode_bitEncode,
    List.length_cons, List.length_nil, hp]

-- Concrete vertex count and hull budget on malformed input `[]` (K_4, p = 5, K = 13).
example : ((colorInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 5).1,
    (colorInstance 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] 5).2.2) = (1087, 13) := by
  decide

-- Malformed input `[]` reduces to a no-instance of HULL NUMBER on bipartite graphs.
example : hullNumberBipartiteDec (red []) = false := by
  have hnil : decodeCNF [] = none := rfl
  have h1 : hullNumberBipartiteDec (red []) = col3Dec noCol := by
    simp only [red, Function.comp_apply, reduceCol, hnil, noCol]
    exact (correct_on_graph (by decide) (by decide)).symm
  rw [h1]
  exact col3Dec_noCol

-- Public reduction theorem distinguishes satisfiable, unsatisfiable, and malformed inputs.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hullNumberBipartiteDec (f (encodeCNF [])) = true ∧
    hullNumberBipartiteDec (f (encodeCNF [[(0, true)]])) = true ∧
    hullNumberBipartiteDec (f (encodeCNF [[]])) = false ∧
    hullNumberBipartiteDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    hullNumberBipartiteDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hullNumberBipartite
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h1 := hv [(0, true)] (by simp)
    have h2 := hv [(0, false)] (by simp)
    simp_all
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.HullNumberBipartiteHardness
