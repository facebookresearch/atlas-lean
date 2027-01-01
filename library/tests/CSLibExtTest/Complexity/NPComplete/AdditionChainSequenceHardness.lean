/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AdditionChainSequence.Internal.Reduction
import CSLibExt.Complexity.NPComplete.AdditionChainSequenceHardness

/-!
# SAT reduces to ADDITION CHAIN FOR A SEQUENCE: tests and axioms

Tests the public definitions and theorems of
`CSLibExt.Complexity.NPComplete.AdditionChainSequence.Internal.Reduction` (`colR`, `colQ`,
`colTriples`, `colTriples_length`, triple builders, `ExactCover`, `colProper_iff_exactCover`,
`x3cToACS` and its parts, `x3cToACS_wellFormed`, `exactCover_iff_acsFeasible`) and the consumer
shape and axioms of `satDec_polyManyOneRed_additionChainSequence`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence.Test

open MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence
open MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence.Internal

-- Exact consumer shape of the main reduction theorem.
example :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec additionChainSequenceDec :=
  satDec_polyManyOneRed_additionChainSequence

-- `colR`, `colQ`, `colTriples` and `colTriples_length` on a 3-vertex, 1-edge graph.
example :
    colR [(0, 1)] = 2 ∧
      colQ 3 [(0, 1)] = 25 ∧
      (colTriples 3 [(0, 1)]).length = 60 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [colTriples_length]
  rfl

-- Concrete values of the triple builders and `distinctColorPairs`.
example :
    tripleU 3 2 0 0 0 = (0, 18, 36) ∧
      tripleV 3 2 0 0 0 = (3, 18, 54) ∧
      tripleW 3 2 0 0 0 = (37, 38, 54) ∧
      tripleEu 3 2 0 0 0 = (40, 41, 73) ∧
      tripleEv 3 2 0 1 0 = (46, 47, 74) ∧
      tripleE0 3 2 0 0 1 0 1 = (57, 64, 72) ∧
      distinctColorPairs.length = 6 := by
  decide

-- `colProper_iff_exactCover` on a 3-colorable graph (`n = 3`, one edge) gives an exact cover.
example : ExactCover (colQ 3 [(0, 1)]) (colTriples 3 [(0, 1)]) := by
  refine (colProper_iff_exactCover (n := 3) (es := [(0, 1)]) (by decide) (by decide)).1 ?_
  refine ⟨fun v => if v = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_⟩
  intro e hmem
  simp only [List.mem_singleton] at hmem
  subst hmem
  decide

-- `colProper_iff_exactCover` on the non-3-colorable clique `K₄` rules out an exact cover.
example :
    ¬ ExactCover (colQ 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
        (colTriples 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) := by
  intro hex
  obtain ⟨c, hc⟩ :=
    (colProper_iff_exactCover (n := 4)
      (es := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) (by decide) (by decide)).2 hex
  have h01 : c 0 ≠ c 1 := hc (0, 1) (by decide)
  have h02 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h03 : c 0 ≠ c 3 := hc (0, 3) (by decide)
  have h12 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have h13 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h23 : c 2 ≠ c 3 := hc (2, 3) (by decide)
  have hc0 : (c 0).val < 3 := (c 0).isLt
  have hc1 : (c 1).val < 3 := (c 1).isLt
  have hc2 : (c 2).val < 3 := (c 2).isLt
  have hc3 : (c 3).val < 3 := (c 3).isLt
  have h01' : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have h02' : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
  have h03' : (c 0).val ≠ (c 3).val := fun h => h03 (Fin.ext h)
  have h12' : (c 1).val ≠ (c 2).val := fun h => h12 (Fin.ext h)
  have h13' : (c 1).val ≠ (c 3).val := fun h => h13 (Fin.ext h)
  have h23' : (c 2).val ≠ (c 3).val := fun h => h23 (Fin.ext h)
  omega

-- Positive `ExactCover` witness for `q = 2` on `S = [(0, 1, 2), (3, 4, 5)]`.
private theorem exactCover_q2_yes : ExactCover 2 [(0, 1, 2), (3, 4, 5)] := by
  refine ⟨{(0, 1, 2), (3, 4, 5)}, by decide, fun x hx => ?_⟩
  match x, hx with
  | 0, _ | 1, _ | 2, _ =>
    refine ⟨(0, 1, 2), ⟨by decide, by unfold inT; decide⟩, fun t ht => ?_⟩
    rcases ht with ⟨htC, htIn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at htC
    rcases htC with rfl | rfl
    · rfl
    · exfalso; simp [inT] at htIn
  | 3, _ | 4, _ | 5, _ =>
    refine ⟨(3, 4, 5), ⟨by decide, by unfold inT; decide⟩, fun t ht => ?_⟩
    rcases ht with ⟨htC, htIn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at htC
    rcases htC with rfl | rfl
    · exfalso; simp [inT] at htIn
    · rfl

-- Negative `ExactCover` example for `q = 2` when element `5` occurs in no triple.
private theorem exactCover_q2_no : ¬ ExactCover 2 [(0, 1, 2), (2, 3, 4)] := by
  rintro ⟨C, hCS, hcov⟩
  obtain ⟨t, ⟨htC, htIn⟩, -⟩ := hcov 5 (by decide)
  have htS : t ∈ ([(0, 1, 2), (2, 3, 4)] : List (ℕ × ℕ × ℕ)) := hCS t htC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htS
  rcases htS with rfl | rfl <;> simp [inT] at htIn

-- `x3cToACS` and its parts (`x3cD`, `x3cStride`, `x3cP0`, `x3cPowList`, `x3cRList`, `x3cSList`,
-- `x3cOnes`, `x3cSeq`, `x3cBound`) on `q = 2` and `S = [(0, 1, 2), (3, 4, 5)]`, with bound and
-- well-formedness.
example :
    let S : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (3, 4, 5)]
    x3cD 2 = 4 ∧
      x3cStride 2 = 8 ∧
      x3cP0 2 = 40 ∧
      (x3cPowList 2).length = 41 ∧
      (x3cRList 2 S).length = 2 ∧
      (x3cSList 2 S).length = 2 ∧
      (x3cSeq 2 S).length = 46 ∧
      x3cBound 2 S = 45 ∧
      x3cToACS 2 S = (x3cSeq 2 S, 45) ∧
      0 < x3cOnes 2 ∧
      WellFormed (x3cToACS 2 S) := by
  let S : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (3, 4, 5)]
  have hwf : WellFormed (x3cToACS 2 S) := x3cToACS_wellFormed (by decide) S
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hwf⟩
  exact hwf.2.1 (x3cOnes 2) (by simp [x3cToACS, x3cSeq])

-- `exactCover_iff_acsFeasible` on both the feasible and infeasible `q = 2` instances.
example :
    AdditionChainSequenceFeasible (x3cToACS 2 [(0, 1, 2), (3, 4, 5)]) ∧
      ¬ AdditionChainSequenceFeasible (x3cToACS 2 [(0, 1, 2), (2, 3, 4)]) := by
  refine ⟨?_, ?_⟩
  · exact (exactCover_iff_acsFeasible (by decide) (by decide) (by decide)).1 exactCover_q2_yes
  · intro hfeas
    exact exactCover_q2_no
      ((exactCover_iff_acsFeasible (by decide) (by decide) (by decide)).2 hfeas)

#print axioms satDec_polyManyOneRed_additionChainSequence

end MetaMathlibExt.Complexity.NPComplete.AdditionChainSequence.Test
