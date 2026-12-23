/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedKMemNP

/-!
# Fixed length four: two edge-disjoint paths may meet at an interior vertex
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedKMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedK
open MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPaths
open Cslib.Complexity.Karp (edgeGraph)

-- Both paths pass through 2. Some edges are listed backwards.
private abbrev crossing : FixedLengthInstance :=
  (7, [(0, 1), (1, 2), (2, 3), (3, 6), (4, 0), (2, 4), (5, 2), (6, 5)], 0, 6, 2)

private def route (a b : Fin 7) (ha : a = 1 ∧ b = 3 ∨ a = 4 ∧ b = 5) :
    (edgeGraph 7 crossing.2.1).Path 0 6 := by
  refine ⟨.cons (v := a) ?_ (.cons (v := 2) ?_ (.cons (v := b) ?_ (.cons ?_ .nil))), ?_⟩
  iterate 4
    · rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [edgeGraph]
  rw [SimpleGraph.Walk.isPath_def]
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem accepted : fixedLengthDec 4 (bitEncode crossing) = true := by
  classical
  simp only [fixedLengthDec, bitDecode_bitEncode, decide_eq_true_eq]
  let P : Fin 2 → (edgeGraph 7 crossing.2.1).Path 0 6 :=
    fun i => if i = 0 then route 1 3 (by decide) else route 4 5 (by decide)
  refine ⟨by unfold WellFormed; decide, by decide, by decide, P, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | unfold P; decide
  · intro i
    fin_cases i <;> rfl

-- At the threshold K = 4 a bounded certificate exists, but none can certify truncated input.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode crossing).length ∧
      V (bitEncode crossing, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ V ([true], w) = true := by
  obtain ⟨p, V, hv, spec⟩ := maximumFixedLengthEdgeDisjointPathsFixedK_mem_NP 4 le_rfl
  refine ⟨p, V, hv, (spec _).mp accepted, ?_⟩
  rw [← show [true].length = 1 from rfl, ← spec]
  have h : bitDecode (α := FixedLengthInstance) [true] = none := rfl
  simp [fixedLengthDec, h]

end CSLibExtTest.Complexity.NPComplete.MaximumFixedLengthEdgeDisjointPathsFixedKMemNP
