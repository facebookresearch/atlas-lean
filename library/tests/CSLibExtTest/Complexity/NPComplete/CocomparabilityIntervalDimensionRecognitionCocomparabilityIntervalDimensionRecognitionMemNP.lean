/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognitionCocomparabilityIntervalDimensionRecognitionMemNP

namespace CSLibExtTest.Complexity.NPComplete
namespace CocomparabilityIntervalDimensionRecognitionCocomparabilityIntervalDimensionRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CocomparabilityIntervalDimensionRecognition

example : cocomparabilityIntervalDimensionRecognitionDec 4 ∈ Cslib.Complexity.NP :=
  cocomparabilityIntervalDimensionRecognition_mem_NP 4 (by decide)

private abbrev graph : CocomparabilityIntervalDimensionRecognitionInstance :=
  (5, [(0, 1), (2, 3)])

private def point (v : Fin 5) : ℕ := v.val / 2

set_option synthInstance.maxSize 1024 in
/-- Two pairs of coincident point intervals and a later point realize two edges and an isolate. -/
private theorem accepted : cocomparabilityIntervalDimensionRecognitionDec 5 (bitEncode graph) := by
  have hgraph : ∀ u v : Fin 5,
      (u ≠ v ∧ ¬ (u ≠ v ∧
        ((u.val, v.val) ∈ graph.2 ∨ (v.val, u.val) ∈ graph.2))) ↔
      point u < point v ∨ point v < point u := by decide
  simp only [cocomparabilityIntervalDimensionRecognitionDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, (fun u v => point u < point v),
    { irrefl := fun v => lt_irrefl (point v), trans := fun _ _ _ => lt_trans }, ?_, 1, by decide,
    fun _ v => (point v : ℝ), fun _ v => (point v : ℝ), fun _ _ => le_rfl, ?_⟩
  · intro u v
    rw [SimpleGraph.compl_adj]
    exact hgraph u v
  · intro u v
    simp

example : ∃ (p : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime verify ∧
      ∃ w, w.length ≤ p.eval (bitEncode graph).length ∧ verify (bitEncode graph, w) := by
  obtain ⟨p, verify, hpoly, hspec⟩ :=
    cocomparabilityIntervalDimensionRecognition_mem_NP 5 (by decide)
  exact ⟨p, verify, hpoly, (hspec _).mp accepted⟩

end CocomparabilityIntervalDimensionRecognitionCocomparabilityIntervalDimensionRecognitionMemNP
end CSLibExtTest.Complexity.NPComplete
