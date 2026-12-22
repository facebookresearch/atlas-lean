/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteContractionDefs

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteContraction

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BipartiteContractionInstance) :
    bipartiteContractionDec (bitEncode i) = true ↔ WellFormed i ∧ BipartiteContractionFeasible i := by
  simp [bipartiteContractionDec, bitDecode_bitEncode]

/-- A single vertex needs no contraction, and its graph is bipartite. -/
private theorem feasible_one (es : List (ℕ × ℕ)) (K : ℕ) :
    BipartiteContractionFeasible ((1, es, K) : BipartiteContractionInstance) := by
  refine ⟨1, id, fun x => ?_, by simp, ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun h =>
    absurd (Subsingleton.elim _ _) h.ne⟩⟩
  have : Nonempty ({v : Fin 1 | id v = x} : Set (Fin 1)) := ⟨⟨x, rfl⟩⟩
  exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩

/-- A single vertex is accepted with the bound `0`. -/
example :
    bipartiteContractionDec (bitEncode ((1, [], 0) : BipartiteContractionInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_one _ _⟩

/-- A self-loop is malformed, although the graph it describes, one vertex, is bipartite. -/
example :
    BipartiteContractionFeasible ((1, [(0, 0)], 0) : BipartiteContractionInstance) ∧
      bipartiteContractionDec
        (bitEncode ((1, [(0, 0)], 0) : BipartiteContractionInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)], 0) : BipartiteContractionInstance) := by
    unfold WellFormed; decide
  exact ⟨feasible_one _ _, by simp [bipartiteContractionDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : bipartiteContractionDec [true] = false := by
  have h : bitDecode (α := BipartiteContractionInstance) [true] = none := rfl
  simp [bipartiteContractionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteContraction
