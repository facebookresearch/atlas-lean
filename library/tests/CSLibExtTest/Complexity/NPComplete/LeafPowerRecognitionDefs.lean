/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LeafPowerRecognitionDefs

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : LeafPowerRecognitionInstance) :
    leafPowerRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ LeafPowerRecognitionFeasible i := by
  simp [leafPowerRecognitionDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := LeafPowerRecognitionInstance

/-- A one-vertex tree is a leaf root of the one-vertex graph, whatever its edge list. -/
private theorem one_feasible (es : List (ℕ × ℕ)) :
    LeafPowerRecognitionFeasible ((1, es) : Inst) := by
  refine ⟨1, ⊥, id, 0, SimpleGraph.isAcyclic_bot, fun a b => ?_, Function.injective_id,
    fun x => ?_, fun u v huv => absurd (Subsingleton.elim u v) huv⟩
  · rw [Subsingleton.elim a b]
  · simp only [SimpleGraph.neighborSet_bot, Set.subsingleton_empty, true_iff]
    exact ⟨x, rfl⟩

/-- The one-vertex graph is a leaf power: accepted. -/
example : leafPowerRecognitionDec (bitEncode ((1, []) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, one_feasible []⟩

/-- The empty graph is a leaf power of the empty tree. -/
example : LeafPowerRecognitionFeasible ((0, []) : Inst) :=
  ⟨0, ⊥, Fin.elim0, 0, SimpleGraph.isAcyclic_bot, fun a => a.elim0, fun a => a.elim0,
    fun x => x.elim0, fun u => u.elim0⟩

/-- A self-loop is malformed, although the graph drops it and stays a leaf power. -/
example : LeafPowerRecognitionFeasible ((1, [(0, 0)]) : Inst) ∧
    ¬ WellFormed ((1, [(0, 0)]) : Inst) :=
  ⟨one_feasible _, by unfold WellFormed; decide⟩

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : Inst) := by unfold WellFormed; decide

/-- An endpoint outside the vertex set is malformed. -/
example : ¬ WellFormed ((1, [(0, 1)]) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : leafPowerRecognitionDec [true] = false := by
  have h : bitDecode (α := LeafPowerRecognitionInstance) [true] = none := rfl
  simp [leafPowerRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition
