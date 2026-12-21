/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OuterstringGraphRecognitionDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.OuterstringGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : OuterstringGraphRecognitionInstance) :
    outerstringGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ OuterstringGraphRecognitionFeasible i := by
  simp [outerstringGraphRecognitionDec, bitDecode_bitEncode]

/-- The vertical segment from `(a, 0)` to `(a, 1)`. -/
private def vert (a : ℝ) : C(unitInterval, ℝ × ℝ) :=
  ⟨fun t => (a, (t : ℝ)), by fun_prop⟩

/-- The diagonal segment from `(0, 0)` to `(1, 1)`. -/
private def diag : C(unitInterval, ℝ × ℝ) :=
  ⟨fun t => ((t : ℝ), (t : ℝ)), by fun_prop⟩

/-- A point of the unit interval other than `0` is positive. -/
private theorem pos_of_ne_zero {t : unitInterval} (h : t ≠ 0) : 0 < (t : ℝ) :=
  lt_of_le_of_ne t.2.1 fun e => h (Subtype.ext e.symm)

/-- A vertical segment standing on the axis is a grounded curve. -/
private theorem vert_grounded (a : ℝ) : IsGroundedCurve (vert a) :=
  ⟨fun _ _ h => Subtype.ext (congrArg Prod.snd h), rfl, fun _ h => pos_of_ne_zero h⟩

/-- The diagonal is a grounded curve. -/
private theorem diag_grounded : IsGroundedCurve diag :=
  ⟨fun _ _ h => Subtype.ext (congrArg Prod.snd h), rfl, fun _ h => pos_of_ne_zero h⟩

/-- The single edge: a vertical segment and the diagonal, which meet at the origin. -/
example : outerstringGraphRecognitionDec
    (bitEncode ((2, [(0, 1)]) : OuterstringGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)]) : OuterstringGraphRecognitionInstance) := by
    unfold WellFormed; decide
  have hne : Set.range (vert 0) ≠ Set.range diag := fun e => by
    have h : ((0 : ℝ), (1 : ℝ)) ∈ Set.range diag := e ▸ ⟨1, rfl⟩
    obtain ⟨t, ht⟩ := h
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    simp only [diag, ContinuousMap.coe_mk] at h1 h2
    linarith
  have hf : OuterstringGraphRecognitionFeasible ((2, [(0,
      1)]) : OuterstringGraphRecognitionInstance) := by
    refine ⟨![vert 0, diag], fun v => ?_, fun u v h => ?_, fun u v huv => ?_⟩
    · fin_cases v
      · exact vert_grounded 0
      · exact diag_grounded
    · fin_cases u <;> fin_cases v <;> first | rfl | (exact absurd h hne) | (exact absurd h.symm hne)
    · have hmeet : (Set.range (vert 0) ∩ Set.range diag).Nonempty :=
        ⟨(0, 0), ⟨0, rfl⟩, ⟨0, rfl⟩⟩
      simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
      fin_cases u <;> fin_cases v <;> simp_all [Set.inter_comm]
  simp [outerstringGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices: the vertical segments at `x = 0` and `x = 1` do not meet. -/
example : outerstringGraphRecognitionDec
    (bitEncode ((2, []) : OuterstringGraphRecognitionInstance)) = true := by
  have hw : WellFormed ((2, []) : OuterstringGraphRecognitionInstance) := by
    unfold WellFormed; decide
  have hdisj : ∀ a b : ℝ, a ≠ b → ¬ (Set.range (vert a) ∩ Set.range (vert b)).Nonempty := by
    rintro a b hab ⟨p, ⟨s, rfl⟩, ⟨t, ht⟩⟩
    exact hab (congrArg Prod.fst ht).symm
  have hf : OuterstringGraphRecognitionFeasible ((2,
      []) : OuterstringGraphRecognitionInstance) := by
    refine ⟨fun v => vert v, fun v => vert_grounded _, fun u v h => ?_, fun u v huv => ?_⟩
    · have h' : Set.range (vert u) = Set.range (vert v) := h
      obtain ⟨t, ht⟩ := h'.subset ⟨0, rfl⟩
      have e := congrArg Prod.fst ht
      simp only [vert, ContinuousMap.coe_mk] at e
      exact Fin.ext (by exact_mod_cast e.symm)
    · simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
        List.not_mem_nil, or_self, and_false, false_iff]
      exact hdisj _ _ fun e => huv (Fin.ext (by exact_mod_cast e))
  simp [outerstringGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- A grounded curve starts on the axis: the vertical segment lifted to start at height `1` is
not grounded. -/
example : ¬ IsGroundedCurve ⟨fun t : unitInterval => ((0 : ℝ), (t : ℝ) + 1), by fun_prop⟩ :=
  fun h => by simpa using h.2.1

/-- A grounded curve touches the axis only at its start: an arch that comes back down is not
grounded. -/
example : ¬ IsGroundedCurve ⟨fun t : unitInterval => ((t : ℝ), (t : ℝ) * (1 - t)), by fun_prop⟩ :=
  fun h => by
    have := h.2.2 1 (by simp)
    simp at this

/-- An edge listed in both directions is malformed, although its graph is the single edge. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : OuterstringGraphRecognitionInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : outerstringGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := OuterstringGraphRecognitionInstance) [true] = none := rfl
  simp [outerstringGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.OuterstringGraphRecognition
