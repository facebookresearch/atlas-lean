/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoxicityTwoMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for BOXICITY AT MOST 2 in NP

Tests included in this file:
- `boxicityTwoDec` accepts the 4-cycle `C₄` (a boxicity-2 graph that is not an interval graph),
  the complete graph `K₃` (boxicity 0), and every edgeless graph `(n, [])` regardless of `n`
  (including `n = 0`).
- `boxicityTwoDec` rejects undecodable bitstrings (`[]` and `[true]`) and malformed instances
  (self-loop `(2, [(0, 0)])`, out-of-range vertex `(2, [(0, 2)])`, and reversed duplicate edge
  `(3, [(0, 1), (1, 0)])`).
- The NP verifier witnessed by `boxicityTwo_mem_NP` accepts `C₄` and every edgeless graph `(n, [])`
  with a polynomially bounded certificate and rejects the self-loop, reversed duplicate edge, and
  `[true]` inputs for all short certificates.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoxicityTwoMemNP

open MetaMathlibExt.Complexity.NPComplete.BoxicityTwo
open MetaMathlibExt.BitstringEncoding

private abbrev cycle4 : BoxicityTwoInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])
private abbrev triangle3 : BoxicityTwoInstance := (3, [(0, 1), (1, 2), (0, 2)])
private abbrev selfLoop : BoxicityTwoInstance := (2, [(0, 0)])
private abbrev outOfRange : BoxicityTwoInstance := (2, [(0, 2)])
private abbrev reversedDup : BoxicityTwoInstance := (3, [(0, 1), (1, 0)])

private theorem cycle4_yes : boxicityTwoDec (bitEncode cycle4) = true := by
  classical
  simp only [boxicityTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed cycle4; decide, ?_⟩
  let lo : Fin 4 → ℝ × ℝ
    | 0 => (0, 0)
    | 1 => (1, 0)
    | 2 => (0, 1)
    | 3 => (0, 0)
  let hi : Fin 4 → ℝ × ℝ
    | 0 => (1, 0)
    | 1 => (1, 1)
    | 2 => (1, 1)
    | 3 => (0, 1)
  refine ⟨lo, hi, fun v => by fin_cases v <;> simp [lo, hi], fun u v huv => ?_⟩
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | (constructor
       · intro _
         first
           | (refine ⟨(1, 0), ?_, ?_⟩ <;> simp [lo, hi]; done)
           | (refine ⟨(1, 1), ?_, ?_⟩ <;> simp [lo, hi]; done)
           | (refine ⟨(0, 1), ?_, ?_⟩ <;> simp [lo, hi]; done)
           | (refine ⟨(0, 0), ?_, ?_⟩ <;> simp [lo, hi]; done)
       · intro _; simp [Graph, Cslib.Complexity.Karp.edgeGraph, cycle4])
    | (constructor
       · intro h; simp [Graph, Cslib.Complexity.Karp.edgeGraph, cycle4] at h
       · rintro ⟨⟨x, y⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
         simp [lo, hi] at h1l h1u h2l h2u
         linarith)

private theorem triangle3_yes : boxicityTwoDec (bitEncode triangle3) = true := by
  classical
  simp only [boxicityTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed triangle3; decide, fun _ => (0, 0), fun _ => (0, 0),
    fun _ => le_rfl, fun u v huv => ?_⟩
  constructor
  · intro _
    exact ⟨(0, 0), by simp, by simp⟩
  · intro _
    fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, triangle3]

private theorem edgeless_yes (n : ℕ) :
    boxicityTwoDec (bitEncode ((n, []) : BoxicityTwoInstance)) = true := by
  classical
  simp only [boxicityTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun v => ((v.val : ℝ), 0), fun v => ((v.val : ℝ), 0),
    fun _ => le_rfl, fun u v huv => ?_⟩
  constructor
  · intro h
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  · rintro ⟨⟨x, y⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    have hxu : x = (u.val : ℝ) := le_antisymm h1u.1 h1l.1
    have hxv : x = (v.val : ℝ) := le_antisymm h2u.1 h2l.1
    exact False.elim (huv (Fin.ext (Nat.cast_injective (hxu.symm.trans hxv))))

example : boxicityTwoDec (bitEncode cycle4) = true := cycle4_yes

example : boxicityTwoDec (bitEncode triangle3) = true := triangle3_yes

example : boxicityTwoDec (bitEncode ((0, []) : BoxicityTwoInstance)) = true := edgeless_yes 0

example : boxicityTwoDec [] = false := by
  have h : bitDecode (α := BoxicityTwoInstance) [] = none := rfl
  simp [boxicityTwoDec, h]

example : boxicityTwoDec [true] = false := by
  have h : bitDecode (α := BoxicityTwoInstance) [true] = none := rfl
  simp [boxicityTwoDec, h]

example : boxicityTwoDec (bitEncode selfLoop) = false := by
  classical
  have hw : ¬ WellFormed selfLoop := by unfold WellFormed selfLoop; decide
  simp [boxicityTwoDec, bitDecode_bitEncode, hw]

example : boxicityTwoDec (bitEncode outOfRange) = false := by
  classical
  have hw : ¬ WellFormed outOfRange := by unfold WellFormed outOfRange; decide
  simp [boxicityTwoDec, bitDecode_bitEncode, hw]

example : boxicityTwoDec (bitEncode reversedDup) = false := by
  classical
  have hw : ¬ WellFormed reversedDup := by unfold WellFormed reversedDup; decide
  simp [boxicityTwoDec, bitDecode_bitEncode, hw]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode cycle4).length ∧
      V (bitEncode cycle4, w) = true) ∧
    (∀ n, ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((n, []) : BoxicityTwoInstance)).length ∧
      V (bitEncode ((n, []) : BoxicityTwoInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode selfLoop).length →
      V (bitEncode selfLoop, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode reversedDup).length →
      V (bitEncode reversedDup, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval [true].length → V ([true], w) = false) := by
  obtain ⟨p, V, hV, hiff⟩ := boxicityTwo_mem_NP
  refine ⟨p, V, hV, (hiff _).mp cycle4_yes, fun n => (hiff _).mp (edgeless_yes n), ?_, ?_, ?_⟩
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hacc
    have hno : ¬ WellFormed selfLoop := by unfold WellFormed selfLoop; decide
    have hdec := (hiff _).mpr ⟨w, hw, hacc⟩
    simp [boxicityTwoDec, bitDecode_bitEncode, hno] at hdec
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hacc
    have hno : ¬ WellFormed reversedDup := by unfold WellFormed reversedDup; decide
    have hdec := (hiff _).mpr ⟨w, hw, hacc⟩
    simp [boxicityTwoDec, bitDecode_bitEncode, hno] at hdec
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro hacc
    have hd : bitDecode (α := BoxicityTwoInstance) [true] = none := rfl
    have hdec := (hiff _).mpr ⟨w, hw, hacc⟩
    simp [boxicityTwoDec, hd] at hdec

end CSLibExtTest.Complexity.NPComplete.BoxicityTwoMemNP
