/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BookThicknessTwoMemNP

/-!
# Tests for the two-page embedding verifier

Every graph with no edges has a short certificate, regardless of the binary vertex count.
Listing the same edge in both directions precludes a short certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.BookThicknessTwoMemNP

open MetaMathlibExt.Complexity.NPComplete.BookThicknessTwo
open MetaMathlibExt.BitstringEncoding

private def emptyInput (n : ℕ) := bitEncode ((n, []) : BookThicknessTwoInstance)

private def malformed := bitEncode ((2, [(0, 1), (1, 0)]) : BookThicknessTwoInstance)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (emptyInput n).length ∧ V (emptyInput n, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval malformed.length → V (malformed, w) = false) := by
  obtain ⟨p, V, hV, hv⟩ := bookThicknessTwo_mem_NP
  refine ⟨p, V, hV, fun n => (hv _).mp ?_, fun w hw => ?_⟩
  · simp only [emptyInput, bookThicknessTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
    refine ⟨by simp [WellFormed], Fin.val, Fin.val_injective, fun _ => 0, ?_⟩
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | mk a b => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at he
  · have h : ¬ WellFormed (2, [(0, 1), (1, 0)]) := by unfold WellFormed; decide
    apply Bool.eq_false_iff.mpr
    intro hyes
    have ha := (hv _).mpr ⟨w, hw, hyes⟩
    simp [malformed, bookThicknessTwoDec, bitDecode_bitEncode, h] at ha

end CSLibExtTest.Complexity.NPComplete.BookThicknessTwoMemNP
