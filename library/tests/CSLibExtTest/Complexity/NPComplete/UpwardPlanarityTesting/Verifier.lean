/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Verifier

/-!
# Empty input and empty graph

The verifier must distinguish an undecodable string from the encoding of the empty graph.
-/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting

example (h : ∀ i, WellFormed i → (UpwardPlanarityTestingFeasible i ↔ Extension i)) :
    ∃ (q : Polynomial ℕ) (V : List Bool × List Bool → Bool), IsPolyTime V ∧
      (∀ w, w.length ≤ q.eval 0 → V ([], w) = false) ∧
      ∃ w, V (bitEncode ((0, []) : UpwardPlanarityTestingInstance), w) = true := by
  obtain ⟨q, V, poly, spec⟩ := memNP_of_extension h
  refine ⟨q, V, poly, fun w hw => ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hv
    have : upwardPlanarityTestingDec [] = true := (spec []).mpr ⟨w, hw, hv⟩
    exact Bool.false_ne_true this
  · have yes : upwardPlanarityTestingDec
        (bitEncode ((0, []) : UpwardPlanarityTestingInstance)) = true := by
      simp only [upwardPlanarityTestingDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact ⟨⟨.nil, by simp, fun v => Fin.elim0 v⟩, Fin.elim0, fun v => Fin.elim0 v,
        fun v => Fin.elim0 v, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
    obtain ⟨w, -, hw⟩ := (spec _).mp yes
    exact ⟨w, hw⟩
