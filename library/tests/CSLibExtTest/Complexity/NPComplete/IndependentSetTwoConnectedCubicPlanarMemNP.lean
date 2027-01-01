/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarMemNP

/-! # The verifier on canonical inputs and malformed bit strings -/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar

open BitstringEncoding ComplexityTheory

-- A single verifier works on the original graph predicate, including rejection of
-- malformed instances, and no short witness can make an undecodable input pass.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ i : IndependentSetTwoConnectedCubicPlanarInstance,
      (WellFormed i ∧ IndependentSetTwoConnectedCubicPlanarFeasible i) ↔
        ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ∧
    ∀ x, bitDecode (α := IndependentSetTwoConnectedCubicPlanarInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hr, h⟩ := independentSetTwoConnectedCubicPlanar_mem_NP
  refine ⟨p, R, hr, ?_, ?_⟩
  · intro i
    simpa only [independentSetTwoConnectedCubicPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
      using h (bitEncode i)
  · intro x hx w hw
    apply Bool.eq_false_iff.mpr
    intro he
    have yes := (h x).mpr ⟨w, hw, he⟩
    simp [independentSetTwoConnectedCubicPlanarDec, hx] at yes

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar
