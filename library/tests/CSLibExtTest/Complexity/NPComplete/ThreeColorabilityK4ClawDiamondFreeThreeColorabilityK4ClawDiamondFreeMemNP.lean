/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeThreeColorabilityK4ClawDiamondFreeMemNP

/-!
# Certificate tests for restricted three-colorability
-/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree

-- A single polynomial bound and verifier work for every canonical graph encoding,
-- including graphs that are colorable but fail a structural restriction.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ i : GraphColoring.GraphColoringInstance,
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ↔
        WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  obtain ⟨p, R, hp, h⟩ := threeColorabilityK4ClawDiamondFree_mem_NP
  refine ⟨p, R, hp, fun i => ?_⟩
  rw [← h]
  simp [threeColorabilityK4ClawDiamondFreeDec]

-- For malformed inputs every bounded certificate is rejected.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x, threeColorabilityK4ClawDiamondFreeDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)) ∧
    ∀ x, bitDecode (α := GraphColoring.GraphColoringInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hp, h⟩ := threeColorabilityK4ClawDiamondFree_mem_NP
  refine ⟨p, R, hp, h, fun x hx w hw => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro hr
  have ha := (h x).mpr ⟨w, hw, hr⟩
  simp [threeColorabilityK4ClawDiamondFreeDec, hx] at ha
