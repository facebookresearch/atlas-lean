/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFourThreeColorabilityLinearDominoMaxDegreeFourMemNP

/-!
# Tests for three-colorability of linear domino graphs of maximum degree four
-/

open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLinearDominoMaxDegreeFour
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.ComplexityTheory

-- A single polynomial and verifier work for every valid input. They reject every malformed
-- encoding and every decoded graph violating a restriction, regardless of its coloring.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x i, bitDecode (α := GraphColoringInstance) x = some i →
      ((∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)) ↔
        WellFormed i ∧ GraphColoring.GraphColoringFeasible i)) ∧
    (∀ x, bitDecode (α := GraphColoringInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  classical
  obtain ⟨p, R, hR, h⟩ := threeColorabilityLinearDominoMaxDegreeFour_mem_NP
  refine ⟨p, R, hR, ?_, ?_⟩
  · intro x i hi
    rw [← h x]
    simp [threeColorabilityLinearDominoMaxDegreeFourDec, hi]
  · intro x hx w hw
    apply Bool.eq_false_iff.mpr
    intro ha
    have yes := (h x).mpr ⟨w, hw, ha⟩
    simp [threeColorabilityLinearDominoMaxDegreeFourDec, hx] at yes

private def triangle (k : ℕ) : GraphColoringInstance :=
  (3, [(0, 1), (1, 2), (2, 0)], k)

-- One verifier accepts a bounded witness for the triangle and rejects all bounded witnesses
-- when the same triangle is supplied with four colors.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 3)).length ∧
      R (bitEncode (triangle 3), w)) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (triangle 4)).length →
      R (bitEncode (triangle 4), w) = false) := by
  classical
  obtain ⟨p, R, hR, h⟩ := threeColorabilityLinearDominoMaxDegreeFour_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, ?_⟩
  · have small (H : SimpleGraph (Fin 4)) :
        ¬ H.IsIndContained (GraphColoring.Graph (triangle 3)) := by
      rintro ⟨f⟩
      have hc := Fintype.card_le_of_injective f f.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hc
      exact (by decide : ¬ 4 ≤ 3) hc
    rw [threeColorabilityLinearDominoMaxDegreeFourDec, bitDecode_bitEncode]
    apply decide_eq_true
    refine ⟨⟨?_, rfl, small _, small _, fun v => ?_⟩, ?_⟩
    · unfold GraphColoring.WellFormed triangle
      decide
    · exact (Set.ncard_le_card _).trans (by simp [triangle])
    · have hc := (GraphColoring.Graph (triangle 3)).colorable_of_fintype
      rw [Fintype.card_fin] at hc
      exact hc
  · intro w hw
    apply Bool.eq_false_iff.mpr
    intro ha
    have yes := (h _).mpr ⟨w, hw, ha⟩
    simp [threeColorabilityLinearDominoMaxDegreeFourDec, WellFormed, triangle] at yes
