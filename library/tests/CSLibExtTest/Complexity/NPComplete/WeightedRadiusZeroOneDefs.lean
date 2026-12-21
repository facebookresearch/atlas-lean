/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.WeightedDiameter (WeightedDiameterInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WeightedDiameterInstance) :
    weightedRadiusZeroOneDec (bitEncode i) = true ↔ WellFormed i ∧ WeightedRadiusTrees.WeightedRadiusFeasible i := by
  simp [weightedRadiusZeroOneDec, bitDecode_bitEncode]

/-- On one vertex the one-vertex path joins every pair of vertices, with length `0`. -/
private theorem nilPath (u v : Fin 1) :
    ∃ p : (WeightedDiameter.Graph ((1, [], [], 1) : WeightedDiameter.WeightedDiameterInstance)).Walk u v,
      p.IsPath ∧ WeightedDiameter.weightedLength ((1, [], [], 1) :
        WeightedDiameter.WeightedDiameterInstance) [] p ≤ 1 := by
  obtain rfl := Subsingleton.elim u v
  exact ⟨.nil, .nil, by simp [WeightedDiameter.weightedLength]⟩

/-- One vertex has radius `0`, within `K = 1`. -/
example :
    weightedRadiusZeroOneDec (bitEncode ((1, [], [], 1) : WeightedDiameterInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold WeightedDiameter.WellFormed; decide, by simp, rfl⟩, [],
    List.Perm.refl _, 0, nilPath 0⟩

/-- Two vertices without an edge are not joined by any walk. -/
private theorem no_walk {u v : Fin 2} (huv : u ≠ v)
    (p : (WeightedDiameter.Graph ((2, [], [], 1) : WeightedDiameterInstance)).Walk u v) :
    False := by
  have hbot : WeightedDiameter.Graph ((2, [], [], 1) : WeightedDiameterInstance) = ⊥ := by
    ext u v
    simp [WeightedDiameter.Graph, Cslib.Complexity.Karp.edgeGraph]
  have := p.reachable
  rw [hbot, SimpleGraph.reachable_bot] at this
  exact huv this

/-- Two vertices without an edge have no centre. -/
example :
    WellFormed ((2, [], [], 1) : WeightedDiameterInstance) ∧
      weightedRadiusZeroOneDec (bitEncode ((2, [], [], 1) : WeightedDiameterInstance)) =
        false := by
  have hf : ¬ WeightedRadiusTrees.WeightedRadiusFeasible
      ((2, [], [], 1) : WeightedDiameterInstance) := by
    rintro ⟨ℓ, -, c, h⟩
    have hc : c ≠ (if c = 0 then 1 else 0) := by fin_cases c <;> decide
    obtain ⟨p, -⟩ := h (if c = 0 then 1 else 0)
    exact no_walk hc p
  exact ⟨⟨by unfold WeightedDiameter.WellFormed; decide, by simp, rfl⟩,
    by simp [weightedRadiusZeroOneDec, bitDecode_bitEncode, hf]⟩

/-- A bound other than `1` is malformed. -/
example : ¬ WellFormed ((1, [], [], 2) : WeightedDiameterInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedRadiusZeroOneDec [true] = false := by
  have h : bitDecode (α := WeightedDiameterInstance) [true] = none := rfl
  simp [weightedRadiusZeroOneDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne
