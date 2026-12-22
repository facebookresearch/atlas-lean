/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoRainbowDominationDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TwoRainbowDomination

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2`, bound `K`. -/
private abbrev path (K : ℕ) : TwoRainbowDominationInstance := (3, [(0, 1), (1, 2)], K)

/-- Two vertices without an edge, bound `1`. -/
private abbrev apart : TwoRainbowDominationInstance := (2, [], 1)

example (i : TwoRainbowDominationInstance) :
    twoRainbowDominationDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoRainbowDominationFeasible i := by
  simp [twoRainbowDominationDec, bitDecode_bitEncode]

/-- Colors `{0}` and `{1}` on the ends of the path let its middle take no color: weight `2`. -/
private theorem path_feasible : TwoRainbowDominationFeasible (path 2) := by
  refine ⟨fun v => if (v : ℕ) = 0 then {0} else if (v : ℕ) = 2 then {1} else ∅,
    fun v hv c => ?_, by decide⟩
  have : (v : ℕ) = 1 := by
    have := v.isLt; change _ < 3 at this
    dsimp only at hv
    split at hv
    · simp at hv
    · split at hv
      · simp at hv
      · omega
  have hv1 : v = ⟨1, by decide⟩ := Fin.ext this
  subst hv1
  fin_cases c
  · exact ⟨⟨0, by decide⟩, by simp [Graph, Cslib.Complexity.Karp.edgeGraph], by decide⟩
  · exact ⟨⟨2, by decide⟩, by simp [Graph, Cslib.Complexity.Karp.edgeGraph], by decide⟩

/-- Without edges every vertex needs a color of its own: weight `2` exceeds `1`. -/
private theorem apart_infeasible : ¬ TwoRainbowDominationFeasible apart := by
  rintro ⟨f, h0, hs⟩
  have pos : ∀ v, 1 ≤ (f v).card := fun v => by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    intro hv
    obtain ⟨u, hu, -⟩ := h0 v hv 0
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hu
  change ∑ v : Fin 2, (f v).card ≤ 1 at hs
  rw [Fin.sum_univ_two] at hs
  have := pos 0
  have := pos 1
  omega

/-- An uncolored vertex must see both colors: one neighbor colored `{0}` is not enough. -/
example : ¬ TwoRainbowDominationFeasible ((2, [(0, 1)], 1) : TwoRainbowDominationInstance) := by
  rintro ⟨f, h0, hs⟩
  change ∑ v : Fin 2, (f v).card ≤ 1 at hs
  rw [Fin.sum_univ_two] at hs
  have key : ∀ v : Fin 2, f v = ∅ → 2 ≤ (f (1 - v)).card := by
    intro v hv
    have see : ∀ c : Fin 2, c ∈ f (1 - v) := fun c => by
      obtain ⟨u, hu, hc⟩ := h0 v hv c
      have : u = 1 - v := by
        revert hu; fin_cases v <;> fin_cases u <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
      exact this ▸ hc
    calc 2 = (Finset.univ : Finset (Fin 2)).card := rfl
      _ ≤ (f (1 - v)).card := Finset.card_le_card fun c _ => see c
  by_cases h₀ : f 0 = ∅
  · have := key 0 h₀; simp at this; omega
  · by_cases h₁ : f 1 = ∅
    · have := key 1 h₁; simp at this; omega
    · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀)
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₁)
      omega

/-- The decision problem accepts the encoding of the path with bound `2`. -/
example : twoRainbowDominationDec (bitEncode (path 2)) = true := by
  have hw : WellFormed (path 2) := by unfold WellFormed; decide
  simp [twoRainbowDominationDec, bitDecode_bitEncode, hw, path_feasible]

/-- It rejects the encoding of the well-formed instance `apart`. -/
example : WellFormed apart ∧ twoRainbowDominationDec (bitEncode apart) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoRainbowDominationDec, bitDecode_bitEncode, apart_infeasible]

/-- Malformed: an edge listed twice or a loop. -/
example : ¬ WellFormed ((2, [(0, 1), (0, 1)], 2) : TwoRainbowDominationInstance) ∧
    ¬ WellFormed ((2, [(1, 1)], 2) : TwoRainbowDominationInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoRainbowDominationDec [true] = false := by
  have h : bitDecode (α := TwoRainbowDominationInstance) [true] = none := rfl
  simp [twoRainbowDominationDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoRainbowDomination
