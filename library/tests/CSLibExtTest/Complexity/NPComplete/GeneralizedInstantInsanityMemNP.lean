/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanityMemNP
import Mathlib.Tactic.FinCases

/-!
# GENERALIZED INSTANT INSANITY NP membership tests

The tests decide a two-cube yes-instance, a well-formed two-cube no-instance and the yes-instance
with its number of colors written in a second, non-canonical way, and they extract the verifier
that NP membership provides: it accepts a short certificate on both encodings of the yes-instance
and rejects every short certificate on the no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.GeneralizedInstantInsanityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity

-- Two cubes, colors `0` and `1`: a front-back and a right-left axis with different colors on
-- their two faces show each color once on every side.
private def yes : GeneralizedInstantInsanityInstance :=
  (2, [((0, 1), (0, 1), (0, 1)), ((1, 0), (1, 0), (1, 0))])

-- Two cubes colored `0` all over: color `1` never shows.
private def zeros : GeneralizedInstantInsanityInstance :=
  (2, [((0, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0))])

private theorem exactlyOnce_two {side : Fin 2 → ℕ} (hne : side 0 ≠ side 1) (h₀ : side 0 < 2)
    (h₁ : side 1 < 2) : ExactlyOnce 2 side := by
  intro col hcol
  by_cases h : side 0 = col
  · refine ⟨0, h, fun q hq => ?_⟩
    fin_cases q
    · rfl
    · exact absurd (h.trans hq.symm) hne
  · refine ⟨1, by omega, fun q hq => ?_⟩
    fin_cases q
    · exact absurd hq h
    · rfl

private theorem yes_feasible : WellFormed yes ∧ GeneralizedInstantInsanityFeasible yes := by
  refine ⟨by unfold WellFormed; decide, fun _ => 0, fun _ => 1, fun _ => false, fun _ => false,
    fun _ => (by decide : (0 : Fin 3) ≠ 1), ?_, ?_, ?_, ?_⟩
  all_goals exact exactlyOnce_two (by decide) (by decide) (by decide)

private theorem yes_accepted : generalizedInstantInsanityDec (bitEncode yes) = true := by
  simpa [generalizedInstantInsanityDec, bitDecode_bitEncode] using yes_feasible

private theorem zeros_rejected : generalizedInstantInsanityDec (bitEncode zeros) = false := by
  have h : ¬ GeneralizedInstantInsanityFeasible zeros := by
    rintro ⟨fb, lr, sf, sr, -, front, -⟩
    have zero : ∀ (q : Fin zeros.2.length) (a : Fin 3) (s : Bool),
        faceColor (zeros.2.get q) a s = 0 := by
      decide
    obtain ⟨q, hq, -⟩ := front 1 (by decide)
    have h₀ := zero q (fb q) (sf q)
    simp only at hq
    omega
  simpa [generalizedInstantInsanityDec, bitDecode_bitEncode] using fun _ => h

-- The payload `[false]` is a second encoding of `2` (the decoder supplies the leading one), so
-- this bit string decodes to `yes`, although it is not `bitEncode yes`.
private def yes' : List Bool := delimit [false] ++ bitEncode yes.2

example : yes' ≠ bitEncode yes := by decide

private theorem yes'_accepted : generalizedInstantInsanityDec yes' = true := by
  have hd : bitDecode (α := GeneralizedInstantInsanityInstance) yes' = some yes := by decide
  simpa [generalizedInstantInsanityDec, hd] using yes_feasible

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yes'.length ∧ R (yes', w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode zeros).length →
      R (bitEncode zeros, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := generalizedInstantInsanity_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yes'_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode zeros, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [zeros_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.GeneralizedInstantInsanityMemNP
