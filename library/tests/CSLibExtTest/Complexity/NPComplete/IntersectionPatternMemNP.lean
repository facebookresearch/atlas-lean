/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntersectionPatternMemNP

/-!
# Tests of INTERSECTION PATTERN membership in NP

One polynomial bound covers singleton matrices with arbitrarily large binary entries, including
noncanonical encodings, and the same verifier rejects a matrix with one empty row.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntersectionPatternMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntersectionPattern

private theorem singleton {x : List Bool} {n : ℕ}
    (hx : bitDecode (α := IntersectionPatternInstance) x = some [[n]]) :
    intersectionPatternDec x = true := by
  simp only [intersectionPatternDec, hx, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun _ => Finset.range n, fun i j => ?_⟩
  simp

-- The payload `[false, false]` also decodes as four, without its final high bit.
private def four : List Bool := delimit (delimit [false, false])

example : four ≠ bitEncode ([[4]] : IntersectionPatternInstance) := by decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ n : ℕ, ∃ w : List Bool, w.length ≤ p.eval (bitEncode [[n]]).length ∧
      R (bitEncode [[n]], w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval four.length ∧ R (four, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → R ([false], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := intersectionPattern_mem_NP
  refine ⟨p, R, hR, fun n => (h _).mp (singleton (bitDecode_bitEncode [[n]])),
    (h _).mp (singleton (n := 4) (by decide)), fun w hw => ?_⟩
  rw [Bool.eq_false_iff]
  intro hr
  have ha := (h [false]).mpr ⟨w, hw, hr⟩
  have hd : bitDecode (α := IntersectionPatternInstance) [false] = some [[]] := by decide
  simp [intersectionPatternDec, hd, WellFormed] at ha

end CSLibExtTest.Complexity.NPComplete.IntersectionPatternMemNP
