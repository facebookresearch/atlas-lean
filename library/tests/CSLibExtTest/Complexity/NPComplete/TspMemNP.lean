/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TspMemNP

/-!
# TRAVELING SALESPERSON (SYMMETRIC) NP membership tests

The tests decide two cities joined by an edge of weight `3`, whose only tours have length `6`,
with the bound `6` (accepted) and the bound `5` (rejected), and they extract the verifier that NP
membership provides: it accepts a certificate within the polynomial bound for the bound `6` and
rejects every certificate within the polynomial bound for the bound `5`.

The extraction of the verifier follows the tests of `ConjunctiveBooleanQueryMemNP.lean`.
`twoCities_wellFormed`, `twoCities_six_accepted` and `twoCities_five_rejected` adapt
`square_wellFormed`, `square_four_feasible` and the two `tspDec` examples on the square in the
tests of `TspDefs.lean`, and the case analysis of the tours of two cities in
`twoCities_five_infeasible` adapts `tour_four` and `square_three_infeasible` in the same tests.
-/

namespace CSLibExtTest.Complexity.NPComplete.TspMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Tsp

-- Two cities joined by an edge of weight `3`.
private abbrev twoCities : List (List ℕ) := [[0, 3], [3, 0]]

private theorem twoCities_wellFormed (B : ℕ) : WellFormed (2, twoCities, B) := by
  unfold WellFormed; dsimp only; decide

-- The tour `0, 1` goes to city `1` and back, for a length of `3 + 3 = 6`.
private theorem twoCities_six_accepted :
    tspDec (bitEncode ((2, twoCities, 6) : TspInstance)) = true := by
  have hf : TspFeasible (2, twoCities, 6) := ⟨[0, 1], by decide, rfl, by decide, by decide⟩
  simp [tspDec, twoCities_wellFormed, hf]

-- Both tours of the two cities, `0, 1` and `1, 0`, have length `6`, above the bound `5`.
private theorem twoCities_five_infeasible : ¬ TspFeasible (2, twoCities, 5) := by
  rintro ⟨tour, hnd, hlen, hall, hle⟩
  have hperm : (List.range 2).Perm tour :=
    (List.nodup_range.subperm fun v hv => hall v (List.mem_range.mp hv)).perm_of_length_le
      (by simp [hlen])
  have hlt : ∀ v ∈ tour, v < 2 := fun v hv => List.mem_range.mp (hperm.mem_iff.mpr hv)
  rcases tour with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hlen
  have key : ∀ a < 2, ∀ b < 2, [a, b].Nodup → 5 < TourLength twoCities [a, b] := by decide
  exact absurd hle (Nat.not_le.mpr (key a (hlt a (by simp)) b (hlt b (by simp)) hnd))

private theorem twoCities_five_rejected :
    tspDec (bitEncode ((2, twoCities, 5) : TspInstance)) = false := by
  simp [tspDec, twoCities_five_infeasible]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((2, twoCities, 6) : TspInstance)).length ∧
      R (bitEncode ((2, twoCities, 6) : TspInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode ((2, twoCities, 5) : TspInstance)).length →
      R (bitEncode ((2, twoCities, 5) : TspInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := tsp_mem_NP
  refine ⟨p, R, hR, (h _).mp twoCities_six_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode ((2, twoCities, 5) : TspInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [twoCities_five_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.TspMemNP
