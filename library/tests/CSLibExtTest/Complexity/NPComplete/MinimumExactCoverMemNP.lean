/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumExactCoverMemNP

/-!
# MINIMUM EXACT COVER NP membership tests

The tests decide a yes-instance, a no-instance and the yes-instance with its bound written as a
noncanonical binary payload, and they extract the verifier that NP membership provides: it accepts
a certificate within the length bound on both encodings of the yes-instance and rejects every
certificate within the bound on the no-instance.

The no-instance and the `decide` proofs of feasibility and infeasibility are taken from the
MINIMUM EXACT COVER definition tests (`MinimumExactCoverDefs.lean` in this folder), and the last
example follows the CONJUNCTIVE BOOLEAN QUERY membership tests (`ConjunctiveBooleanQueryMemNP.lean`
in this folder).
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumExactCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumExactCover

-- Four elements and three members: the members `{0, 1}` and `{2, 3}` cover `{0, 1, 2, 3}` with
-- total size `4`.
private def yes : MinimumExactCoverInstance :=
  (4, [[0, 1], [1, 2, 3], [2, 3]], 4)

private theorem yes_feasible : WellFormed yes ∧ MinimumExactCoverFeasible yes := by
  unfold yes
  exact ⟨by unfold WellFormed MetaMathlibExt.Complexity.NPComplete.ExactCover.WellFormed; decide,
    {0, 2}, by decide, by decide⟩

private theorem yes_accepted : minimumExactCoverDec (bitEncode yes) = true := by
  simpa [minimumExactCoverDec, bitDecode_bitEncode] using yes_feasible

-- The same instance with the bound `4` written as the noncanonical payload `[false, false]`, whose
-- missing most significant bit is read as one.
private def yesRaw : List Bool :=
  delimit (bitEncode (4 : ℕ)) ++
    (delimit (bitEncode ([[0, 1], [1, 2, 3], [2, 3]] : List (List ℕ))) ++ [false, false])

private theorem yesRaw_decode : bitDecode (α := MinimumExactCoverInstance) yesRaw = some yes :=
  rfl

private theorem yesRaw_accepted : minimumExactCoverDec yesRaw = true := by
  simpa [minimumExactCoverDec, yesRaw_decode] using yes_feasible

example : yesRaw ≠ bitEncode yes := by decide

-- Three elements and two overlapping members: the only cover uses both, of total size `4`, above
-- the bound `3`.
private def no : MinimumExactCoverInstance :=
  (3, [[0, 1], [1, 2]], 3)

private theorem no_rejected : minimumExactCoverDec (bitEncode no) = false := by
  rw [Bool.eq_false_iff, ne_eq, minimumExactCoverDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, not_and]
  intro _
  unfold MinimumExactCoverFeasible no
  decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode yes).length ∧ R (bitEncode yes, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval yesRaw.length ∧ R (yesRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode no).length →
      R (bitEncode no, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumExactCover_mem_NP
  refine ⟨p, R, hR, (h _).mp yes_accepted, (h _).mp yesRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode no, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [no_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumExactCoverMemNP
