/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MonroeApprovalMemNP

/-!
# MONROE MULTIWINNER (approval misrepresentation) NP membership tests

Three voters approve only candidate `0` and the committee has two members: the Monroe criterion
gives each member one or two voters, so some voter is represented by candidate `1`. The tests
decide this instance with misrepresentation bound `0` (rejected) and `1` (accepted), reject an
instance with no voter, and extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MonroeApprovalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MonroeApproval

private theorem accepts_encoding (i : MonroeApprovalInstance) :
    monroeApprovalDec (bitEncode i) = true ↔ WellFormed i ∧ MonroeApprovalFeasible i := by
  simp [monroeApprovalDec, bitDecode_bitEncode]

-- Three voters approving only candidate `0`, a committee of two, misrepresentation bound `r`.
private abbrev crowded (r : ℕ) : MonroeApprovalInstance :=
  (2, [[true, false], [true, false], [true, false]], 2, r)

private theorem crowded_rejected : monroeApprovalDec (bitEncode (crowded 0)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hf := ((accepts_encoding _).1 h).2
  revert hf
  unfold MonroeApprovalFeasible assigned misrepresentation
  decide

private theorem crowded_accepted : monroeApprovalDec (bitEncode (crowded 1)) = true := by
  apply (accepts_encoding _).2
  refine ⟨by unfold WellFormed; decide, Finset.univ, by decide,
    fun v => if (v : ℕ) = 2 then 1 else 0, ?_⟩
  unfold assigned misrepresentation
  decide

-- With no voter, no committee member can represent anyone.
example : monroeApprovalDec (bitEncode ((1, [], 1, 0) : MonroeApprovalInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hf := ((accepts_encoding _).1 h).2
  revert hf
  unfold MonroeApprovalFeasible assigned misrepresentation
  decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (crowded 1)).length ∧
      R (bitEncode (crowded 1), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (crowded 0)).length →
      R (bitEncode (crowded 0), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := monroeApproval_mem_NP
  refine ⟨p, R, hR, (h _).mp crowded_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (crowded 0), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [crowded_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MonroeApprovalMemNP
