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

The tests decide an instance whose voters are each represented by a candidate they approve, an
instance in which a committee of one leaves a voter misrepresented, an instance in which the
Monroe criterion forces a misrepresented voter, an instance with no voter and an undecodable bit
string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MonroeApprovalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MonroeApproval

private theorem accepts_encoding (i : MonroeApprovalInstance) :
    monroeApprovalDec (bitEncode i) = true ↔ WellFormed i ∧ MonroeApprovalFeasible i := by
  simp [monroeApprovalDec, bitDecode_bitEncode]

-- Two voters approving different candidates, a committee of two, no misrepresentation allowed.
private abbrev split : MonroeApprovalInstance := (2, [[true, false], [false, true]], 2, 0)

private theorem split_accepted : monroeApprovalDec (bitEncode split) = true := by
  apply (accepts_encoding _).2
  refine ⟨by unfold WellFormed; decide, Finset.univ, by decide, fun v => v, ?_⟩
  unfold assigned misrepresentation
  decide

-- With a committee of one, one of the two voters is represented by a candidate it does not
-- approve.
private abbrev single : MonroeApprovalInstance := (2, [[true, false], [false, true]], 1, 0)

private theorem single_rejected : monroeApprovalDec (bitEncode single) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hf := ((accepts_encoding _).1 h).2
  revert hf
  unfold MonroeApprovalFeasible assigned misrepresentation
  decide

-- Three voters approving only candidate `0` and a committee of two: the Monroe criterion gives
-- each member one or two voters, so one voter is represented by candidate `1`.
example : monroeApprovalDec
    (bitEncode ((2, [[true, false], [true, false], [true, false]], 2, 0) :
      MonroeApprovalInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hf := ((accepts_encoding _).1 h).2
  revert hf
  unfold MonroeApprovalFeasible assigned misrepresentation
  decide

example : monroeApprovalDec
    (bitEncode ((2, [[true, false], [true, false], [true, false]], 2, 1) :
      MonroeApprovalInstance)) = true := by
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

example : monroeApprovalDec [true] = false := by
  have hd : bitDecode (α := MonroeApprovalInstance) [true] = none := rfl
  simp [monroeApprovalDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode split).length ∧
      R (bitEncode split, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode single).length →
      R (bitEncode single, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := monroeApproval_mem_NP
  refine ⟨p, R, hR, (h _).mp split_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode single, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [single_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MonroeApprovalMemNP
