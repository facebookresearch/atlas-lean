/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ViewSerializabilityMemNP

/-!
# VIEW SERIALIZABILITY belongs to NP: tests

Tests covering:
* the theorem `viewSerializability_mem_NP` in the form stated for the problem;
* the NP verifier on the empty schedule with zero transactions and with inactive transactions, on a
  schedule with inactive transactions (`n > |S|`) and repeated writes, and on a schedule whose
  final values match every serial order while a read disagrees with every serial order;
* rejection of a malformed instance (transaction index out of range) and a truncated bitstring.
-/

namespace CSLibExtTest.Complexity.NPComplete.ViewSerializabilityMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule MultiversionSerializabilityInstance WellFormed standard finalValue serial)
open MetaMathlibExt.Complexity.NPComplete.ViewSerializability

-- The theorem in the form stated for the problem.
example : viewSerializabilityDec ∈ Cslib.Complexity.NP :=
  viewSerializability_mem_NP

-- The empty schedule is view serializable for zero transactions and for unused transactions.
private theorem empty_accepted (n : ℕ) :
    viewSerializabilityDec (bitEncode ((n, []) : MultiversionSerializabilityInstance)) = true := by
  have hwf : WellFormed (n, []) := fun _ h => nomatch h
  have hser : serial [] (List.range n) = [] := by
    simp only [serial, List.filter_nil]
    induction List.range n with
    | nil => rfl
    | cons _ _ ih => simp
  have hfeas : ViewSerializabilityFeasible (n, []) :=
    ⟨List.range n, List.Perm.refl _, fun _ => by rw [hser], fun _ => by rw [hser]⟩
  simp [viewSerializabilityDec, bitDecode_bitEncode, hwf, hfeas]

-- A schedule with inactive transactions (`n = 5` while only transactions `1` and `4` act) and
-- repeated writes to variable `0` by transaction `1` is view serializable (serial order `4, 1`
-- keeps `T₄`'s initial read before `T₁`'s writes).
private abbrev sparseYes : MultiversionSerializabilityInstance :=
  (5, [(4, 0, false), (1, 0, true), (1, 0, true)])

private theorem sparseYes_accepted : viewSerializabilityDec (bitEncode sparseYes) = true := by
  have hwf : WellFormed sparseYes := by unfold WellFormed; decide
  have hperm : [4, 1, 0, 2, 3].Perm (List.range 5) := by decide
  have hser : serial sparseYes.2 [4, 1, 0, 2, 3] = sparseYes.2 := by decide
  have hfeas : ViewSerializabilityFeasible sparseYes :=
    ⟨[4, 1, 0, 2, 3], hperm, fun _ => by rw [hser], fun _ => by rw [hser]⟩
  simp [viewSerializabilityDec, bitDecode_bitEncode, hwf, hfeas]

-- `w₀(x₀) r₁(x₀) w₀(x₀)`: every serial order leaves the same final value `.app 0 1 []` for `x₀`,
-- but `T₁` reads `T₀`'s first write `.app 0 0 []`, whereas in `[0, 1]` it reads `.app 0 1 []` and
-- in `[1, 0]` it reads `.init 0`.
private abbrev readMismatch : MultiversionSerializabilityInstance :=
  (2, [(0, 0, true), (1, 0, false), (0, 0, true)])

private theorem readMismatch_rejected :
    viewSerializabilityDec (bitEncode readMismatch) = false := by
  have hno : ¬ ViewSerializabilityFeasible readMismatch := by
    rintro ⟨π, hπ, -, hreads⟩
    have hlen : π.length = 2 := by simpa using hπ.length_eq
    have hnd : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
    have hmem : ∀ a ∈ π, a < 2 := fun a ha => by simpa using hπ.subset ha
    match π, hlen, hnd, hmem, hreads with
    | [a, b], _, hnd, hmem, hreads =>
      have ha := hmem a (by simp)
      have hb := hmem b (by simp)
      have hab : a ≠ b := by simpa using hnd
      rcases (show (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h := hreads 1
        have e₁ : readValues readMismatch.2 1 = [.app 0 0 []] := rfl
        have e₂ : readValues (serial readMismatch.2 [0, 1]) 1 = [.app 0 1 []] := rfl
        rw [e₁, e₂] at h
        simp at h
      · have h := hreads 1
        have e₁ : readValues readMismatch.2 1 = [.app 0 0 []] := rfl
        have e₂ : readValues (serial readMismatch.2 [1, 0]) 1 = [.init 0] := rfl
        rw [e₁, e₂] at h
        simp at h
  simp [viewSerializabilityDec, bitDecode_bitEncode, hno]

-- The polynomial-time verifier from `viewSerializability_mem_NP` accepts short certificates for the
-- empty schedule (with `n = 0` and `n = 7`) and `sparseYes`, and rejects all short certificates for
-- `readMismatch`, a malformed instance, and a truncated bitstring.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((0, []) : MultiversionSerializabilityInstance)).length ∧
      R (bitEncode ((0, []) : MultiversionSerializabilityInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode ((7, []) : MultiversionSerializabilityInstance)).length ∧
      R (bitEncode ((7, []) : MultiversionSerializabilityInstance), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sparseYes).length ∧
      R (bitEncode sparseYes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode readMismatch).length →
      R (bitEncode readMismatch, w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((1, [(2, 0, true)]) : MultiversionSerializabilityInstance)).length →
      R (bitEncode ((1, [(2, 0, true)]) : MultiversionSerializabilityInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := viewSerializability_mem_NP
  refine ⟨p, R, hR, (h _).mp (empty_accepted 0), (h _).mp (empty_accepted 7),
    (h _).mp sparseYes_accepted, ?_, ?_, ?_⟩
  · intro w hw
    cases hr : R (bitEncode readMismatch, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [readMismatch_rejected] at ha
      contradiction
  · intro w hw
    have hmal : viewSerializabilityDec
        (bitEncode ((1, [(2, 0, true)]) : MultiversionSerializabilityInstance)) = false := by
      have hnw : ¬ WellFormed ((1, [(2, 0, true)]) : MultiversionSerializabilityInstance) := by
        unfold WellFormed; decide
      simp [viewSerializabilityDec, bitDecode_bitEncode, hnw]
    cases hr : R (bitEncode ((1, [(2, 0, true)]) : MultiversionSerializabilityInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [hmal] at ha
      contradiction
  · intro w hw
    have htr : viewSerializabilityDec [true] = false := by
      have hd : bitDecode (α := MultiversionSerializabilityInstance) [true] = none := rfl
      simp [viewSerializabilityDec, hd]
    cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [htr] at ha
      contradiction

end CSLibExtTest.Complexity.NPComplete.ViewSerializabilityMemNP
