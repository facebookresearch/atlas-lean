/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumSumOfAlphaPowersMemNP

/-!
# MINIMUM SUM OF `α`-TH POWERS: NP membership tests

The tests instantiate NP membership for exponents `α = 2` and `α = 3`, extract the verifier that NP
membership provides, and verify its behavior on a yes-instance, a non-canonical encoding of that
yes-instance, a no-instance, a malformed instance with a zero size, and a truncated bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumSumOfAlphaPowersMemNP

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers

/-- Two items of size `1` with `K = 2` sets and bound `J`. -/
private abbrev pair (J : ℕ) : MinimumSumOfAlphaPowersInstance := ([1, 1], 2, J)

/-- With `α = 2`, splitting `[1, 1]` into two bins gives `1^2 + 1^2 = 2`. -/
private theorem pair_two_accepted : minimumSumOfAlphaPowersDec 2 (bitEncode (pair 2)) = true := by
  have hw : WellFormed (pair 2) := by unfold WellFormed; decide
  have hf : MinimumSumOfAlphaPowersFeasible 2 (pair 2) := by
    unfold MinimumSumOfAlphaPowersFeasible; decide
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw, hf]

/-- With `α = 2`, every partition of `[1, 1]` into two bins has cost `2` or `4`, above `1`. -/
private theorem pair_one_rejected : minimumSumOfAlphaPowersDec 2 (bitEncode (pair 1)) = false := by
  have hf : ¬ MinimumSumOfAlphaPowersFeasible 2 (pair 1) := by
    unfold MinimumSumOfAlphaPowersFeasible; decide
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hf]

/-- A non-canonical encoding of `pair 2` writing `K = 2` and `J = 2` as `[false]`. -/
private def pairTwoRaw : List Bool :=
  delimit (bitEncode ([1, 1] : List ℕ)) ++ (delimit [false] ++ [false])

example : pairTwoRaw ≠ bitEncode (pair 2) := by decide

private theorem pairTwoRaw_accepted : minimumSumOfAlphaPowersDec 2 pairTwoRaw = true := by
  have hd : bitDecode (α := MinimumSumOfAlphaPowersInstance) pairTwoRaw = some (pair 2) := by
    decide
  rw [← pair_two_accepted]
  simp only [minimumSumOfAlphaPowersDec, hd, bitDecode_bitEncode]

/-- Malformed instance with zero sizes is rejected. -/
private theorem malformed_rejected :
    minimumSumOfAlphaPowersDec 2 (bitEncode (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance)) =
      false := by
  have hw : ¬ WellFormed (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance) := by
    unfold WellFormed; decide
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated encoding and is rejected. -/
private theorem truncated_rejected : minimumSumOfAlphaPowersDec 2 [true] = false := by
  have h : bitDecode (α := MinimumSumOfAlphaPowersInstance) [true] = none := rfl
  simp [minimumSumOfAlphaPowersDec, h]

/-- The empty bit string does not decode to an instance and is rejected. -/
private theorem empty_rejected : minimumSumOfAlphaPowersDec 2 [] = false := by
  have h : bitDecode (α := MinimumSumOfAlphaPowersInstance) [] = none := rfl
  simp [minimumSumOfAlphaPowersDec, h]

/-- Malformed instances with `K = 0`, `K > |A|`, or `J = 0` are rejected. -/
private theorem zero_K_rejected :
    minimumSumOfAlphaPowersDec 2 (bitEncode (([1], 0, 1) : MinimumSumOfAlphaPowersInstance)) =
      false := by
  have hw : ¬ WellFormed (([1], 0, 1) : MinimumSumOfAlphaPowersInstance) := by
    unfold WellFormed; decide
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw]

private theorem large_K_rejected :
    minimumSumOfAlphaPowersDec 2 (bitEncode (([1], 2, 5) : MinimumSumOfAlphaPowersInstance)) =
      false := by
  have hw : ¬ WellFormed (([1], 2, 5) : MinimumSumOfAlphaPowersInstance) := by
    unfold WellFormed; decide
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw]

private theorem zero_J_rejected :
    minimumSumOfAlphaPowersDec 2 (bitEncode (([1], 1, 0) : MinimumSumOfAlphaPowersInstance)) =
      false := by
  have hw : ¬ WellFormed (([1], 1, 0) : MinimumSumOfAlphaPowersInstance) := by
    unfold WellFormed; decide
  simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw]

/-- The NP verifier for `α = 2` accepts some short certificate on `pair 2` and on its non-canonical
encoding `pairTwoRaw`, and rejects every short certificate on `pair 1`, on malformed instances
(`([0, 0], 1, 1)`, `([1], 0, 1)`, `([1], 2, 5)`, `([1], 1, 0)`), on the empty bit string `[]`, and
on the truncated encoding `[true]`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (pair 2)).length ∧
      R (bitEncode (pair 2), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval pairTwoRaw.length ∧ R (pairTwoRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (pair 1)).length →
      R (bitEncode (pair 1), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance)).length →
      R (bitEncode (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (([1], 0, 1) : MinimumSumOfAlphaPowersInstance)).length →
      R (bitEncode (([1], 0, 1) : MinimumSumOfAlphaPowersInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (([1], 2, 5) : MinimumSumOfAlphaPowersInstance)).length →
      R (bitEncode (([1], 2, 5) : MinimumSumOfAlphaPowersInstance), w) = false) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (([1], 1, 0) : MinimumSumOfAlphaPowersInstance)).length →
      R (bitEncode (([1], 1, 0) : MinimumSumOfAlphaPowersInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([] : List Bool).length →
      R ([], w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumSumOfAlphaPowers_mem_NP 2 le_rfl
  refine ⟨p, R, hR, (h _).mp pair_two_accepted, (h _).mp pairTwoRaw_accepted,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode (pair 1), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [pair_one_rejected] at ha
      contradiction
  · cases hr : R (bitEncode (([0, 0], 1, 1) : MinimumSumOfAlphaPowersInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [malformed_rejected] at ha
      contradiction
  · cases hr : R (bitEncode (([1], 0, 1) : MinimumSumOfAlphaPowersInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [zero_K_rejected] at ha
      contradiction
  · cases hr : R (bitEncode (([1], 2, 5) : MinimumSumOfAlphaPowersInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [large_K_rejected] at ha
      contradiction
  · cases hr : R (bitEncode (([1], 1, 0) : MinimumSumOfAlphaPowersInstance), w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [zero_J_rejected] at ha
      contradiction
  · cases hr : R ([], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [empty_rejected] at ha
      contradiction
  · cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [truncated_rejected] at ha
      contradiction

/-- Instantiation for `α = 3`: `[1, 1]` with `K = 2, J = 2` is accepted, while `[1, 1]` with
`K = 1, J = 7` is rejected since `(1 + 1)^3 = 8 > 7`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (pair 2)).length ∧
      R (bitEncode (pair 2), w) = true) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (([1, 1], 1, 7) : MinimumSumOfAlphaPowersInstance)).length →
      R (bitEncode (([1, 1], 1, 7) : MinimumSumOfAlphaPowersInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumSumOfAlphaPowers_mem_NP 3 (by decide)
  have hacc : minimumSumOfAlphaPowersDec 3 (bitEncode (pair 2)) = true := by
    have hw : WellFormed (pair 2) := by unfold WellFormed; decide
    have hf : MinimumSumOfAlphaPowersFeasible 3 (pair 2) := by
      unfold MinimumSumOfAlphaPowersFeasible; decide
    simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hw, hf]
  have hrej :
      minimumSumOfAlphaPowersDec 3 (bitEncode (([1, 1], 1, 7) : MinimumSumOfAlphaPowersInstance)) =
        false := by
    have hf : ¬ MinimumSumOfAlphaPowersFeasible 3
        (([1, 1], 1, 7) : MinimumSumOfAlphaPowersInstance) := by
      unfold MinimumSumOfAlphaPowersFeasible; decide
    simp [minimumSumOfAlphaPowersDec, bitDecode_bitEncode, hf]
  refine ⟨p, R, hR, (h _).mp hacc, fun w hw => ?_⟩
  cases hr : R (bitEncode (([1, 1], 1, 7) : MinimumSumOfAlphaPowersInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [hrej] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumSumOfAlphaPowersMemNP
