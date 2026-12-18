/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PPAD

/-!
# Tests for END-OF-THE-LINE

* A one-bit instance, the line `0 → 1` with `S(x) = ¬x` and `P(x) = 0`: it is valid, `1` is a
  sink and its only solution, and `0`, which is the standard source, and the empty bitstring
  are not answers.
* An instance whose successor candidate is the identity is invalid, so its only answer is the
  empty bitstring; so is every instance on `0` bits, and a bitstring that decodes to no
  instance.
* END-OF-THE-LINE is PPAD-hard, and PPAD-complete problems are total search problems.
-/

namespace CSLibExtTest.Computability.Complexity.PPAD

open MetaMathlibExt.BitstringEncoding Cslib.Complexity

/-- The successor candidate `S(x) = ¬x` on one bit: a NOT gate reading input bit `0`, whose
value is output wire `1`. -/
private def notCircuit : BoolCircuitCode := ([(2, 0, 0)], [1])

/-- The predecessor candidate `P(x) = 0` on one bit: a constant-false gate on output wire `1`. -/
private def zeroCircuit : BoolCircuitCode := ([(5, 0, 0)], [1])

/-- The identity on one bit: no gate, and input bit `0` as output wire. -/
private def idCircuit : BoolCircuitCode := ([], [0])

example : notCircuit.eval [false] = [true] ∧ notCircuit.eval [true] = [false] := by decide

example : zeroCircuit.eval [false] = [false] ∧ zeroCircuit.eval [true] = [false] := by decide

/-- The line `0 → 1` on one bit. -/
private def line : EndOfLine.Instance := (1, notCircuit, zeroCircuit)

private theorem line_valid : line.Valid := by
  unfold EndOfLine.Instance.Valid BoolCircuitCode.WellFormed
    MetaMathlibExt.Complexity.NPComplete.CircuitSat.WellFormed
  decide

/-- The sink `1` is a solution: `P(S(1)) = 0 ≠ 1`. -/
private theorem line_isSolution_true : line.IsSolution [true] := by
  unfold EndOfLine.Instance.IsSolution
  decide

/-- The standard source `0` is no solution: `P(S(0)) = 0`, and `S(P(0)) ≠ 0` counts only for
sources other than `0`. -/
private theorem line_not_isSolution_false : ¬ line.IsSolution [false] := by
  unfold EndOfLine.Instance.IsSolution
  decide

private theorem line_answer (y : List Bool) :
    endOfLine (bitEncode line) y = true ↔ ∃ x : List Bool, y = bitEncode x ∧ line.IsSolution x :=
  decodedSearch_eq_true_iff_of_valid (bitDecode_bitEncode line) line_valid y

example : endOfLine (bitEncode line) (bitEncode [true]) = true :=
  (line_answer _).2 ⟨[true], rfl, line_isSolution_true⟩

example : endOfLine (bitEncode line) (bitEncode [false]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx, hsol⟩ := (line_answer _).1 h
  exact line_not_isSolution_false (toEncoding.encode_injective hx ▸ hsol)

/-- The empty bitstring encodes the empty list of bits, which has the wrong length. -/
example : endOfLine (bitEncode line) [] = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx, hsol⟩ := (line_answer _).1 h
  have hx' : x = [] :=
    toEncoding.encode_injective (hx.symm.trans (rfl : [] = bitEncode ([] : List Bool)))
  simp [hx', EndOfLine.Instance.IsSolution, line] at hsol

/-- With the identity as successor candidate, `S(0) = 0`: the instance is invalid. -/
private theorem not_valid_id : ¬ EndOfLine.Instance.Valid (1, idCircuit, zeroCircuit) :=
  fun h => h.2.2.2 (by decide)

private theorem invalid_answer {s : List Bool}
    (hs : ∀ I : EndOfLine.Instance, bitDecode s = some I → ¬ I.Valid) (y : List Bool) :
    endOfLine s y = true ↔ y = [] :=
  decodedSearch_eq_true_iff_of_not_valid hs y

example : endOfLine (bitEncode ((1, idCircuit, zeroCircuit) : EndOfLine.Instance)) [] = true ∧
    endOfLine (bitEncode ((1, idCircuit, zeroCircuit) : EndOfLine.Instance))
      (bitEncode [true]) = false := by
  have hs : ∀ I : EndOfLine.Instance,
      bitDecode (bitEncode ((1, idCircuit, zeroCircuit) : EndOfLine.Instance)) = some I →
        ¬ I.Valid := by
    intro I hI
    rw [bitDecode_bitEncode, Option.some.injEq] at hI
    exact hI ▸ not_valid_id
  refine ⟨(invalid_answer hs _).2 rfl, ?_⟩
  rw [Bool.eq_false_iff]
  intro h
  exact absurd ((invalid_answer hs _).1 h) (by decide)

/-- No instance on `0` bits is valid. -/
example (S P : BoolCircuitCode) : ¬ EndOfLine.Instance.Valid (0, S, P) :=
  fun h => absurd (EndOfLine.Instance.pos_of_valid h) (lt_irrefl 0)

/-- A lone `true` decodes to no instance, so its only answer is the empty bitstring. -/
example : endOfLine [true] [] = true := by
  have h : bitDecode (α := EndOfLine.Instance) [true] = none := rfl
  exact (invalid_answer (fun I hI => absurd (h.symm.trans hI) (by simp)) _).2 rfl

/-- Every bitstring has an answer. -/
example (s : List Bool) : ∃ y, endOfLine s y = true := endOfLine_total s

/-- END-OF-THE-LINE is PPAD-hard: every problem of PPAD reduces to it by definition. -/
example : PPADHard endOfLine := fun _ hR => hR.2

/-- A PPAD-complete problem is a total search problem. -/
example (R : Cslib.SearchProblemsWanted.SearchRel) (hR : PPADComplete R) :
    R ∈ Cslib.SearchProblemsWanted.TFNP :=
  hR.1.1

end CSLibExtTest.Computability.Complexity.PPAD
