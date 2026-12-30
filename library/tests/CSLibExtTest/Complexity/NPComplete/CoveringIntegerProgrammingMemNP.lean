/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CoveringIntegerProgrammingMemNP
import Mathlib.Tactic.Linarith

/-!
# Tests for COVERING INTEGER PROGRAMMING membership in NP

The file checks:
- the exported membership theorem `coveringIntegerProgramming_mem_NP`;
- that the polynomial-time verifier from `coveringIntegerProgramming_mem_NP` accepts bounded
  certificates on a two-variable fractional yes-instance requiring entries above `1`, on the
  degenerate zero-variable zero-row instance, on a one-variable zero-row instance, and on a
  noncanonical bitstring encoding (`[false]` for `2`) of a two-variable yes-instance;
- that the same verifier rejects every bounded certificate on a two-variable infeasible fractional
  instance, on a zero-variable instance with one covering row, on a zero-column instance, on a
  noncanonical encoding with a row-length mismatch, and on the truncated bitstring `[true, true]`.
-/

namespace CSLibExtTest.Complexity.NPComplete.CoveringIntegerProgrammingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CoveringIntegerProgramming

example : coveringIntegerProgrammingDec ∈ Cslib.Complexity.NP :=
  coveringIntegerProgramming_mem_NP

private abbrev fracYes : CoveringIntegerProgrammingInstance :=
  (2, [([(1, 3), (1, 2)], (3, 2)), ([(1, 2), (1, 4)], (1, 1))], [(1, 2), (1, 3)], 2)

private abbrev fracNo : CoveringIntegerProgrammingInstance :=
  (2, [([(1, 3), (1, 3)], (1, 1))], [(1, 2), (1, 2)], 1)

private abbrev emptyInstance : CoveringIntegerProgrammingInstance := (0, [], [], 1)

private abbrev zeroVarsRow : CoveringIntegerProgrammingInstance := (0, [([], (1, 1))], [], 1)

private abbrev zeroCol : CoveringIntegerProgrammingInstance :=
  (1, [([(0, 1)], (1, 1))], [(0, 1)], 1)

private abbrev noRowsOneVar : CoveringIntegerProgrammingInstance := (1, [], [(1, 1)], 1)

private def noncanonYesBits : List Bool :=
  delimit [false] ++
    bitEncode (([([(1, 2), (1, 2)], (1, 1))], [(1, 3), (1, 3)], 1) :
      List (List (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) × ℕ)

private def noncanonBadLenBits : List Bool :=
  delimit [false] ++
    bitEncode (([([(1, 1)], (1, 1))], [(1, 1), (1, 1)], 1) :
      List (List (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) × ℕ)

private theorem fracYes_true : coveringIntegerProgrammingDec (bitEncode fracYes) = true := by
  simp only [coveringIntegerProgrammingDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed InUnit; decide, [0, 4], rfl, ?_, by norm_num [dot, toRat]⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> norm_num [dot, toRat]

private theorem emptyInstance_true :
    coveringIntegerProgrammingDec (bitEncode emptyInstance) = true := by
  simp only [coveringIntegerProgrammingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed InUnit; decide, [], rfl, by simp, by simp [dot]⟩

private theorem noRowsOneVar_true :
    coveringIntegerProgrammingDec (bitEncode noRowsOneVar) = true := by
  simp only [coveringIntegerProgrammingDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed InUnit; decide, [0], rfl, by simp, by norm_num [dot, toRat]⟩

private theorem noncanonYes_true : coveringIntegerProgrammingDec noncanonYesBits = true := by
  have hd : bitDecode (α := CoveringIntegerProgrammingInstance) noncanonYesBits =
      some (2, [([(1, 2), (1, 2)], (1, 1))], [(1, 3), (1, 3)], 1) := by
    change (match undelimit noncanonYesBits with
      | none => none
      | some (p, r) => match bitDecode (α := ℕ) p,
          bitDecode (α := List (List (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) × ℕ) r with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    simp only [noncanonYesBits, undelimit_delimit, bitDecode_bitEncode]
    rfl
  simp only [coveringIntegerProgrammingDec, hd, decide_eq_true_eq]
  refine ⟨by unfold WellFormed InUnit; decide, [1, 1], rfl, ?_, by norm_num [dot, toRat]⟩
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  norm_num [dot, toRat]

private theorem fracNo_false : coveringIntegerProgrammingDec (bitEncode fracNo) = false := by
  have hnf : ¬ CoveringIntegerProgrammingFeasible fracNo := by
    rintro ⟨x, hxlen, hrows, hcost⟩
    match x, hxlen with
    | [a, b], _ =>
      have hr := hrows _ List.mem_cons_self
      simp only [dot, toRat] at hr hcost
      norm_num at hr hcost
      linarith
  simp [coveringIntegerProgrammingDec, bitDecode_bitEncode, hnf]

private theorem zeroVarsRow_false :
    coveringIntegerProgrammingDec (bitEncode zeroVarsRow) = false := by
  have hnf : ¬ CoveringIntegerProgrammingFeasible zeroVarsRow := by
    rintro ⟨x, hxlen, hrows, -⟩
    have hr := hrows _ List.mem_cons_self
    match x, hxlen with
    | [], _ =>
      simp [dot, toRat] at hr
      norm_num at hr
  simp [coveringIntegerProgrammingDec, bitDecode_bitEncode, hnf]

private theorem zeroCol_false : coveringIntegerProgrammingDec (bitEncode zeroCol) = false := by
  have hnf : ¬ CoveringIntegerProgrammingFeasible zeroCol := by
    rintro ⟨x, hxlen, hrows, -⟩
    have hr := hrows _ List.mem_cons_self
    match x, hxlen with
    | [a], _ =>
      simp [dot, toRat] at hr
      norm_num at hr
  simp [coveringIntegerProgrammingDec, bitDecode_bitEncode, hnf]

private theorem noncanonBadLen_false :
    coveringIntegerProgrammingDec noncanonBadLenBits = false := by
  have hd : bitDecode (α := CoveringIntegerProgrammingInstance) noncanonBadLenBits =
      some (2, [([(1, 1)], (1, 1))], [(1, 1), (1, 1)], 1) := by
    change (match undelimit noncanonBadLenBits with
      | none => none
      | some (p, r) => match bitDecode (α := ℕ) p,
          bitDecode (α := List (List (ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ) × ℕ) r with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    simp only [noncanonBadLenBits, undelimit_delimit, bitDecode_bitEncode]
    rfl
  have hwf : ¬ WellFormed (2, [([(1, 1)], (1, 1))], [(1, 1), (1, 1)], 1) := by
    unfold WellFormed InUnit; decide
  simp [coveringIntegerProgrammingDec, hd, hwf]

private theorem truncated_false : coveringIntegerProgrammingDec [true, true] = false := by
  have hd : bitDecode (α := CoveringIntegerProgrammingInstance) [true, true] = none := rfl
  simp [coveringIntegerProgrammingDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∀ s ∈ [bitEncode fracYes, bitEncode emptyInstance, bitEncode noRowsOneVar, noncanonYesBits],
      ∃ w : List Bool, w.length ≤ p.eval s.length ∧ R (s, w) = true) ∧
    (∀ s ∈ [bitEncode fracNo, bitEncode zeroVarsRow, bitEncode zeroCol, noncanonBadLenBits,
      [true, true]], ¬ ∃ w : List Bool, w.length ≤ p.eval s.length ∧ R (s, w) = true) := by
  obtain ⟨p, R, hR, h⟩ := coveringIntegerProgramming_mem_NP
  refine ⟨p, R, hR, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact (h _).mp fracYes_true
    · exact (h _).mp emptyInstance_true
    · exact (h _).mp noRowsOneVar_true
    · exact (h _).mp noncanonYes_true
  · intro s hs hacc
    have ht := (h s).mpr hacc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact Bool.false_ne_true (fracNo_false.symm.trans ht)
    · exact Bool.false_ne_true (zeroVarsRow_false.symm.trans ht)
    · exact Bool.false_ne_true (zeroCol_false.symm.trans ht)
    · exact Bool.false_ne_true (noncanonBadLen_false.symm.trans ht)
    · exact Bool.false_ne_true (truncated_false.symm.trans ht)

end CSLibExtTest.Complexity.NPComplete.CoveringIntegerProgrammingMemNP
