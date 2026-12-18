/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemMemNP
meta import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemMemNP
meta import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# UNSATISFYING LINEAR SUBSYSTEM NP membership tests

The tests decide instances with rational non-integer solutions, negative coefficients, zero
variables, boundary `K = m`, infeasible contradictory systems, malformed instances (`K = 0`,
`K > m`, empty equation list, wrong row length), and undecodable bit strings. They also submit
concrete witness bit strings directly to `verify` (accepting a negative fractional witness,
rejecting the opposite sign, rejecting a well-framed zero-denominator witness, accepting and
rejecting noncanonical natural encodings, and rejecting wrong-length and truncated witnesses) and
extract the polynomial-time verifier provided by `unsatisfyingLinearSubsystem_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnsatisfyingLinearSubsystemMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem

-- Rational non-integer solution: `2x = 1`, `2x = 1`, `3x = 1` with `K = 1` (`x = 1/2` leaves 1).
private def rationalInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([(2, 0)], (1, 0)), ([(2, 0)], (1, 0)), ([(3, 0)], (1, 0))], 1)

private theorem rationalInst_accepted :
    unsatisfyingLinearSubsystemDec (bitEncode rationalInst) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed rationalInst; decide, ?_⟩
  refine ⟨fun _ => 1 / 2, ?_⟩
  change (List.filter (fun e => decide (rowValue (n := 1) e.1 (fun _ => 1 / 2) ≠ intOf e.2))
    [([(2, 0)], (1, 0)), ([(2, 0)], (1, 0)), ([(3, 0)], (1, 0))]).length ≤ 1
  norm_num [rowValue, intOf]

-- Negative coefficients and two variables: `x - 2y = -1`, `2x + y = 3`, `x + y = 0` with `K = 1`.
private def signedInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (2, [([(1, 0), (0, 2)], (0, 1)), ([(2, 0), (1, 0)], (3, 0)), ([(1, 0), (1, 0)], (0, 0))], 1)

private theorem signedInst_accepted :
    unsatisfyingLinearSubsystemDec (bitEncode signedInst) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed signedInst; decide, ?_⟩
  refine ⟨fun _ => 1, ?_⟩
  change (List.filter (fun e => decide (rowValue (n := 2) e.1 (fun _ => 1) ≠ intOf e.2))
    [([(1, 0), (0, 2)], (0, 1)), ([(2, 0), (1, 0)], (3, 0)), ([(1, 0), (1, 0)], (0, 0))]).length ≤ 1
  norm_num [rowValue, intOf, Fin.sum_univ_two]

-- Degenerate `n = 0`: `0 = 0` and `0 = 1` with `K = 1` leaves 1 equation unsatisfied.
private def zeroVarInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (0, [([], (0, 0)), ([], (1, 0))], 1)

example : unsatisfyingLinearSubsystemDec (bitEncode zeroVarInst) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed zeroVarInst; decide, Fin.elim0, ?_⟩
  norm_num [zeroVarInst, rowValue, intOf]

-- Boundary `K = m`: every equation may be unsatisfied.
example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(0, 0)], (1, 0)), ([(0, 0)], (2, 0))], 2) :
      MinimumWeightSolutionToLinearEquationsInstance)) = true := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, fun _ => 0, ?_⟩
  norm_num [rowValue, intOf]

-- Contradictory system: `x = 0`, `x = 1`, `x = 2` with `K = 1` is infeasible.
private def contraInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([(1, 0)], (0, 0)), ([(1, 0)], (1, 0)), ([(1, 0)], (2, 0))], 1)

private theorem contraInst_rejected :
    unsatisfyingLinearSubsystemDec (bitEncode contraInst) = false := by
  classical
  simp only [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, x, h⟩
  change (List.filter (fun e => decide (rowValue (n := 1) e.1 x ≠ intOf e.2))
    [([(1, 0)], (0, 0)), ([(1, 0)], (1, 0)), ([(1, 0)], (2, 0))]).length ≤ 1 at h
  simp only [List.filter_cons, List.filter_nil, rowValue, intOf, Fin.sum_univ_one,
    Fin.val_zero, List.getD_cons_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    Int.cast_zero, Int.cast_one, Int.cast_ofNat, one_mul] at h
  by_cases h0 : x (0 : Fin 1) = 0
  · simp [h0] at h
  · by_cases h1 : x (0 : Fin 1) = 1
    · simp [h1] at h
    · by_cases h2 : x (0 : Fin 1) = 2
      · simp [h2] at h
      · simp [h0, h1, h2] at h

-- Malformed instances: `K = 0`, `K > m`, empty equation list, wrong row length.
example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(1, 0)], (1, 0))], 0) :
      MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(1, 0)], (1, 0))], 2) :
      MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [], 1) : MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

example : unsatisfyingLinearSubsystemDec
    (bitEncode ((1, [([(1, 0), (2, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  classical
  simp [unsatisfyingLinearSubsystemDec, WellFormed]

-- Undecodable bit strings are rejected.
example : unsatisfyingLinearSubsystemDec [true] = false := by
  have hd : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
  simp [unsatisfyingLinearSubsystemDec, hd]

example : unsatisfyingLinearSubsystemDec [] = false := by
  have hd : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [] = none := rfl
  simp [unsatisfyingLinearSubsystemDec, hd]

-- Extracting the polynomial-time verifier from `unsatisfyingLinearSubsystem_mem_NP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode rationalInst).length ∧
      R (bitEncode rationalInst, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode signedInst).length ∧
      R (bitEncode signedInst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode contraInst).length →
      R (bitEncode contraInst, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := unsatisfyingLinearSubsystem_mem_NP
  refine ⟨p, R, hR, (h _).mp rationalInst_accepted, (h _).mp signedInst_accepted,
    fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode contraInst, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [contraInst_rejected] at ha
      contradiction
  · cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      have hd : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
      simp [unsatisfyingLinearSubsystemDec, hd] at ha

/-! ### Concrete witness tests on `verify` -/

-- Negative fractional solution: `2x = -1`, `2x = -1`, `x = 0` with `K = 1` (`x = -1/2` leaves 1).
private def negFracInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([(2, 0)], (0, 1)), ([(2, 0)], (0, 1)), ([(1, 0)], (0, 0))], 1)

-- Concrete witness `(D, y) = (2, [(0, 1)])`, representing `x = (0 - 1) / 2 = -1/2`.
private def negFracWit : ℕ × List (ℕ × ℕ) := (2, [(0, 1)])

-- Opposite-sign witness `(D, y) = (2, [(1, 0)])`, representing `x = +1/2` (leaves all 3 unsatisfied).
private def posFracWit : ℕ × List (ℕ × ℕ) := (2, [(1, 0)])

-- Infeasible system `0·x = 1`, `0·x = 1` with `K = 1`: a zero denominator would make every
-- cleared-denominator equation `0 + β.2 * 0 = 0 + β.1 * 0` hold vacuously if not rejected.
private def zeroRowsInst : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, [([(0, 0)], (1, 0)), ([(0, 0)], (1, 0))], 1)

-- Well-framed zero-denominator witness `(D, y) = (0, [(0, 0)])`.
private def zeroDenWit : ℕ × List (ℕ × ℕ) := (0, [(0, 0)])

-- Noncanonical natural encoding: `[false]` decodes as `2` (`Computability.decodeNat [false] = 2`),
-- whereas the canonical encoding of `2` is `[false, true]`.
private def noncanonWit : List Bool :=
  delimit [false] ++ bitEncode ([(0, 1)] : List (ℕ × ℕ))

private def noncanonEq : List Bool :=
  delimit (delimit (delimit [false] ++ bitEncode (0 : ℕ))) ++ bitEncode ((0, 1) : ℕ × ℕ)

private def noncanonInst : List Bool :=
  delimit (bitEncode (1 : ℕ)) ++
    (delimit (delimit noncanonEq ++ delimit noncanonEq ++
      delimit (bitEncode (([(1, 0)], (0, 0)) : List (ℕ × ℕ) × (ℕ × ℕ)))) ++ bitEncode (1 : ℕ))

-- Confirm the noncanonical raw encodings differ from canonical `bitEncode` yet decode to the same
-- values.
#guard noncanonWit != bitEncode negFracWit
#guard noncanonInst != bitEncode negFracInst

private theorem bitDecode_noncanonWit :
    bitDecode (α := ℕ × List (ℕ × ℕ)) noncanonWit = some negFracWit := by
  change (match undelimit noncanonWit with
    | none => none
    | some (p, r) => match bitDecode (α := ℕ) p, bitDecode (α := List (ℕ × ℕ)) r with
      | some a, some b => some (a, b)
      | _, _ => none) = some negFracWit
  simp only [noncanonWit, undelimit_delimit, bitDecode_bitEncode]
  rfl

private theorem bitDecode_noncanonInst :
    bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) noncanonInst =
      some negFracInst := by
  have h1 : bitDecode (α := ℕ × ℕ) (delimit [false] ++ bitEncode (0 : ℕ)) = some (2, 0) := by
    change (match undelimit (delimit [false] ++ bitEncode (0 : ℕ)) with
      | none => none
      | some (p, r) => match bitDecode (α := ℕ) p, bitDecode (α := ℕ) r with
        | some a, some b => some (a, b)
        | _, _ => none) = some (2, 0)
    simp only [undelimit_delimit, bitDecode_bitEncode]
    rfl
  have hrow : bitDecode (α := List (ℕ × ℕ)) (delimit (delimit [false] ++ bitEncode (0 : ℕ))) =
      some [(2, 0)] := by
    have hfl : delimit (delimit [false] ++ bitEncode (0 : ℕ)) =
        (([delimit [false] ++ bitEncode (0 : ℕ)]).map delimit).flatten := by simp
    change (undelimitBlocks (delimit (delimit [false] ++ bitEncode (0 : ℕ)))).bind
      (List.mapM (bitDecode (α := ℕ × ℕ))) = some [(2, 0)]
    rw [hfl, undelimitBlocks_flatten_delimit]
    simp only [Option.bind_some, List.mapM_cons, List.mapM_nil, h1]
    rfl
  have heq : bitDecode (α := List (ℕ × ℕ) × (ℕ × ℕ)) noncanonEq = some ([(2, 0)], (0, 1)) := by
    change (match undelimit noncanonEq with
      | none => none
      | some (p, r) => match bitDecode (α := List (ℕ × ℕ)) p, bitDecode (α := ℕ × ℕ) r with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    simp only [noncanonEq, undelimit_delimit, hrow, bitDecode_bitEncode]
  let eqsBits : List Bool :=
    delimit noncanonEq ++ delimit noncanonEq ++
      delimit (bitEncode (([(1, 0)], (0, 0)) : List (ℕ × ℕ) × (ℕ × ℕ)))
  have heqs : bitDecode (α := List (List (ℕ × ℕ) × (ℕ × ℕ))) eqsBits =
      some [([(2, 0)], (0, 1)), ([(2, 0)], (0, 1)), ([(1, 0)], (0, 0))] := by
    have hfl : eqsBits = ([noncanonEq, noncanonEq,
        bitEncode (([(1, 0)], (0, 0)) : List (ℕ × ℕ) × (ℕ × ℕ))].map delimit).flatten := by
      simp [eqsBits, List.append_assoc]
    change (undelimitBlocks eqsBits).bind
      (List.mapM (bitDecode (α := List (ℕ × ℕ) × (ℕ × ℕ)))) = _
    rw [hfl, undelimitBlocks_flatten_delimit]
    simp only [Option.bind_some, List.mapM_cons, List.mapM_nil, heq, bitDecode_bitEncode]
    rfl
  have hsnd : bitDecode (α := List (List (ℕ × ℕ) × (ℕ × ℕ)) × ℕ)
      (delimit eqsBits ++ bitEncode (1 : ℕ)) =
      some ([([(2, 0)], (0, 1)), ([(2, 0)], (0, 1)), ([(1, 0)], (0, 0))], 1) := by
    change (match undelimit (delimit eqsBits ++ bitEncode (1 : ℕ)) with
      | none => none
      | some (p, r) => match bitDecode (α := List (List (ℕ × ℕ) × (ℕ × ℕ))) p,
          bitDecode (α := ℕ) r with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    simp only [undelimit_delimit, heqs, bitDecode_bitEncode]
  change (match undelimit noncanonInst with
    | none => none
    | some (p, r) =>
      match bitDecode (α := ℕ) p,
        bitDecode (α := List (List (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  change (match undelimit (delimit (bitEncode (1 : ℕ)) ++ (delimit eqsBits ++ bitEncode (1 : ℕ)))
    with
    | none => none
    | some (p, r) =>
      match bitDecode (α := ℕ) p,
        bitDecode (α := List (List (ℕ × ℕ) × (ℕ × ℕ)) × ℕ) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp only [undelimit_delimit, bitDecode_bitEncode, hsnd, negFracInst]

-- Execute the concrete bitstring checker on negative fractional, opposite-sign, zero-denominator,
-- noncanonical, wrong-length, and undecodable witnesses.
#guard verify (bitEncode negFracInst, bitEncode negFracWit)
#guard !verify (bitEncode negFracInst, bitEncode posFracWit)
#guard !verify (bitEncode zeroRowsInst, bitEncode zeroDenWit)
#guard !verify (bitEncode negFracInst, bitEncode zeroDenWit)
#guard verify (noncanonInst, noncanonWit)
#guard !verify (noncanonInst, bitEncode posFracWit)
#guard !verify (bitEncode negFracInst, bitEncode ((2, [(0, 1), (0, 0)]) : ℕ × List (ℕ × ℕ)))
#guard !verify (bitEncode negFracInst, [true])
#guard !verify ([true], bitEncode negFracWit)

-- Kernel-checked acceptance of the negative fractional witness `x = -1/2`.
example : verify (bitEncode negFracInst, bitEncode negFracWit) = true := by
  rw [verify_eq_true_iff]
  refine ⟨negFracInst, 2, [(0, 1)], bitDecode_bitEncode _, bitDecode_bitEncode _,
    by unfold WellFormed negFracInst; decide, by decide, rfl, ?_⟩
  change (List.filter (fun e => decide (rowValue (n := 1) e.1
    (fun j : Fin 1 => (intOf ([(0, 1)].getD j (0, 0)) : ℚ) / (2 : ℚ)) ≠ intOf e.2))
    [([(2, 0)], (0, 1)), ([(2, 0)], (0, 1)), ([(1, 0)], (0, 0))]).length ≤ 1
  norm_num [rowValue, intOf]

-- Kernel-checked rejection of the opposite-sign witness `x = +1/2`.
example : verify (bitEncode negFracInst, bitEncode posFracWit) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_eq_true_iff]
  rintro ⟨i, D, y, hx, hw, -, -, -, hcnt⟩
  simp only [bitDecode_bitEncode, Option.some.injEq] at hx hw
  obtain ⟨rfl, rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hw
  change (List.filter (fun e => decide (rowValue (n := 1) e.1
    (fun j : Fin 1 => (intOf ([(1, 0)].getD j (0, 0)) : ℚ) / (2 : ℚ)) ≠ intOf e.2))
    [([(2, 0)], (0, 1)), ([(2, 0)], (0, 1)), ([(1, 0)], (0, 0))]).length ≤ 1 at hcnt
  norm_num [rowValue, intOf] at hcnt

-- Kernel-checked rejection of the well-framed zero-denominator witness `(0, [(0, 0)])`.
example : verify (bitEncode zeroRowsInst, bitEncode zeroDenWit) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_eq_true_iff]
  rintro ⟨i, D, y, hx, hw, -, hD, -, -⟩
  simp only [bitDecode_bitEncode, Option.some.injEq] at hx hw
  obtain ⟨rfl, -⟩ := hw
  exact Nat.lt_irrefl 0 hD

example : verify (bitEncode negFracInst, bitEncode zeroDenWit) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_eq_true_iff]
  rintro ⟨i, D, y, hx, hw, -, hD, -, -⟩
  simp only [bitDecode_bitEncode, Option.some.injEq] at hx hw
  obtain ⟨rfl, -⟩ := hw
  exact Nat.lt_irrefl 0 hD

-- Kernel-checked acceptance and wrong-sign rejection with noncanonical natural encodings.
example : verify (noncanonInst, noncanonWit) = true := by
  rw [verify_eq_true_iff]
  refine ⟨negFracInst, 2, [(0, 1)], bitDecode_noncanonInst, bitDecode_noncanonWit,
    by unfold WellFormed negFracInst; decide, by decide, rfl, ?_⟩
  change (List.filter (fun e => decide (rowValue (n := 1) e.1
    (fun j : Fin 1 => (intOf ([(0, 1)].getD j (0, 0)) : ℚ) / (2 : ℚ)) ≠ intOf e.2))
    [([(2, 0)], (0, 1)), ([(2, 0)], (0, 1)), ([(1, 0)], (0, 0))]).length ≤ 1
  norm_num [rowValue, intOf]

example : verify (noncanonInst, bitEncode posFracWit) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_eq_true_iff]
  rintro ⟨i, D, y, hx, hw, -, -, -, hcnt⟩
  rw [bitDecode_noncanonInst] at hx
  simp only [bitDecode_bitEncode, Option.some.injEq] at hx hw
  obtain ⟨rfl, rfl, rfl⟩ := hx
  obtain ⟨rfl, rfl⟩ := hw
  change (List.filter (fun e => decide (rowValue (n := 1) e.1
    (fun j : Fin 1 => (intOf ([(1, 0)].getD j (0, 0)) : ℚ) / (2 : ℚ)) ≠ intOf e.2))
    [([(2, 0)], (0, 1)), ([(2, 0)], (0, 1)), ([(1, 0)], (0, 0))]).length ≤ 1 at hcnt
  norm_num [rowValue, intOf] at hcnt

end CSLibExtTest.Complexity.NPComplete.UnsatisfyingLinearSubsystemMemNP
