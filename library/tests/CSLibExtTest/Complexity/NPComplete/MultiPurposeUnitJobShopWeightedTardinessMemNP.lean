/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessMemNP

/-!
# MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|p_ij=1|Σw_iT_i` NP membership tests

The tests check nontrivial feasible and infeasible instances (including multi-operation jobs,
flexible eligible machine sets, zero weights and zero due dates), the degenerate empty-jobs
instance, malformed instances (wrong machine count, empty job, empty or out-of-range eligible set,
non-unit operation length, mismatched `(d, w)` length), and an undecodable bit string, and they
extract the polynomial-time verifier provided by `multiPurposeUnitJobShopWeightedTardiness_mem_NP`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs
  (MPMJobShopInstance Operation opLength eligible IsMPMJobShopSchedule MPMWellFormed)
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

-- Two jobs: job 0 has two operations (machine 1, then machine 1 or 2) with due date 2, weight 3;
-- job 1 has one operation (machine 1) with due date 1, weight 2; bound `K`.
-- Scheduling job 1 at t = 0 on M1 and job 0 at t = 1 (M1), t = 2 (M2) gives C_0 = 3, C_1 = 1,
-- weighted tardiness 3 * 1 + 2 * 0 = 3. Scheduling job 0 at t = 0, 1 and job 1 at t = 1 (M1)
-- gives C_0 = 2, C_1 = 2, weighted tardiness 3 * 0 + 2 * 1 = 2 (using M2 for job 0's second op).
private abbrev twoJobs (K : ℕ) : MultiPurposeUnitJobShopWeightedTardinessInstance :=
  ((2, [[(1, [1]), (1, [1, 2])], [(1, [1])]], K), [(2, 3), (1, 2)])

private theorem twoJobs_two_accepted :
    multiPurposeUnitJobShopWeightedTardinessDec (bitEncode (twoJobs 2)) = true := by
  simp only [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  let a : Operation (twoJobs 2).1 → ℕ := fun t =>
    if t.1.1 = 0 ∧ t.2.1 = 1 then 2 else 1
  let σ : Operation (twoJobs 2).1 → ℕ := fun t =>
    if t.1.1 = 0 then t.2.1 else 1
  refine ⟨a, σ, ?_, fun _ => 2, ?_, by decide⟩
  · unfold IsMPMJobShopSchedule eligible opLength
    decide
  · unfold opLength
    decide

-- Two single-operation jobs competing for machine 1, both due at 1 with weight 1; bound 0 fails.
private abbrev clashZero : MultiPurposeUnitJobShopWeightedTardinessInstance :=
  ((2, [[(1, [1])], [(1, [1])]], 0), [(1, 1), (1, 1)])

private theorem clashZero_rejected :
    multiPurposeUnitJobShopWeightedTardinessDec (bitEncode clashZero) = false := by
  simp only [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, a, σ, hsch, C, hC, hK⟩
  let t0 : Operation clashZero.1 := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let t1 : Operation clashZero.1 := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  have hm0 : a t0 = 1 := by simpa [t0, eligible, clashZero] using hsch.1 t0
  have hm1 : a t1 = 1 := by simpa [t1, eligible, clashZero] using hsch.1 t1
  have hsep := hsch.2.1 t0 t1 (by decide) (hm0.trans hm1.symm) (by decide) (by decide)
  have hc0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have hc1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  simp only [clashZero, opLength] at hK hsep hc0 hc1
  change 1 * (C ⟨0, by decide⟩ - 1) + 1 * (C ⟨1, by decide⟩ - 1) ≤ 0 at hK
  change σ t0 + 1 ≤ σ t1 ∨ σ t1 + 1 ≤ σ t0 at hsep
  change C ⟨0, by decide⟩ = σ t0 + 1 at hc0
  change C ⟨1, by decide⟩ = σ t1 + 1 at hc1
  omega

-- Degenerate case: empty list of jobs with bound 0 is a well-formed yes-instance.
private abbrev emptyJobs : MultiPurposeUnitJobShopWeightedTardinessInstance :=
  ((2, [], 0), [])

private theorem emptyJobs_accepted :
    multiPurposeUnitJobShopWeightedTardinessDec (bitEncode emptyJobs) = true := by
  simp only [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed MPMWellFormed; decide, fun t => t.1.elim0, fun t => t.1.elim0, ?_,
    fun j => j.elim0, ?_, by simp⟩
  · refine ⟨fun t => t.1.elim0, fun t => t.1.elim0, fun j => j.elim0⟩
  · intro j; exact j.elim0

-- Degenerate case: zero weight and zero due date with bound 0 is accepted.
example : multiPurposeUnitJobShopWeightedTardinessDec
    (bitEncode (((2, [[(1, [2])]], 0), [(0, 0)]) :
      MultiPurposeUnitJobShopWeightedTardinessInstance)) = true := by
  simp only [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed MPMWellFormed; decide, fun _ => 2, fun _ => 0, ?_,
    fun _ => 1, ?_, by decide⟩
  · unfold IsMPMJobShopSchedule eligible opLength; decide
  · unfold opLength; decide

-- Malformed instances: wrong machine count, empty job, empty eligible set, out-of-range machine,
-- non-unit operation length, and mismatched `(d, w)` list length.
example :
    multiPurposeUnitJobShopWeightedTardinessDec
      (bitEncode (((3, [], 0), []) : MultiPurposeUnitJobShopWeightedTardinessInstance)) = false ∧
    multiPurposeUnitJobShopWeightedTardinessDec
      (bitEncode (((2, [[]], 0), [(0, 0)]) :
        MultiPurposeUnitJobShopWeightedTardinessInstance)) = false ∧
    multiPurposeUnitJobShopWeightedTardinessDec
      (bitEncode (((2, [[(1, [])]], 0), [(0, 0)]) :
        MultiPurposeUnitJobShopWeightedTardinessInstance)) = false ∧
    multiPurposeUnitJobShopWeightedTardinessDec
      (bitEncode (((2, [[(1, [3])]], 0), [(0, 0)]) :
        MultiPurposeUnitJobShopWeightedTardinessInstance)) = false ∧
    multiPurposeUnitJobShopWeightedTardinessDec
      (bitEncode (((2, [[(0, [1])]], 0), [(0, 0)]) :
        MultiPurposeUnitJobShopWeightedTardinessInstance)) = false ∧
    multiPurposeUnitJobShopWeightedTardinessDec
      (bitEncode (((2, [[(1, [1])]], 0), []) :
        MultiPurposeUnitJobShopWeightedTardinessInstance)) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [multiPurposeUnitJobShopWeightedTardinessDec, bitDecode_bitEncode,
      decide_eq_false_iff_not]; rintro ⟨hw, -⟩; revert hw; unfold WellFormed MPMWellFormed; decide)

-- Undecodable bit string is rejected.
example : multiPurposeUnitJobShopWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := MultiPurposeUnitJobShopWeightedTardinessInstance) [true] = none := rfl
  simp [multiPurposeUnitJobShopWeightedTardinessDec, h]

-- Extracting the polynomial-time verifier from NP membership.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (twoJobs 2)).length ∧
      R (bitEncode (twoJobs 2), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyJobs).length ∧
      R (bitEncode emptyJobs, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode clashZero).length →
      R (bitEncode clashZero, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := multiPurposeUnitJobShopWeightedTardiness_mem_NP
  refine ⟨p, R, hR, (h _).mp twoJobs_two_accepted, (h _).mp emptyJobs_accepted,
    fun w hw => ?_, fun w hw => ?_⟩
  · cases hr : R (bitEncode clashZero, w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      rw [clashZero_rejected] at ha
      contradiction
  · cases hr : R ([true], w) with
    | false => rfl
    | true =>
      have ha := (h _).mpr ⟨w, hw, hr⟩
      have hd : bitDecode (α := MultiPurposeUnitJobShopWeightedTardinessInstance) [true] = none :=
        rfl
      simp [multiPurposeUnitJobShopWeightedTardinessDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardinessMemNP
