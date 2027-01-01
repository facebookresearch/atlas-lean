/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobsBounds
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for job shops with a fixed number of jobs and a late-weight budget

A certificate is a table of pairs of natural numbers. The verifier reads the first number of the
pair at position `l` of row `j` as the proposed start time of operation `l` of job `j`, or `0` where
the table has no such pair. It ignores the second number and computes the finish times itself, so it
needs no promises about the table shape. On the decoded instance it tests well-formedness for `k`
jobs, the conditions on a feasible schedule and the budget on the total weight of the late jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs

open JobShopFixedJobsWeightedTardiness
open JobShopScheduling (Task taskLength taskProcessor)
open MultipurposeFlowShopPrecedenceMakespan (PrecedenceWellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := JobShopFixedJobsWeightedTardinessInstance
private abbrev Table := List (List (ℕ × ℕ))

/-! ### The verifier -/

-- Jobs and operations are read at natural-number positions, with a default past the end.
private def size (i : Input) (j : ℕ) : ℕ := (i.1.2.1.getD j []).length
private def op (i : Input) (j l : ℕ) : ℕ × ℕ := (i.1.2.1.getD j []).getD l (0, 0)
private def dates (i : Input) (j : ℕ) : ℕ × ℕ × ℕ := i.2.1.getD j (0, 0, 0)
private def start (z : Input × Table) (j l : ℕ) : ℕ := ((z.2.getD j []).getD l (0, 0)).1
private def finish (z : Input × Table) (j l : ℕ) : ℕ := start z j l + (op z.1 j l).1
private def completion (z : Input × Table) (j : ℕ) : ℕ := finish z j (size z.1 j - 1)

private def allJobs (i : Input) (f : ℕ → Bool) : Bool := (List.range i.1.2.1.length).all f
private def allOps (i : Input) (f : ℕ → ℕ → Bool) : Bool :=
  allJobs i fun j => (List.range (size i j)).all (f j)

private def shopTest (k : ℕ) (i : Input) : Bool :=
  decide (i.1.2.1.length = k) && decide (0 < i.1.1) && i.1.2.1.all (fun job => !job.isEmpty) &&
    i.1.2.1.all (fun job => job.all fun t => decide (1 ≤ t.2) && decide (t.2 ≤ i.1.1)) &&
    allOps i (fun j l => !decide (l + 1 < size i j) ||
      !decide ((op i j l).2 = (op i j (l + 1)).2)) &&
    decide (i.2.1.length = i.1.2.1.length) &&
    i.2.2.all (fun p => decide (p.1 < i.1.2.1.length) && decide (p.2 < i.1.2.1.length)) &&
    i.2.2.all (fun p => !decide (p.1 = p.2) &&
      i.2.2.all fun q => !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ i.2.2))

private def scheduleTest (z : Input × Table) : Bool :=
  allOps z.1 (fun a l => allOps z.1 fun b r => !decide ((op z.1 a l).2 = (op z.1 b r).2) ||
    ((!decide (start z a l = start z b r) || (decide (a = b) && decide (l = r))) &&
      (!decide (start z b r < start z a l) || decide (finish z b r ≤ start z a l)))) &&
    allOps z.1 (fun j l => !decide (l + 1 < size z.1 j) ||
      decide (finish z j l ≤ start z j (l + 1))) &&
    allOps z.1 (fun j l => !decide (l = 0) || decide ((dates z.1 j).1 ≤ start z j l)) &&
    allOps z.1 fun b r => allJobs z.1 fun a =>
      !decide ((a, b) ∈ z.1.2.2) || decide (completion z a ≤ start z b r)

private def lateWeight (z : Input × Table) : ℕ :=
  ((List.range z.1.1.2.1.length).map fun j =>
    if (dates z.1 j).2.1 < completion z j then (dates z.1 j).2.2 else 0).sum

private def inspect (k : ℕ) (z : Input × Table) : Bool :=
  shopTest k z.1 && scheduleTest z && decide (lateWeight z ≤ z.1.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyInspect (k : ℕ) : PolyRaw (inspect k) := by
  unfold inspect shopTest scheduleTest lateWeight allOps allJobs completion finish start op size
    dates
  fun_prop

/-! ### Meaning of the tests -/

variable {i : Input} {T : Table} {k : ℕ}

private theorem allJobs_iff {f : ℕ → Bool} : allJobs i f = true ↔ ∀ j : Job i, f j = true := by
  simp [allJobs, Fin.forall_iff]

private theorem size_eq (j : Job i) : size i j = (i.1.2.1.get j).length := by
  simp [size]

private theorem op_eq (t : Task i.1) :
    op i t.1 t.2 = (taskLength i.1 t, taskProcessor i.1 t) := by
  obtain ⟨j, l⟩ := t
  have h : i.1.2.1.getD j [] = i.1.2.1.get j := by simp
  rw [op, h, List.getD_eq_getElem _ _ l.isLt]
  rfl

private theorem allOps_iff {f : ℕ → ℕ → Bool} :
    allOps i f = true ↔ ∀ t : Task i.1, f t.1 t.2 = true := by
  simp [allOps, allJobs_iff, size_eq, Sigma.forall, Fin.forall_iff]

private theorem shopTest_iff : shopTest k i = true ↔ WellFormed k i := by
  simp only [shopTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.isEmpty_eq_false_iff, allOps_iff, op_eq,
    size_eq, ← imp_iff_not_or, WellFormed, PrecedenceWellFormed, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ?_ (and_congr Iff.rfl (and_congr_right fun hp => ?_))))))
  · simp only [List.forall_mem_iff_get, List.isChain_iff_getElem]
    refine ⟨fun h j l hl => ?_, fun h ⟨j, l⟩ hl => op_eq ⟨j, ⟨l + 1, hl⟩⟩ ▸ h j l hl⟩
    have := h ⟨j, ⟨l, Nat.lt_of_succ_lt hl⟩⟩ hl
    rwa [op_eq ⟨j, ⟨l + 1, hl⟩⟩] at this
  · constructor
    · exact fun h => { irrefl := fun a ha => (h _ ha).1 rfl
                       trans := fun a b c ha hb => (h _ ha).2 _ hb rfl }
    · rintro h ⟨a, b⟩ ha
      obtain ⟨ha', hb'⟩ := hp _ ha
      refine ⟨fun e => h.irrefl ⟨a, ha'⟩ (by cases e; exact ha), ?_⟩
      rintro ⟨_, c⟩ hc rfl
      exact h.trans ⟨a, ha'⟩ ⟨b, hb'⟩ ⟨c, (hp _ hc).2⟩ ha hc

private theorem scheduleTest_iff : scheduleTest (i, T) = true ↔
    IsSchedule i (fun t => start (i, T) t.1 t.2) (fun j => completion (i, T) j) := by
  simp only [scheduleTest, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, allOps_iff, allJobs_iff, op_eq, size_eq, finish,
    ← imp_iff_not_or, IsSchedule, and_assoc]
  constructor
  · rintro ⟨hm, hc, hr, hp⟩
    refine ⟨?_, fun t u h => (hm t u h).2, ?_, fun j l => hr ⟨j, l⟩, fun j l hl => ?_,
      fun a b h l => hp ⟨b, l⟩ a h⟩
    · rintro ⟨a, l⟩ ⟨b, r⟩ h e
      obtain ⟨hab, hlr⟩ := (hm _ _ h).1 e
      obtain rfl := Fin.ext hab
      obtain rfl := Fin.ext hlr
      rfl
    · rintro j l ⟨r, hr⟩ rfl
      exact hc ⟨j, l⟩ hr
    · have h : size i j - 1 = l := by rw [size_eq]; omega
      rw [completion, h, finish, op_eq ⟨j, l⟩]
  · rintro ⟨hu, hm, hc, hr, -, hp⟩
    refine ⟨fun t u h => ⟨fun e => ?_, hm t u h⟩, fun t ht => hc t.1 t.2 ⟨_, ht⟩ rfl,
      fun t => hr t.1 t.2, fun t a h => hp a t.1 h t.2⟩
    cases hu t u h e
    exact ⟨rfl, rfl⟩

private theorem lateWeight_eq : lateWeight (i, T) =
    ∑ j ∈ Finset.univ.filter (fun j => dueDate i j < completion (i, T) j), weight i j := by
  rw [Finset.sum_filter]
  exact Finset.sum_range _

/-! ### Soundness and completeness -/

private theorem sound (i : Input) (T : Table) (h : inspect k (i, T) = true) :
    WellFormed k i ∧ JobShopFixedJobsWeightedLateJobsFeasible i := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, shopTest_iff, scheduleTest_iff,
    lateWeight_eq] at h
  exact ⟨h.1.1, _, _, h.1.2, h.2⟩

private theorem start_operationTimes (σ : Task i.1 → ℕ) (t : Task i.1) :
    start (i, operationTimes i σ) t.1 t.2 = σ t := by
  simp [start, operationTimes]

open Polynomial in
private theorem complete (i : Input)
    (h : WellFormed k i ∧ JobShopFixedJobsWeightedLateJobsFeasible i) :
    ∃ T, inspect k (i, T) = true ∧
      (bitEncode T).length ≤ (X * (C 24 * X + C 19)).eval (bitEncode i).length := by
  obtain ⟨hw, hf⟩ := h
  obtain ⟨σ, D, hs, hc, hb⟩ := exists_short_schedule (bitDecode_bitEncode i) hw hf
  refine ⟨operationTimes i σ, ?_, by simpa using hb⟩
  have hD (j : Job i) : completion (i, operationTimes i σ) j = D j := by
    have hpos := List.length_pos_iff.mpr (hw.2.2.1 _ (List.get_mem _ j))
    let l : Fin (i.1.2.1.get j).length := ⟨(i.1.2.1.get j).length - 1, by omega⟩
    rw [hs.2.2.2.2.1 j l (Nat.sub_add_cancel hpos), completion, size_eq, finish]
    exact congrArg₂ (· + ·) (start_operationTimes σ ⟨j, l⟩) (congrArg Prod.fst (op_eq ⟨j, l⟩))
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, shopTest_iff, scheduleTest_iff,
    lateWeight_eq, start_operationTimes, hD]
  exact ⟨⟨hw, hs⟩, hc⟩

/-- **JOB SHOP WITH `k` JOBS, WEIGHTED NUMBER OF LATE JOBS `J|prec;r_i;n=k|Σw_iU_i` belongs to NP
for every fixed `k : ℕ`.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time (extending NP membership to arbitrary `k : ℕ`, not only `k ≥ 3`, is derived
here). -/
public theorem jobShopFixedJobsWeightedLateJobs_mem_NP (k : ℕ) :
    jobShopFixedJobsWeightedLateJobsDec k ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed k i ∧ JobShopFixedJobsWeightedLateJobsFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn))
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
        cp))
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
        dp))
    (polyCanonical_list cp) (polyDecodable_list dp) (fun x => ?_) (polyInspect k) sound _ complete
  unfold jobShopFixedJobsWeightedLateJobsDec
  cases bitDecode (α := Input) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.JobShopFixedJobsWeightedLateJobs
