/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Enum
import Mathlib.Data.List.OfFn

/-!
# JOB-SHOP SCHEDULING with two processors and at most three tasks per job belongs to NP

A certificate for an instance `(m, jobs, D)` is a list `S : List (List ℕ)` with one row per job:
entry `k` of row `j` is the start time of task `k` of job `j`, both numbered from `0`, and a missing
entry counts as `0` (`start`). The test `check` on the decoded instance and the decoded certificate
verifies that `m = 2` and `0 < D`, that every job has at least one and at most three tasks, that
every task is on processor `1` or `2`, and, for the list `tasks jobs` of all tasks:

* the last task of every job finishes by `D`;
* two tasks on the same processor that start at the same time are the same task, and a task that
  starts after another task on its processor starts no earlier than that task finishes;
* two consecutive tasks of a job are on different processors, and the second starts no earlier than
  the first finishes.

By `check_iff`, `check` accepts `S` exactly when the instance is well formed and the start times
read off `S` form a job-shop schedule meeting the deadline `D` (`IsSchedule`). Every start time of
such a schedule is at most `D` (`start_le`), so a yes-instance whose canonical encoding has length
`n` has an accepted certificate of encoded length at most `n * (12 * n + 7)` (`complete`). The test
`check` is raw polynomial-time, and membership in NP follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

The decision problem and well-formedness predicates are defined in
`CSLibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasksDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open JobShopScheduling (JobShopSchedulingInstance JobShopSchedulingFeasible Task taskLength
  taskProcessor)

/-! ### The verifier -/

/-- All tasks of the jobs `jobs`, in order, with jobs and tasks numbered from `0`. Task `k` of job
`j`, given in `jobs` as the pair `(l, p)` of its length and its processor, is listed as
`((j, k), (l, p))`. -/
private def tasks (jobs : List (List (ℕ × ℕ))) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  jobs.zipIdx.flatMap fun q => q.1.zipIdx.map fun r => ((q.2, r.2), r.1)

/-- The start time that the certificate `S` gives to task `a.2` of job `a.1`: entry `a.2` of row
`a.1`, or `0` when `S` has no such entry. -/
private def start (S : List (List ℕ)) (a : ℕ × ℕ) : ℕ := (S.getD a.1 []).getD a.2 0

/-- The verifier on an instance `z.1 = (m, jobs, D)` and a certificate `z.2` of start times: the
conditions listed in the module documentation. -/
private def check (z : JobShopSchedulingInstance × List (List ℕ)) : Bool :=
  decide (z.1.1 = 2 ∧ 0 < z.1.2.2) &&
  (z.1.2.1.all fun job => decide (0 < job.length ∧ job.length ≤ 3) &&
    job.all fun t => decide (1 ≤ t.2 ∧ t.2 ≤ 2)) &&
  (tasks z.1.2.1).all fun a =>
    (!decide (a.1.2 + 1 = (z.1.2.1.getD a.1.1 []).length) ||
      decide (start z.2 a.1 + a.2.1 ≤ z.1.2.2)) &&
    (tasks z.1.2.1).all fun b =>
      (!decide (a.2.2 = b.2.2) ||
        (!decide (start z.2 a.1 = start z.2 b.1) || decide (a.1 = b.1)) &&
        (!decide (start z.2 b.1 < start z.2 a.1) ||
          decide (start z.2 b.1 + b.2.1 ≤ start z.2 a.1))) &&
      (!decide (a.1.1 = b.1.1 ∧ b.1.2 = a.1.2 + 1) ||
        !decide (a.2.2 = b.2.2) && decide (start z.2 a.1 + a.2.1 ≤ start z.2 b.1))

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check tasks start
  fun_prop

/-! ### Correctness -/

/-- The start times `σ` form a job-shop schedule for the instance `i` that meets its deadline: the
condition that `JobShopScheduling.JobShopSchedulingFeasible` asks of some `σ`. -/
private def IsSchedule (i : JobShopSchedulingInstance) (σ : Task i → ℕ) : Prop :=
  (∀ t t', taskProcessor i t = taskProcessor i t' → σ t = σ t' → t = t') ∧
  (∀ t t', taskProcessor i t = taskProcessor i t' → σ t' < σ t →
    σ t' + taskLength i t' ≤ σ t) ∧
  (∀ j (k k' : Fin (i.2.1.get j).length), k'.1 = k.1 + 1 →
    σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, k'⟩) ∧
  ∀ j (k : Fin (i.2.1.get j).length), k.1 + 1 = (i.2.1.get j).length →
    σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2

private theorem forall_mem_tasks {i : JobShopSchedulingInstance}
    {Q : (ℕ × ℕ) × (ℕ × ℕ) → Prop} : (∀ a ∈ tasks i.2.1, Q a) ↔
      ∀ t : Task i, Q ((t.1.1, t.2.1), (i.2.1.get t.1).get t.2) := by
  simp only [tasks, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_zipIdx',
    Sigma.forall, Fin.forall_iff, List.get_eq_getElem]

/-- The verifier accepts the instance `i` with the certificate `S` exactly when `i` is well formed
and the start times read off `S` form a job-shop schedule for `i` that meets its deadline. -/
private theorem check_iff {i : JobShopSchedulingInstance} {S : List (List ℕ)} :
    check (i, S) = true ↔ WellFormed i ∧ IsSchedule i fun t => start S (t.1, t.2) := by
  have hc : (∀ job ∈ i.2.1, job.IsChain fun t t' => t.2 ≠ t'.2) ↔
      ∀ j (k k' : Fin (i.2.1.get j).length), k'.1 = k.1 + 1 →
        taskProcessor i ⟨j, k⟩ ≠ taskProcessor i ⟨j, k'⟩ := by
    simp only [List.forall_mem_iff_getElem, List.isChain_iff_getElem, taskProcessor, Fin.forall_iff,
      List.get_eq_getElem]
    exact ⟨fun h j hj k hk k' hk' e => by subst e; exact h j hj k hk',
      fun h j hj k hk => h j hj k (by omega) (k + 1) hk rfl⟩
  have hg (j : Fin i.2.1.length) : i.2.1.getD j [] = i.2.1.get j := by simp
  have he : ∀ t t' : Task i, (t.1.1, t.2.1) = (t'.1.1, t'.2.1) ↔ t = t' := by
    rintro ⟨⟨j, hj⟩, k, hk⟩ ⟨⟨j', hj'⟩, k', hk'⟩
    exact ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, forall_mem_tasks, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ← imp_iff_not_or, WellFormed,
    JobShopScheduling.WellFormed, hc, hg, he, IsSchedule]
  constructor
  · rintro ⟨⟨⟨hm, hD⟩, hl⟩, h⟩
    exact ⟨⟨⟨by omega, fun j hj => List.length_pos_iff.mp (hl j hj).1.1,
      hm ▸ fun j hj => (hl j hj).2, fun j k k' e => (((h ⟨j, k⟩).2 ⟨j, k'⟩).2 ⟨rfl, e⟩).1, hD⟩,
      hm, fun j hj => (hl j hj).1.2⟩, fun t t' e => (((h t).2 t').1 e).1,
      fun t t' e => (((h t).2 t').1 e).2,
      fun j k k' e => (((h ⟨j, k⟩).2 ⟨j, k'⟩).2 ⟨rfl, e⟩).2, fun j k => (h ⟨j, k⟩).1⟩
  · rintro ⟨⟨⟨-, hn, hp, hq, hD⟩, hm, hl⟩, h₁, h₂, h₃, h₄⟩
    refine ⟨⟨⟨hm, hD⟩, fun j hj => ⟨⟨List.length_pos_iff.mpr (hn j hj), hl j hj⟩, hm ▸ hp j hj⟩⟩,
      fun t => ⟨h₄ t.1 t.2, fun t' => ⟨fun e => ⟨h₁ t t' e, h₂ t t' e⟩, ?_⟩⟩⟩
    obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := t'
    rintro ⟨e, e'⟩
    obtain rfl := Fin.ext e
    exact ⟨hq _ _ _ e', h₃ _ _ _ e'⟩

/-! ### Certificate length and membership in NP -/

/-- In a job-shop schedule for `i` that meets its deadline, every task starts by the deadline. -/
private theorem start_le {i : JobShopSchedulingInstance} {σ : Task i → ℕ} (h : IsSchedule i σ)
    (t : Task i) : σ t ≤ i.2.2 := by
  obtain ⟨j, k, hk⟩ := t
  induction hd : (i.2.1.get j).length - 1 - k generalizing k with
  | zero => exact (Nat.le_add_right _ _).trans (h.2.2.2 j ⟨k, hk⟩ (by dsimp only; omega))
  | succ d ih =>
    have h₁ := h.2.2.1 j ⟨k, hk⟩ ⟨k + 1, by omega⟩ rfl
    have h₂ := ih (k + 1) (by omega) (by omega)
    omega

/-- A well-formed instance `i` with a job-shop schedule `σ` that meets its deadline has an accepted
certificate of encoded length at most `n * (12 * n + 7)`, where `n` is the length of the canonical
encoding of `i`. -/
private theorem complete {i : JobShopSchedulingInstance} (hw : WellFormed i)
    {σ : Task i → ℕ} (h : IsSchedule i σ) : ∃ S, check (i, S) = true ∧
      (bitEncode S).length ≤ (bitEncode i).length * (12 * (bitEncode i).length + 7) := by
  let S : List (List ℕ) := List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩
  have hS : (fun t : Task i => start S (t.1, t.2)) = σ := by funext t; simp [start, S]
  have hD : (bitEncode i.2.2).length ≤ (bitEncode i).length :=
    (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
  have hJ : i.2.1.length ≤ (bitEncode i).length := (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine ⟨S, check_iff.mpr ⟨hw, hS ▸ h⟩,
    (PolyRaw.length_encode_list_le S (3 * (2 * (bitEncode i).length + 1)) ?_).trans
      (Nat.mul_le_mul (by simpa [S] using hJ) (by omega))⟩
  simp only [S, List.forall_mem_ofFn_iff]
  refine fun j => (PolyRaw.length_encode_list_le _ (bitEncode i).length ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hw.2.2 _ (List.get_mem _ j)))
  simp only [List.forall_mem_ofFn_iff]
  exact fun k => (PolyRaw.length_encode_nat_mono (start_le h _)).trans hD

/-- **JOB-SHOP SCHEDULING with two processors and at most three tasks per job belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorJobShopThreeTasks_mem_NP :
    twoProcessorJobShopThreeTasksDec ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn))) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ JobShopSchedulingFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => ⟨(check_iff.mp h).1, _, (check_iff.mp h).2⟩)
    (Polynomial.X * (12 * Polynomial.X + 7)) fun i ⟨hw, σ, hσ⟩ => by simpa using complete hw hσ
  cases h : bitDecode (α := JobShopSchedulingInstance) x <;>
    simp [twoProcessorJobShopThreeTasksDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopThreeTasks
