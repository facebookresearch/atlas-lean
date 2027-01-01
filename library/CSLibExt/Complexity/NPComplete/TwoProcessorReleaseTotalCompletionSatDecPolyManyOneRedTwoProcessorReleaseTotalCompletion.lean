/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to two-processor scheduling with release dates and total completion time

The reduction goes through binary PARTITION. Each entry contributes two jobs whose lengths
differ by twice the entry. At the cost bound, each pair runs on separate machines and starts
when the earlier work on its machine ends. Two final jobs share a release date equal to half
the earlier work and force the two workloads to agree. The reduction constructs the jobs and
bound by iterating a polynomial-time binary update in a polynomial-size workspace.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

open Partition
open TotalCompletionTimeWithReleaseTimes (TotalCompletionTimeWithReleaseTimesInstance)
open Finset

private structure Schedule (jobs : List (ℕ × ℕ)) where
  start : Fin jobs.length → ℕ
  cpu : Fin jobs.length → Fin 2
  separate : ∀ i j, i ≠ j → cpu i = cpu j →
    start i + (jobs.get i).1 ≤ start j ∨ start j + (jobs.get j).1 ≤ start i
  released : ∀ i, (jobs.get i).2 ≤ start i

private def Schedule.finish {jobs : List (ℕ × ℕ)} (s : Schedule jobs) (i : Fin jobs.length) :=
  s.start i + (jobs.get i).1

private def Schedule.cost {jobs : List (ℕ × ℕ)} (s : Schedule jobs) := ∑ i, s.finish i

private def Schedule.load {jobs : List (ℕ × ℕ)} (s : Schedule jobs) (m : Fin 2) :=
  ∑ i, if s.cpu i = m then (jobs.get i).1 else 0

private theorem Schedule.load_total {jobs : List (ℕ × ℕ)} (s : Schedule jobs) :
    s.load 0 + s.load 1 = (jobs.map Prod.fst).sum := by
  have hsum : (∑ i : Fin jobs.length, (jobs.get i).1) = (jobs.map Prod.fst).sum := by
    simp
  rw [Schedule.load, Schedule.load, ← sum_add_distrib, ← hsum]
  apply sum_congr rfl
  intro i _
  generalize s.cpu i = m
  fin_cases m <;> simp

private theorem Schedule.load_le {jobs : List (ℕ × ℕ)} (s : Schedule jobs) (m : Fin 2) (t : ℕ)
    (h : ∀ i, s.cpu i = m → s.finish i ≤ t) : s.load m ≤ t := by
  classical
  let S := univ.filter fun i => s.cpu i = m
  let slots (i : Fin jobs.length) := Ico (s.start i) (s.finish i)
  have hd : (S : Set (Fin jobs.length)).PairwiseDisjoint slots := by
    intro i hi j hj hij
    have hi' : s.cpu i = m := (mem_filter.mp hi).2
    have hj' : s.cpu j = m := (mem_filter.mp hj).2
    have hsep := s.separate i j hij (hi'.trans hj'.symm)
    change s.finish i ≤ s.start j ∨ s.finish j ≤ s.start i at hsep
    exact disjoint_left.mpr fun k hk hl => by
      have := mem_Ico.mp hk
      have := mem_Ico.mp hl
      omega
  have hs : S.biUnion slots ⊆ range t := by
    intro k hk
    obtain ⟨i, hi, hk⟩ := mem_biUnion.mp hk
    exact mem_range.mpr ((mem_Ico.mp hk).2.trans_le (h i (mem_filter.mp hi).2))
  have hc := card_le_card hs
  rw [card_biUnion hd, card_range] at hc
  simpa only [slots, Schedule.finish, Nat.card_Ico, Nat.add_sub_cancel_left, S,
    sum_filter, Schedule.load] using hc

private def Schedule.tail {a : ℕ × ℕ} {jobs : List (ℕ × ℕ)} (s : Schedule (a :: jobs)) :
    Schedule jobs where
  start i := s.start i.succ
  cpu i := s.cpu i.succ
  separate i j hij := s.separate i.succ j.succ (fun e => hij (Fin.succ_injective _ e))
  released i := s.released i.succ

private def Schedule.cons {a : ℕ × ℕ} {jobs : List (ℕ × ℕ)} (s : Schedule jobs) (t : ℕ) (m : Fin 2)
    (hr : a.2 ≤ t) (ht : ∀ i, s.cpu i = m → s.finish i ≤ t) : Schedule (a :: jobs) where
  start := Fin.cons t s.start
  cpu := Fin.cons m s.cpu
  released i := Fin.cases hr s.released i
  separate i j := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp
    · intro _ e
      exact Or.inr (ht _ e.symm)
    · intro _ e
      exact Or.inl (ht _ e)
    · intro h
      exact s.separate _ _ (fun e => h (congrArg Fin.succ e))

private theorem Schedule.cost_tail {a : ℕ × ℕ} {jobs : List (ℕ × ℕ)} (s : Schedule (a :: jobs)) :
    s.cost = s.start 0 + a.1 + s.tail.cost := by
  exact Fin.sum_univ_succ (fun i : Fin (jobs.length + 1) => s.finish i)

private theorem Schedule.load_tail {a : ℕ × ℕ} {jobs : List (ℕ × ℕ)} (s : Schedule (a :: jobs))
    (m : Fin 2) :
    s.load m = (if s.cpu 0 = m then a.1 else 0) + s.tail.load m := by
  exact Fin.sum_univ_succ (fun i : Fin (jobs.length + 1) =>
    if s.cpu i = m then ((a :: jobs).get i).1 else 0)

private theorem Schedule.finish_le_cost {jobs : List (ℕ × ℕ)} (s : Schedule jobs)
    (i : Fin jobs.length) : s.finish i ≤ s.cost :=
  single_le_sum (f := s.finish) (fun _ _ => Nat.zero_le _) (mem_univ i)

private structure Batch where
  jobs : List (ℕ × ℕ)
  half : ℕ
  bound : ℕ

private def Batch.base (b : Batch) := 2 * b.half + b.bound + 1

private def batch : List ℕ → Batch
  | [] => ⟨[], 0, 0⟩
  | a :: xs =>
    let b := batch xs
    let half := b.half + b.base + a
    { jobs := (b.base + 2 * a, 0) :: (b.base, 0) :: b.jobs
      half := half
      bound := b.bound + 2 * half }

private def instanceOf (b : Batch) : TotalCompletionTimeWithReleaseTimesInstance :=
  ((b.base, b.half) :: (b.base, b.half) :: b.jobs, b.bound + 2 * (b.half + b.base))

private theorem batch_work (xs : List ℕ) :
    ((batch xs).jobs.map Prod.fst).sum = 2 * (batch xs).half := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [batch, List.map_cons, List.sum_cons] at *
    omega

-- The two front jobs are longer than all the time available for their starts and for
-- the other jobs' completions. They overlap, and each earlier job finishes before
-- the front job on its own machine starts.
private theorem split_pair {jobs : List (ℕ × ℕ)} {a b : ℕ × ℕ} (s : Schedule (a :: b :: jobs))
    {d : ℕ} (ha : d < a.1) (hb : d < b.1) (hc : s.cost ≤ a.1 + b.1 + d) :
    s.cpu 0 ≠ s.cpu (Fin.succ 0) ∧
    (∀ i, s.tail.tail.cpu i = s.cpu 0 → s.tail.tail.finish i ≤ s.start 0) ∧
    (∀ i, s.tail.tail.cpu i = s.cpu (Fin.succ 0) →
      s.tail.tail.finish i ≤ s.start (Fin.succ 0)) := by
  rw [s.cost_tail, s.tail.cost_tail] at hc
  change s.start 0 + a.1 + (s.start (Fin.succ 0) + b.1 + s.tail.tail.cost) ≤ _ at hc
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have h := s.separate 0 (Fin.succ 0) (by simp) e
    change s.start 0 + a.1 ≤ s.start (Fin.succ 0) ∨ _ at h
    change _ ∨ s.start (Fin.succ 0) + b.1 ≤ s.start 0 at h
    omega
  · intro i e
    have h := s.separate i.succ.succ 0 (by simp) e
    change s.tail.tail.finish i ≤ s.start 0 ∨ s.start 0 + a.1 ≤ s.tail.tail.start i at h
    have := s.tail.tail.finish_le_cost i
    have : s.tail.tail.start i ≤ s.tail.tail.finish i := Nat.le_add_right _ _
    omega
  · intro i e
    have hi : i.succ.succ ≠ (Fin.succ 0 : Fin (jobs.length + 2)) :=
      (Fin.succ_injective _).ne (Fin.succ_ne_zero i)
    have h := s.separate i.succ.succ (Fin.succ 0) hi e
    change s.tail.tail.finish i ≤ s.start (Fin.succ 0) ∨
      s.start (Fin.succ 0) + b.1 ≤ s.tail.tail.start i at h
    have := s.tail.tail.finish_le_cost i
    have : s.tail.tail.start i ≤ s.tail.tail.finish i := Nat.le_add_right _ _
    omega

private theorem cpu_cases {m n : Fin 2} (h : m ≠ n) (k : Fin 2) : k = m ∨ k = n :=
  (by decide : ∀ m n k : Fin 2, m ≠ n → k = m ∨ k = n) m n k h

private theorem load_distinct {jobs : List (ℕ × ℕ)} (s : Schedule jobs) {m n : Fin 2} (h : m ≠ n) :
    s.load m + s.load n = (jobs.map Prod.fst).sum := by
  fin_cases m <;> fin_cases n <;> first | contradiction | exact s.load_total |
    exact (Nat.add_comm _ _).trans s.load_total

private theorem extract (xs : List ℕ) (s : Schedule (batch xs).jobs)
    (hc : s.cost ≤ (batch xs).bound) :
    s.cost = (batch xs).bound ∧
    ∃ ys : List ℕ, ys.Sublist xs ∧ s.load 0 + xs.sum = (batch xs).half + 2 * ys.sum := by
  induction xs with
  | nil => exact ⟨by simp [Schedule.cost, batch],
      [], .slnil, by simp [Schedule.load, batch]⟩
  | cons a xs ih =>
    let b := batch xs
    change Schedule ((b.base + 2 * a, 0) :: (b.base, 0) :: b.jobs) at s
    change s.cost ≤ b.bound + 2 * (b.half + b.base + a) at hc
    have hbase : b.base = 2 * b.half + b.bound + 1 := rfl
    obtain ⟨hne, h₀, h₁⟩ := split_pair s (d := b.bound + 2 * b.half)
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hw := load_distinct s.tail.tail hne
    change _ = ((batch xs).jobs.map Prod.fst).sum at hw
    rw [batch_work] at hw
    have hstart : 2 * b.half ≤ s.start 0 + s.start (Fin.succ 0) := by
      change s.tail.tail.load (s.cpu 0) + s.tail.tail.load (s.cpu (Fin.succ 0)) =
        2 * b.half at hw
      rw [← hw]
      exact Nat.add_le_add (s.tail.tail.load_le _ _ h₀) (s.tail.tail.load_le _ _ h₁)
    have hcost : s.cost = s.start 0 + (b.base + 2 * a) +
        (s.start (Fin.succ 0) + b.base + s.tail.tail.cost) := by
      rw [s.cost_tail, s.tail.cost_tail]
      rfl
    obtain ⟨he, ys, hys, hsum⟩ := ih s.tail.tail (by change s.tail.tail.cost ≤ b.bound; omega)
    change s.tail.tail.cost = b.bound at he
    change s.tail.tail.load 0 + xs.sum = b.half + 2 * ys.sum at hsum
    refine ⟨by change s.cost = b.bound + 2 * (b.half + b.base + a); omega, ?_⟩
    have hload := s.load_tail 0
    rw [s.tail.load_tail] at hload
    change s.load 0 = (if s.cpu 0 = 0 then b.base + 2 * a else 0) +
      ((if s.cpu (Fin.succ 0) = 0 then b.base else 0) + s.tail.tail.load 0) at hload
    by_cases hm : s.cpu 0 = 0
    · refine ⟨a :: ys, hys.cons_cons a, ?_⟩
      have hn : s.cpu (Fin.succ 0) ≠ 0 := fun e => hne (hm.trans e.symm)
      simp only [hm, hn, ite_true, ite_false, zero_add] at hload
      change s.load 0 + (a :: xs).sum = b.half + b.base + a + 2 * (a :: ys).sum
      simp only [List.sum_cons]
      omega
    · have hn : s.cpu (Fin.succ 0) = 0 := by
        exact ((cpu_cases hne 0).resolve_left (Ne.symm hm)).symm
      refine ⟨ys, hys.cons a, ?_⟩
      simp only [hm, hn, ite_true, ite_false, zero_add] at hload
      change s.load 0 + (a :: xs).sum = b.half + b.base + a + 2 * ys.sum
      simp only [List.sum_cons]
      omega

-- Put one job after the previous workload on each machine.
private theorem extend {jobs : List (ℕ × ℕ)} (s : Schedule jobs)
    (hs : ∀ i, s.finish i ≤ s.load (s.cpu i)) (a b : ℕ × ℕ)
    (m n : Fin 2) (hne : m ≠ n) (ta tb : ℕ) (ha : a.2 ≤ ta) (hb : b.2 ≤ tb)
    (hm : s.load m ≤ ta) (hn : s.load n ≤ tb) :
    ∃ e : Schedule (a :: b :: jobs),
      e.cost = ta + a.1 + (tb + b.1) + s.cost ∧
      (∀ k, e.load k = (if m = k then a.1 else 0) +
        ((if n = k then b.1 else 0) + s.load k)) ∧
      (ta = s.load m → tb = s.load n → ∀ i, e.finish i ≤ e.load (e.cpu i)) := by
  let r := s.cons tb n hb fun i h => (hs i).trans (by rw [h]; exact hn)
  let e := r.cons ta m ha fun i => by
    induction i using Fin.cases with
    | zero => exact fun h => (hne h.symm).elim
    | succ i =>
      intro h
      change s.cpu i = m at h
      exact (hs i).trans (by rw [h]; exact hm)
  have hcost : e.cost = ta + a.1 + (tb + b.1) + s.cost := by
    rw [e.cost_tail]
    change ta + a.1 + r.cost = _
    rw [r.cost_tail]
    change ta + a.1 + (tb + b.1 + s.cost) = _
    omega
  have loads (k : Fin 2) :
      e.load k = (if m = k then a.1 else 0) + ((if n = k then b.1 else 0) + s.load k) := by
    rw [e.load_tail]
    change _ + r.load k = _
    rw [r.load_tail]
    rfl
  refine ⟨e, hcost, loads, ?_⟩
  intro ea eb i
  induction i using Fin.cases with
  | zero =>
    change ta + a.1 ≤ e.load m
    simp [loads, hne.symm, ea, Nat.add_comm]
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      change tb + b.1 ≤ e.load n
      simp [loads, hne, eb, Nat.add_comm]
    | succ i =>
      change s.finish i ≤ e.load (s.cpu i)
      rw [loads]
      have := hs i
      omega

private theorem realize {ys xs : List ℕ} (h : ys.Sublist xs) :
    ∃ s : Schedule (batch xs).jobs,
      s.cost = (batch xs).bound ∧
      s.load 0 + xs.sum = (batch xs).half + 2 * ys.sum ∧
      ∀ i, s.finish i ≤ s.load (s.cpu i) := by
  induction h with
  | slnil =>
    let s : Schedule [] := ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    exact ⟨s, by simp [Schedule.cost, batch], by simp [Schedule.load, batch], fun i => Fin.elim0 i⟩
  | @cons ys xs a _ ih =>
    obtain ⟨s, hc, he, hs⟩ := ih
    let b := batch xs
    have hw := s.load_total
    rw [batch_work] at hw
    obtain ⟨e, ec, el, ef⟩ := extend s hs (b.base + 2 * a, 0) (b.base, 0)
      1 0 (by decide) (s.load 1) (s.load 0) (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl
    refine ⟨e, ?_, ?_, ef rfl rfl⟩
    · change e.cost = b.bound + 2 * (b.half + b.base + a)
      change e.cost = s.load 1 + (b.base + 2 * a) + (s.load 0 + b.base) + s.cost at ec
      change s.cost = b.bound at hc
      change s.load 0 + s.load 1 = 2 * b.half at hw
      omega
    · change e.load 0 + (a :: xs).sum = b.half + b.base + a + 2 * ys.sum
      change s.load 0 + xs.sum = b.half + 2 * ys.sum at he
      have e₀ : e.load 0 = b.base + s.load 0 := by simpa using el 0
      simp only [List.sum_cons]
      omega
  | @cons_cons ys xs a _ ih =>
    obtain ⟨s, hc, he, hs⟩ := ih
    let b := batch xs
    have hw := s.load_total
    rw [batch_work] at hw
    obtain ⟨e, ec, el, ef⟩ := extend s hs (b.base + 2 * a, 0) (b.base, 0)
      0 1 (by decide) (s.load 0) (s.load 1) (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl
    refine ⟨e, ?_, ?_, ef rfl rfl⟩
    · change e.cost = b.bound + 2 * (b.half + b.base + a)
      change s.cost = b.bound at hc
      change e.cost = s.load 0 + (b.base + 2 * a) + (s.load 1 + b.base) + s.cost at ec
      change s.load 0 + s.load 1 = 2 * b.half at hw
      omega
    · change e.load 0 + (a :: xs).sum = b.half + b.base + a + 2 * (a :: ys).sum
      change s.load 0 + xs.sum = b.half + 2 * ys.sum at he
      have e₀ : e.load 0 = b.base + 2 * a + s.load 0 := by simpa using el 0
      simp only [List.sum_cons]
      omega

private theorem correct (xs : List ℕ) :
    TwoProcessorReleaseTotalCompletionFeasible (instanceOf (batch xs)) ↔ PartitionFeasible xs := by
  let b := batch xs
  let a := (b.base, b.half)
  constructor
  · rintro ⟨start, cpu, sep, rel, cost⟩
    let s : Schedule (a :: a :: b.jobs) := ⟨start, cpu, sep, rel⟩
    have hc : s.cost ≤ b.bound + 2 * (b.half + b.base) := cost
    have hb : b.base = 2 * b.half + b.bound + 1 := rfl
    obtain ⟨hne, hl, hr⟩ := split_pair s (d := b.bound + 2 * b.half)
      (by dsimp [a]; omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
    have hcost : s.cost = s.start 0 + b.base +
        (s.start (Fin.succ 0) + b.base + s.tail.tail.cost) := by
      rw [s.cost_tail, s.tail.cost_tail]
      rfl
    have h₀ : b.half ≤ s.start 0 := s.released 0
    have h₁ : b.half ≤ s.start (Fin.succ 0) := s.released (Fin.succ 0)
    have htail : s.tail.tail.cost ≤ (batch xs).bound := by
      change s.tail.tail.cost ≤ b.bound
      omega
    obtain ⟨he, ys, hys, hsum⟩ := extract xs s.tail.tail htail
    change s.tail.tail.cost = b.bound at he
    have hw := s.tail.tail.load_total
    change _ = ((batch xs).jobs.map Prod.fst).sum at hw
    rw [batch_work] at hw
    change _ = 2 * b.half at hw
    have hleft := s.tail.tail.load_le _ _ hl
    have hright := s.tail.tail.load_le _ _ hr
    have hloads (m : Fin 2) : s.tail.tail.load m ≤ b.half := by
      rcases cpu_cases hne m with hm | hm
      · rw [hm]
        omega
      · rw [hm]
        omega
    have hload := hloads 0
    have hload' := hloads 1
    change s.tail.tail.load 0 + xs.sum = b.half + 2 * ys.sum at hsum
    exact ⟨ys, hys, by omega⟩
  · rintro ⟨ys, hys, hsum⟩
    obtain ⟨s, hc, he, hs⟩ := realize hys
    have hw := s.load_total
    rw [batch_work] at hw
    change _ = 2 * b.half at hw
    change s.load 0 + xs.sum = b.half + 2 * ys.sum at he
    obtain ⟨e, ec, _⟩ := extend s hs a a 0 1 (by decide)
      b.half b.half le_rfl le_rfl (by omega) (by omega)
    refine ⟨e.start, e.cpu, e.separate, e.released, ?_⟩
    change e.cost ≤ b.bound + 2 * (b.half + b.base)
    change s.cost = b.bound at hc
    change e.cost = b.half + b.base + (b.half + b.base) + s.cost at ec
    omega

private theorem wellFormed (xs : List ℕ) :
    TotalCompletionTimeWithReleaseTimes.WellFormed (instanceOf (batch xs)) := by
  have hp : ∀ j ∈ (batch xs).jobs, 0 < j.1 := by
    induction xs with
    | nil => simp [batch]
    | cons a xs ih => simpa [batch, Batch.base] using ih
  simpa [TotalCompletionTimeWithReleaseTimes.WellFormed, instanceOf, Batch.base] using hp

/-! ## Binary construction -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_id)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

open EqualCardinalityPartition (Bits frames)

private def BinaryPoly (f : Bits → ℕ) := IsPolyTime (fun w => encodeNat (f w))

private theorem BinaryPoly.read {f : Bits → Bits} (hf : IsPolyTime f) :
    BinaryPoly (fun w => decodeNat (f w)) := by
  simpa only [BinaryPoly, Function.comp_def,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    using hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

private theorem BinaryPoly.add {f g : Bits → ℕ} (hf : BinaryPoly f) (hg : BinaryPoly g) :
    BinaryPoly (fun w => f w + g w) := by
  simpa only [BinaryPoly, decode_encodeNat] using polyEncodeAdd hf hg

private theorem BinaryPoly.twice {f : Bits → ℕ} (hf : BinaryPoly f) :
    BinaryPoly (fun w => 2 * f w) := by
  simpa only [two_mul] using hf.add hf

private def halfCode (w : Bits) := firstFrame (afterFrame w)
private def boundCode (w : Bits) := firstFrame (afterFrame (afterFrame w))
private def jobsCode (w : Bits) := afterFrame (afterFrame (afterFrame w))

private def header (x : Bits) (h c : ℕ) (jobs : Bits) :=
  delimit x ++ (delimit (encodeNat h) ++ (delimit (encodeNat c) ++ jobs))

private def state (x : Bits) (b : Batch) := header x b.half b.bound (bitEncode b.jobs)

private def push (p r : ℕ) (jobs : Bits) :=
  delimit (delimit (encodeNat p) ++ encodeNat r) ++ jobs

private theorem push_eq (p r : ℕ) (js : List (ℕ × ℕ)) :
    push p r (bitEncode js) = bitEncode ((p, r) :: js) := rfl

private def update (w : Bits) : Bits :=
  let h := decodeNat (halfCode w)
  let c := decodeNat (boundCode w)
  let a := decodeNat (firstFrame (firstFrame w))
  let p := 2 * h + c + 1
  let newHalf := h + p + a
  header (afterFrame (firstFrame w)) newHalf (c + 2 * newHalf)
    (push (p + 2 * a) 0 (push p 0 (jobsCode w)))

private def emit (w : Bits) : Bits :=
  let h := decodeNat (halfCode w)
  let c := decodeNat (boundCode w)
  let p := 2 * h + c + 1
  delimit (push p h (push p h (jobsCode w))) ++ encodeNat (c + 2 * (h + p))

private theorem polyRegisters :
    BinaryPoly (fun w => decodeNat (halfCode w)) ∧
    BinaryPoly (fun w => decodeNat (boundCode w)) ∧
    BinaryPoly (fun w => 2 * decodeNat (halfCode w) + decodeNat (boundCode w) + 1) ∧
    IsPolyTime jobsCode := by
  have hh : BinaryPoly (fun w => decodeNat (halfCode w)) :=
    BinaryPoly.read (polyAfterFrame.comp polyFirstFrame)
  have hc : BinaryPoly (fun w => decodeNat (boundCode w)) :=
    BinaryPoly.read ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have one : BinaryPoly (fun _ => 1) := polyConst (encodeNat 1)
  exact ⟨hh, hc, (hh.twice.add hc).add one,
    (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame⟩

private theorem polyPush {p r : Bits → ℕ} {js : Bits → Bits}
    (hp : BinaryPoly p) (hr : BinaryPoly r) (hj : IsPolyTime js) :
    IsPolyTime (fun w => push (p w) (r w) (js w)) :=
  polyPack (polyPack hp hr) hj

private theorem polyUpdate : IsPolyTime update := by
  obtain ⟨hh, hc, hp, hj⟩ := polyRegisters
  have ha := BinaryPoly.read (polyFirstFrame.comp polyFirstFrame)
  have hn := (hh.add hp).add ha
  have hz : IsPolyTime (fun _ : Bits => encodeNat 0) := polyConst (encodeNat 0)
  have jobs := polyPush (hp.add ha.twice) hz (polyPush hp hz hj)
  unfold update header
  exact polyPack (polyFirstFrame.comp polyAfterFrame)
    (polyPack hn (polyPack (hc.add hn.twice) jobs))

private theorem polyEmit : IsPolyTime emit := by
  obtain ⟨hh, hc, hp, hj⟩ := polyRegisters
  have withFinalJobs := polyPush hp hh (polyPush hp hh hj)
  have finish := hh.add hp
  unfold emit
  exact polyPack withFinalJobs (hc.add finish.twice)

private theorem update_state (p x : Bits) (ys : List ℕ) :
    update (state (delimit p ++ x) (batch ys)) = state x (batch (decodeNat p :: ys)) := by
  simp only [update, state, header, halfCode, boundCode, jobsCode, firstFrame_delimit,
    afterFrame_delimit, decode_encodeNat, batch, Batch.base, push_eq]

private theorem emit_state (x : Bits) (b : Batch) :
    emit (state x b) = bitEncode (instanceOf b) := by
  simp only [emit, state, header, halfCode, boundCode, jobsCode, firstFrame_delimit,
    afterFrame_delimit, decode_encodeNat, instanceOf, Batch.base, push_eq]
  rfl

-- Store a framed payload followed by enough zero bits for subsequent updates.
private def reserve (size : ℕ → ℕ) (payload : Bits → Bits) (w : Bits) : Bits :=
  delimit (payload w) ++ List.replicate (size w.length) false

private theorem polyReserve (size : ℕ → ℕ) (p : Polynomial ℕ)
    (hs : ∀ n, p.eval n = size n) {payload : Bits → Bits} (h : IsPolyTime payload) :
    IsPolyTime (reserve size payload) := by
  have pad := polySize p
  simp only [hs] at pad
  exact polyAppend (h.comp polyDelimit) pad

private theorem polyTakeInputLength {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun w => (f w).take w.length) := by
  have trunc (w : Bits) :
      List.zipWith xor (f w) (List.replicate w.length false) = (f w).take w.length := by
    apply List.ext_getElem
    · simp [Nat.min_comm]
    · intro i hi hj
      simp
  simpa only [Function.comp_def, Polynomial.eval_X, trunc] using
    (polyPair hf (polySize Polynomial.X)).comp ZipXor.isPolyTime_zipWith_xor

private def tick (w : Bits) : Bits :=
  (if (firstFrame (firstFrame w)).isEmpty then w
   else reserve id (update ∘ firstFrame) w).take w.length

private theorem tick_length (w : Bits) : (tick w).length = w.length := by
  unfold tick
  split <;> simp [reserve]

private theorem polyTick : IsPolyTime tick :=
  polyTakeInputLength (polyIte ((polyFirstFrame.comp polyFirstFrame).comp polyIsEmpty)
    isPolyTime_id
    (polyReserve id Polynomial.X (fun n => by simp) (polyFirstFrame.comp polyUpdate)))

private def Fits (m : ℕ) (b : Batch) : Prop :=
  b.half.size ≤ 5 * m ∧ b.bound.size ≤ 5 * m ∧ (bitEncode b.jobs).length ≤ 48 * m ^ 2

private theorem fits_step {m : ℕ} {ys : List ℕ} (hf : Fits m (batch ys)) (p : Bits) :
    Fits (m + (delimit p).length) (batch (decodeNat p :: ys)) := by
  obtain ⟨hh, hc, hj⟩ := hf
  let n := m + (delimit p).length
  let k := 5 * m + p.length + 1
  let a := decodeNat p
  let b' := batch (a :: ys)
  have ha : a.size ≤ p.length + 1 := by
    simpa only [a, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  have hk : k + 4 ≤ 5 * n := by
    dsimp only [k, n]
    simp only [length_delimit]
    omega
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hh' := Nat.size_le.mp (show (batch ys).half.size ≤ k by dsimp [k]; omega)
  have hc' := Nat.size_le.mp (show (batch ys).bound.size ≤ k by dsimp [k]; omega)
  have ha' := Nat.size_le.mp (show a.size ≤ k by dsimp [k]; omega)
  have hs : b'.bound.size ≤ 5 * n := by
    apply le_trans (b := k + 4) _ hk
    apply Nat.size_le.mpr
    rw [pow_add]
    simp only [b', batch, Batch.base]
    omega
  have hsize (v : ℕ) (hv : v ≤ b'.bound) : v.size ≤ 5 * n :=
    (Nat.size_le_size hv).trans hs
  have hp := hsize (batch ys).base (by simp only [b', batch]; omega)
  have hq := hsize ((batch ys).base + 2 * a) (by simp only [b', batch]; omega)
  change Fits n b'
  refine ⟨hsize _ (by simp only [b', batch]; omega), hs, ?_⟩
  have hmn : m + 1 ≤ n := by simp [n, length_delimit]
  have hsquare : 48 * m ^ 2 + 48 * n ≤ 48 * n ^ 2 := by
    have := Nat.mul_le_mul_left n hmn
    have := Nat.mul_le_mul_left m (show m ≤ n by omega)
    nlinarith
  change (bitEncode b'.jobs).length ≤ 48 * n ^ 2
  simp only [b', batch, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons,
    List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
    Nat.size_zero]
  omega

private theorem frame_size {m : ℕ} {b : Batch} (hf : Fits m b) (x : Bits) :
    (delimit (state x b)).length ≤ 128 * (m + x.length + 1) ^ 2 := by
  obtain ⟨hh, hc, hj⟩ := hf
  simp only [state, header, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith

private theorem iterate_state (ps : List Bits) (ys : List ℕ) (m : ℕ) (w : Bits) (k : ℕ)
    (hk : ps.length ≤ k) (hf : Fits m (batch ys))
    (hw : firstFrame w = state (frames ps) (batch ys))
    (hlen : 128 * (m + (frames ps).length + 1) ^ 2 ≤ w.length) :
    firstFrame (tick^[k] w) = state [] (batch ((ps.map decodeNat).reverse ++ ys)) := by
  induction ps generalizing ys m w k with
  | nil =>
    have hh : tick w = w := by simp [tick, hw, frames, state, header]
    simpa [frames, Function.iterate_fixed hh] using hw
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hframes : frames (p :: ps) = delimit p ++ frames ps := rfl
      have hu : update (firstFrame w) = state (frames ps) (batch (decodeNat p :: ys)) := by
        rw [hw, hframes, update_state]
      have hb : (firstFrame (firstFrame w)).isEmpty = false := by
        rw [hw, hframes]
        simp only [state, header, firstFrame_delimit]
        cases p <;> rfl
      have hf' := fits_step hf p
      rw [hframes, List.length_append, ← Nat.add_assoc] at hlen
      have hfit : (delimit (state (frames ps) (batch (decodeNat p :: ys)))).length ≤
          w.length := (frame_size hf' (frames ps)).trans hlen
      have ht : firstFrame (tick w) = state (frames ps) (batch (decodeNat p :: ys)) := by
        simp only [tick, hb, Bool.false_eq_true, ite_false, reserve, Function.comp_apply, hu]
        rw [List.take_append, List.take_of_length_le hfit, firstFrame_delimit]
      rw [Function.iterate_succ_apply, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact ih _ _ _ _ (by simpa using hk) hf' ht (by rwa [tick_length])

private def workspaceSize (n : ℕ) : ℕ := 128 * (n + 1) ^ 2

private def initial : Bits → Bits := reserve workspaceSize (fun x => state x (batch []))

private def compile : Bits → Bits :=
  (emit ∘ firstFrame) ∘ (fun w => tick^[(bitEncode w).length + 1] w) ∘ initial

private theorem polyCompile : IsPolyTime compile := by
  have seed : IsPolyTime (fun x : Bits => state x (batch [])) :=
    polyPack isPolyTime_id (polyConst [false, false])
  have init : IsPolyTime initial :=
    polyReserve workspaceSize (Polynomial.C 128 * (Polynomial.X + 1) ^ 2)
      (by intro n; simp [workspaceSize]) seed
  have loop : IsPolyTime (fun w : Bits => tick^[(bitEncode w).length + 1] w) :=
    IsPolyTime.iterate polyTick 0 (fun w => by simp [length_bitEncode_bits, tick_length])
  unfold compile
  exact (init.comp loop).comp (polyFirstFrame.comp polyEmit)

private theorem compile_decode {x : Bits} {xs : List ℕ} (hx : bitDecode x = some xs) :
    compile x = bitEncode (instanceOf (batch xs.reverse)) := by
  simp only [compile, Function.comp_apply]
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp ((decode_list_nat x).symm.trans hx)
  have he : x = frames ps := blocks_decode_sound hp
  have hs : firstFrame (initial x) = state (frames ps) (batch []) := by
    rw [initial, reserve, firstFrame_delimit, he]
  have hlen : 128 * (0 + (frames ps).length + 1) ^ 2 ≤ (initial x).length := by
    simp [initial, reserve, workspaceSize, ← he]
  have hcount : ps.length ≤ (bitEncode (initial x)).length + 1 := by
    have hps : ps.length ≤ x.length := he ▸ length_le_length_flatten_delimit ps
    simp only [length_bitEncode_bits, initial, reserve, state, header, length_delimit,
      List.length_append, List.length_replicate]
    omega
  have hzero : Fits 0 (batch []) := by
    change 0 ≤ 0 ∧ 0 ≤ 0 ∧ 0 ≤ 0
    decide
  rw [iterate_state ps [] 0 _ _ hcount hzero hs hlen, List.append_nil, emit_state]

private theorem partition_reduction :
    Cslib.Complexity.PolyManyOneRed partitionDec twoProcessorReleaseTotalCompletionDec := by
  classical
  have valid := polyDecodable_list polyDecodable_nat id isPolyTime_id
  refine ⟨fun x => if (bitDecode (α := List ℕ) x).isSome then compile x else [],
    polyIte valid polyCompile (polyConst []), fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some xs =>
    simp only [hx, Option.isSome_some, ite_true]
    rw [compile_decode hx, Bool.eq_iff_iff]
    simp only [partitionDec, hx, twoProcessorReleaseTotalCompletionDec, bitDecode_bitEncode,
      decide_eq_true_eq, wellFormed, true_and, correct]
    constructor
    · rintro ⟨ys, hys, he⟩
      exact ⟨ys.reverse, hys.reverse, by simpa using he⟩
    · rintro ⟨ys, hys, he⟩
      exact ⟨ys.reverse, by simpa using hys.reverse, by simpa using he⟩

/-- **SAT reduces to TWO PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME
`P2|r_i|ΣC_i`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust, *Complexity results for scheduling
problems*; Lenstra, Rinnooy Kan and Brucker (1977) for `1|r_j|ΣC_j`. -/
public theorem satDec_polyManyOneRed_twoProcessorReleaseTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorReleaseTotalCompletionDec
    :=
  Cslib.Complexity.PolyManyOneRed.trans
    (partition_npComplete.2 _ cook_levin_SAT_np_complete.1) partition_reduction

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion
