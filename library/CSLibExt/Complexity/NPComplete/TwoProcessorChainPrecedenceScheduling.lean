/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceSchedulingDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# SAT reduces to two-processor scheduling with chain precedences

`satDec_polyManyOneRed_twoProcessorChainPrecedenceScheduling` uses singleton chains.
Double the entries of a PARTITION instance and give each processor the original total
as its time budget. A schedule then fills both budgets exactly. We omit zero entries
and allow one time unit when the entire list has weight zero.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling

open PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)
open Cslib.Complexity Cslib.Complexity.Karp PolynomialEncoding.StreamScan
open BitstringEncoding Computability Partition

section Helpers

/-- Independent jobs on two processors with a common deadline. -/
private def jobs (l : List ℕ) (d : ℕ) : PrecedenceConstrainedSchedulingInstance :=
  (l, 2, [], d)

/-- A processor's load fits by any time at which all its jobs have finished. -/
private def Fits {n : ℕ} (p s : Fin n → ℕ) (A : Finset (Fin n)) : Prop :=
  ∀ t : ℕ, (∀ j ∈ A, s j + p j ≤ t) → ∑ j ∈ A, p j ≤ t

-- Insert jobs by increasing start time. If neither side is free, three distinct jobs
-- run at the new start time.
private theorem splitJobs {n : ℕ} (p s : Fin n → ℕ) (hp : ∀ j, 0 < p j)
    (hc : ∀ t, (Finset.univ.filter fun j => s j ≤ t ∧ t < s j + p j).card ≤ 2)
    (T : Finset (Fin n)) :
    ∃ A B, A ∪ B = T ∧ Disjoint A B ∧ Fits p s A ∧ Fits p s B := by
  induction T using Finset.induction_on_max_value s with
  | empty => exact ⟨∅, ∅, by simp [Fits]⟩
  | insert i T hi hmax ih =>
    obtain ⟨A, B, rfl, hd, ha, hb⟩ := ih
    have free : (∀ j ∈ A, s j + p j ≤ s i) ∨ (∀ j ∈ B, s j + p j ≤ s i) := by
      by_contra! h
      obtain ⟨⟨a, ha', ea⟩, b, hb', eb⟩ := h
      have ia : i ≠ a := fun e => hi (e ▸ Finset.mem_union_left _ ha')
      have ib : i ≠ b := fun e => hi (e ▸ Finset.mem_union_right _ hb')
      have ab : a ≠ b := fun e => Finset.disjoint_left.mp hd ha' (e ▸ hb')
      have sub : ({i, a, b} : Finset _) ⊆
          Finset.univ.filter (fun j => s j ≤ s i ∧ s i < s j + p j) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hj with rfl | rfl | rfl
        · exact ⟨le_rfl, Nat.lt_add_of_pos_right (hp _)⟩
        · exact ⟨hmax _ (Finset.mem_union_left _ ha'), ea⟩
        · exact ⟨hmax _ (Finset.mem_union_right _ hb'), eb⟩
      have := (Finset.card_le_card sub).trans (hc _)
      simp [ia, ib, ab] at this
    have extend (U) (hu : Fits p s U) (h : ∀ j ∈ U, s j + p j ≤ s i) (hne : i ∉ U) :
        Fits p s (insert i U) := by
      intro t ht
      rw [Finset.sum_insert hne, add_comm]
      exact (Nat.add_le_add_right (hu _ h) _).trans (ht i (Finset.mem_insert_self ..))
    simp only [Finset.mem_union, not_or] at hi
    rcases free with h | h
    · exact ⟨insert i A, B, by simp, by simp [hd, hi.2], extend A ha h hi.1, hb⟩
    · exact ⟨A, insert i B, by simp, by simp [hd, hi.1], ha, extend B hb h hi.2⟩

/-- Number of jobs in progress at a given time. -/
private def busy (l : List ℕ) (s : Fin l.length → ℕ) (t : ℕ) : ℕ :=
  ∑ j, if s j ≤ t ∧ t < s j + l.get j then 1 else 0

private theorem busy_cons (l : List ℕ) (a u t : ℕ) (s : Fin l.length → ℕ) :
    busy (a :: l) (Fin.cons u s) t =
      (if u ≤ t ∧ t < u + a then 1 else 0) + busy l s t := by
  unfold busy
  simp only [List.length_cons, Fin.sum_univ_succ]
  rfl

-- Build both timelines from right to left in the list, appending each job to its side.
private theorem timelines {l a : List ℕ} (h : a.Sublist l) :
    ∃ s : Fin l.length → ℕ, (∀ j, s j + l.get j ≤ max a.sum (l.sum - a.sum)) ∧
      ∀ t, busy l s t ≤ (if t < a.sum then 1 else 0) + (if t < l.sum - a.sum then 1 else 0) := by
  induction h with
  | slnil => exact ⟨Fin.elim0, fun j => j.elim0, by simp [busy]⟩
  | @cons a l x h ih =>
    obtain ⟨s, he, hb⟩ := ih
    have := h.sum_le_sum fun _ _ => Nat.zero_le _
    refine ⟨Fin.cons (l.sum - a.sum) s, ?_, fun t => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_)
      · simp only [Fin.cons_zero, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
          List.sum_cons]
        omega
      · specialize he j
        simp only [Fin.cons_succ, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
          List.sum_cons] at he ⊢
        omega
    · rw [busy_cons, List.sum_cons]
      specialize hb t
      split_ifs at hb ⊢ <;> omega
  | @cons_cons a l x h ih =>
    obtain ⟨s, he, hb⟩ := ih
    refine ⟨Fin.cons a.sum s, ?_, fun t => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_)
      · simp [add_comm]
      · specialize he j
        simp only [Fin.cons_succ, List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
          List.sum_cons] at he ⊢
        omega
    · rw [busy_cons, List.sum_cons, List.sum_cons]
      specialize hb t
      split_ifs at hb ⊢ <;> omega

private theorem full_load (l : List ℕ) (d : ℕ) (hp : ∀ x ∈ l, 0 < x) (ht : l.sum = d * 2) :
    PrecedenceConstrainedSchedulingFeasible (jobs l d) ↔
      ∃ a : List ℕ, a.Sublist l ∧ a.sum = d := by
  constructor
  · rintro ⟨s, hc, he, -⟩
    obtain ⟨A, B, hu, hd, ha, hb⟩ :=
      splitJobs l.get s (fun j => hp _ (l.get_mem j)) hc Finset.univ
    have sum : ∑ j ∈ A ∪ B, l.get j = ∑ j ∈ A, l.get j + ∑ j ∈ B, l.get j :=
      Finset.sum_union hd
    rw [hu, ← List.sum_ofFn, List.ofFn_get, ht] at sum
    have h₁ := ha d fun j _ => he j
    have h₂ := hb d fun j _ => he j
    have h := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange l.length) l.get d
    rw [List.map_get_finRange] at h
    exact h.mpr ⟨A, fun j _ => List.mem_finRange j, by omega⟩
  · rintro ⟨a, h, eq⟩
    obtain ⟨s, he, hb⟩ := timelines h
    rw [eq, ht, show d * 2 - d = d by omega, max_self] at he
    refine ⟨s, fun t => ?_, he, fun i j hij => False.elim (List.not_mem_nil hij)⟩
    unfold PrecedenceConstrainedScheduling.running
    rw [Finset.card_filter]
    change busy l s t ≤ 2
    exact (hb t).trans (by split_ifs <;> omega)

private theorem accepts (l : List ℕ) :
    twoProcessorChainPrecedenceSchedulingDec
      (bitEncode (jobs ((l.map (· * 2)).filter (· != 0)) (max 1 l.sum))) = true ↔
      PartitionFeasible l := by
  classical
  let ds := (l.map (· * 2)).filter (· != 0)
  have hp : ∀ x ∈ ds, 0 < x := fun _ hx =>
    Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hx).2)
  have hw : WellFormed (jobs ds (max 1 l.sum)) := by
    refine ⟨rfl, hp, ?_, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
    simp only [jobs, F3UnitChainsLateJobs.ChainsWellFormed, List.nodup_nil,
      List.not_mem_nil, false_implies, implies_true, true_and]
    intro i h
    cases h <;> contradiction
  rw [twoProcessorChainPrecedenceSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw]
  have total : ds.sum = l.sum * 2 := by simpa [ds] using List.sum_map_mul_right l id 2
  by_cases hz : l.sum = 0
  · have empty : ds = [] := by
      by_contra hn
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ds hn
      exact (hp x hx).ne' (List.sum_eq_zero_iff.mp (by omega : ds.sum = 0) x hx)
    change PrecedenceConstrainedSchedulingFeasible (jobs ds _) ↔ _
    rw [empty]
    have bound (u : ℕ) : (PrecedenceConstrainedScheduling.running (jobs [] (max 1 l.sum))
        Fin.elim0 u).card ≤ 2 := by
      apply Finset.card_le_univ _ |>.trans
      change Fintype.card (Fin 0) ≤ 2
      simp
    exact iff_of_true ⟨Fin.elim0, bound, fun j => j.elim0, fun j => j.elim0⟩
      ⟨[], List.nil_sublist _, by simp [hz]⟩
  rw [max_eq_right (show 1 ≤ l.sum by omega), full_load _ _ hp total,
    feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨a, h, e⟩
    exact ⟨a, h.trans List.filter_sublist, e⟩
  · rintro ⟨a, h, e⟩
    exact ⟨_, h.filter (· != 0), by simpa using e⟩

/-- Drop empty frames, which encode zero durations. -/
private def durations := blocks [] (fun b => [true, b])
  (fun last => if last.isSome then [false] else [])

/-- Write the processor count and empty arc list before the positive deadline. -/
private def parameters := blocks (delimit (encodeNat 2) ++ delimit []) (fun b => [b])
  (fun last => if last.isSome then [] else [true])

private theorem durations_eq (l : List ℕ) :
    durations (l.flatMap fun a => delimit (encodeNat a)) = bitEncode (l.filter (· != 0)) := by
  induction l with
  | nil => exact blocks_nil _ _ _
  | cons a l ih =>
    rw [List.flatMap_cons, durations, blocks_frame, ← durations, ih]
    by_cases h : a = 0
    · subst a
      rfl
    · have hn : (encodeNat a).getLast?.isSome = true := by simp [Emit3.encodeNat_eq_nil, h]
      rw [List.filter_cons_of_pos (p := (· != 0)) (bne_iff_ne.mpr h),
        DenseSAT.Converter.bitEncode_cons,
        BinaryNatEncoding.bitEncode_nat, DenseSAT.Converter.delimit_eq, hn]
      simp

/-- Reframe the two fields of the SUBSET-SUM encoding. -/
private def convertJobs (x : List Bool) :=
  delimit (durations (field false true x)) ++ parameters (delimit (field true false x))

private theorem convert_eq (l : List ℕ) (d : ℕ) :
    convertJobs (encodeSS l d) = bitEncode (jobs (l.filter (· != 0)) (max 1 d)) := by
  have par : parameters (delimit (encodeNat d)) =
      delimit (encodeNat 2) ++ delimit [] ++ encodeNat (max 1 d) := by
    unfold parameters
    rw [← List.append_nil (delimit (encodeNat d)), blocks_frame, blocks_nil]
    by_cases h : d = 0
    · subst d
      rfl
    · have hn : (encodeNat d).getLast?.isSome = true := by simp [Emit3.encodeNat_eq_nil, h]
      simp [hn, max_eq_right (show 1 ≤ d by omega)]
  simp only [convertJobs, encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, durations_eq, par, List.append_assoc]
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [jobs, pair, BinaryNatEncoding.bitEncode_nat]
  rfl

end Helpers

/-- **SAT reduces to IDENTICAL PARALLEL MACHINE SCHEDULING P2|chains|Cmax.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Du, Leung, and Young (1991); Brucker and Knust's
classification (`P2|chains|C_max`). -/
public theorem satDec_polyManyOneRed_twoProcessorChainPrecedenceScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorChainPrecedenceSchedulingDec := by
  obtain ⟨f, hf, hf'⟩ := subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP
  have poly : IsPolyTime convertJobs :=
    polyAppend (((polyField false true).comp (polyBlocks _ _ _)).comp polyDelimit)
      (((polyField true false).comp polyDelimit).comp (polyBlocks _ _ _))
  refine ⟨convertJobs ∘ reduceToSubsetSum ∘ reduceFromSubsetSum ∘ f,
    ((hf.comp HardnessMachine.isPolyTime_reduceFromSubsetSum).comp
      MembershipMachine.isPolyTime_reduceToSubsetSum).comp poly, fun x => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l : List ℕ, reduceFromSubsetSum (f x) = bitEncode l := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  simp only [hf', reduceFromSubsetSum_correct, Function.comp_apply, hl, reduceToSubsetSum,
    bitDecode_bitEncode, convert_eq]
  exact Bool.eq_iff_iff.mpr ((partitionDec_bitEncode l).trans (accepts l).symm)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling
