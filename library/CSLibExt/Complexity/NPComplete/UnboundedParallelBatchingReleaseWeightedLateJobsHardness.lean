/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobsDefs
import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessMemNP
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to unbounded parallel batching with release dates and weighted late jobs
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs

open BitstringEncoding
open BoundedParallelBatchingReleaseCompletion (IsBatchSequence completion)
open UnboundedParallelBatchingReleaseWeightedTardiness
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding

private abbrev Instance := UnboundedParallelBatchingReleaseWeightedTardinessInstance

private def slot (d i a w : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (d + 1 + a, i * (d + 1), (i + 1) * (d + 1) + d, w)

private def make (d : ℕ) (xs : List ℕ) : Instance :=
  ((xs.zipIdx.map fun p => slot d p.2 0 (d + 1)) ++
    (xs.zipIdx.map fun p => slot d p.2 p.1 p.1), d)

private theorem poly_make : PolyRaw (fun p : ℕ × List ℕ => make p.1 p.2) := by
  have hd : PolyRaw (fun p : (ℕ × List ℕ) × ℕ × ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have ha : PolyRaw (fun p : (ℕ × List ℕ) × ℕ × ℕ => p.2.1) := PolyRaw.snd_fst
  have hi : PolyRaw (fun p : (ℕ × List ℕ) × ℕ × ℕ => p.2.2) := PolyRaw.snd_snd
  have hm := hd.comp PolyRaw.succ
  have hr := hi.natMul hm
  have hdue := ((hi.comp PolyRaw.succ).natMul hm).natAdd hd
  have block {a w : (ℕ × List ℕ) × ℕ × ℕ → ℕ} (h₁ : PolyRaw a) (h₂ : PolyRaw w) :
      PolyRaw (fun p : (ℕ × List ℕ) × ℕ × ℕ => slot p.1.1 p.2.2 (a p) (w p)) :=
    (hm.natAdd h₁).pair (hr.pair (hdue.pair h₂))
  exact ((PolyRaw.listMapIdx (f := fun p q => slot p.1 q.2 0 (p.1 + 1)) PolyRaw.snd
    (block (PolyRaw.const 0) hm)).append (PolyRaw.listMapIdx
      (f := fun p q => slot p.1 q.2 q.1 q.1) PolyRaw.snd (block ha ha))).pair PolyRaw.fst

private def jobs (d : ℕ) (xs : List ℕ) :
    Fin xs.length ⊕ Fin xs.length ≃ Job (make d xs) :=
  finSumFinEquiv.trans (finCongr (by simp [make]))

section Slots

variable (d : ℕ) (xs : List ℕ)

private abbrev anchor (i : Fin xs.length) := jobs d xs (.inl i)
private abbrev item (i : Fin xs.length) := jobs d xs (.inr i)

private theorem get_anchor (i : Fin xs.length) :
    (make d xs).1.get (anchor d xs i) = slot d i 0 (d + 1) := by
  simp only [List.get_eq_getElem, show (anchor d xs i).val = i.val from rfl]
  simp only [make]
  rw [List.getElem_append_left (by simp)]
  simp

private theorem get_item (i : Fin xs.length) :
    (make d xs).1.get (item d xs i) = slot d i (xs.get i) (xs.get i) := by
  simp only [List.get_eq_getElem, show (item d xs i).val = xs.length + i.val from rfl]
  simp only [make]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem budget_iff (C : Job (make d xs) → ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j => dueDate (make d xs) j < C j), weight (make d xs) j) ≤ d ↔
      ∃ A : Finset (Fin xs.length), (∑ i ∈ Aᶜ, xs.get i) ≤ d ∧
        (∀ i, C (anchor d xs i) ≤ (i.val + 1) * (d + 1) + d) ∧
        ∀ i ∈ A, C (item d xs i) ≤ (i.val + 1) * (d + 1) + d := by
  let L := fun i : Fin xs.length => (i.val + 1) * (d + 1) + d
  let bad := Finset.univ.filter fun i => L i < C (item d xs i)
  have hcost : (∑ j ∈ Finset.univ.filter (fun j => dueDate (make d xs) j < C j),
      weight (make d xs) j) =
      (∑ i, if L i < C (anchor d xs i) then d + 1 else 0) + ∑ i ∈ bad, xs.get i := by
    rw [Finset.sum_filter, ← (jobs d xs).sum_comp, Fintype.sum_sum_type]
    simp only [bad, Finset.sum_filter, dueDate, weight, get_anchor, get_item, slot, L]
  rw [hcost]
  constructor
  · intro h
    refine ⟨badᶜ, by rw [compl_compl]; omega, fun i => ?_, fun i hi => ?_⟩
    · by_contra! hi
      have hb := Finset.single_le_sum (f := fun i => if L i < C (anchor d xs i) then d + 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [ite_eq_left (show L i < C (anchor d xs i) from hi)] at hb
      omega
    · simpa [bad, L] using hi
  · rintro ⟨A, hA, h₀, h₁⟩
    have hs : bad ⊆ Aᶜ := by
      intro i hi
      exact Finset.mem_compl.mpr fun hi' => (Finset.mem_filter.mp hi).2.not_ge (h₁ i hi')
    simpa [L, fun i => not_lt.mpr (h₀ i)] using (Finset.sum_le_sum_of_subset hs).trans hA

-- Jobs meeting the windows of different slots cannot share a batch. Count the
-- time units used by one such job per slot, even if other jobs lengthen its batch.
private theorem capacity {n m d : ℕ} {B : Fin m → ℕ} {S : ℕ → ℕ} {p : Fin m → ℕ}
    (hseq : IsBatchSequence p B S) (a : Fin n → ℕ) (j : Fin n → Fin m)
    (hp : ∀ i, p (j i) = d + 1 + a i)
    (hr : ∀ i, i.val * (d + 1) ≤ S (B (j i)))
    (hd : ∀ i, completion p B S (j i) ≤ (i.val + 1) * (d + 1) + d) :
    ∑ i, a i ≤ d := by
  let b := fun i => B (j i)
  let t := fun i => S (b i)
  have finish (i) : t i + (d + 1 + a i) ≤ completion p B S (j i) := by
    rw [← hp]
    exact Nat.add_le_add_left (le_batchLength_and_exists_eq p B (j i)).1 _
  have before (i k : Fin n) (hik : i < k) : b i < b k := by
    have h := (finish i).trans (hd i)
    have h' : (i.val + 1) * (d + 1) ≤ t k :=
      (Nat.mul_le_mul_right (d + 1) hik).trans (hr k)
    have ht : t i < t k := by omega
    rcases lt_trichotomy (b i) (b k) with hlt | he | hgt
    · exact hlt
    · exact (ht.ne (congrArg S he)).elim
    · exact (ht.not_ge ((Nat.le_add_right _ _).trans (hseq (j k) (j i) hgt))).elim
  let used := fun i => Finset.Ico (t i) (t i + (d + 1 + a i))
  have disj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint used := by
    intro i hi k hk hne
    wlog hik : i < k generalizing i k
    · exact (this hk hi hne.symm (lt_of_le_of_ne (le_of_not_gt hik) hne.symm)).symm
    refine Finset.disjoint_left.mpr fun u hi hk => ?_
    exact (Finset.mem_Ico.mp hi).2.not_ge (((finish i).trans
      (hseq (j i) (j k) (before i k hik))).trans (Finset.mem_Ico.mp hk).1)
  have sub : Finset.univ.biUnion used ⊆ Finset.range (n * (d + 1) + d) := by
    intro u hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (((finish i).trans
      (hd i)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ i.isLt) _)))
  have h := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at h
  simpa [used, Finset.sum_add_distrib] using h

private theorem schedule_of_split (A : Finset (Fin xs.length))
    (hA : ∑ i ∈ A, xs.get i ≤ d) (hL : ∑ i ∈ Aᶜ, xs.get i ≤ d) :
    UnboundedParallelBatchingReleaseWeightedLateJobsFeasible (make d xs) := by
  -- Put the selected items with their anchors and the rest together in the last batch.
  let B : Job (make d xs) → ℕ := fun j =>
    Sum.elim Fin.val (fun i => if i ∈ A then i.val else xs.length) ((jobs d xs).symm j)
  have b₀ (i) : B (anchor d xs i) = i.val := by simp [B, anchor]
  have b₁ (i) : B (item d xs i) = if i ∈ A then i.val else xs.length := by simp [B, item]
  let pre := fun k : ℕ => A.filter fun i => i.val < k
  let S := fun k : ℕ => k * (d + 1) + ∑ i ∈ pre k, xs.get i
  have pre_mono : Monotone pre := fun _ _ h =>
    Finset.monotone_filter_right _ fun _ _ hi => lt_of_lt_of_le hi h
  have mono : Monotone S := fun _ _ h => Nat.add_le_add (Nat.mul_le_mul_right _ h)
    (Finset.sum_le_sum_of_subset (pre_mono h))
  have step (j) : release (make d xs) j ≤ S (B j) ∧ B j ≤ xs.length ∧
      (B j < xs.length → S (B j) + proc (make d xs) j ≤ S (B j + 1)) := by
    obtain ⟨i | i, rfl⟩ := (jobs d xs).surjective j
    · change release _ (anchor d xs i) ≤ _ ∧ B (anchor d xs i) ≤ _ ∧ _
      simp only [release, proc, get_anchor, slot, b₀, S, Nat.succ_mul]
      have h := Finset.sum_le_sum_of_subset (f := xs.get) (pre_mono (Nat.le_add_right i.val 1))
      omega
    · change release _ (item d xs i) ≤ _ ∧ B (item d xs i) ≤ _ ∧ _
      simp only [release, proc, get_item, slot, b₁]
      by_cases hi : i ∈ A
      · have mem : i ∈ pre (i.val + 1) := Finset.mem_filter.mpr ⟨hi, Nat.lt_succ_self _⟩
        have sub : pre i.val ⊆ (pre (i.val + 1)).erase i := by
          intro k hk
          exact Finset.mem_erase.mpr ⟨(show k < i from (Finset.mem_filter.mp hk).2).ne,
            pre_mono (Nat.le_succ _) hk⟩
        have h := Finset.sum_le_sum_of_subset (f := xs.get) sub
        simp only [hi, ↓reduceIte, S, Nat.succ_mul]
        rw [← Finset.add_sum_erase _ _ mem]
        omega
      · simp only [hi, ↓reduceIte, le_refl, lt_self_iff_false, false_implies, and_true]
        exact (Nat.le_add_right _ _).trans (mono i.isLt.le)
  have fit (j) (hj : B j < xs.length) : completion (proc (make d xs)) B S j ≤ S (B j + 1) := by
    obtain ⟨k, hk, hp⟩ := (le_batchLength_and_exists_eq (proc (make d xs)) B j).2
    rw [completion, ← hp, ← hk]
    exact (step k).2.2 (hk.symm ▸ hj)
  have onTime (j) (i : Fin xs.length) (hb : B j = i.val) :
      completion (proc (make d xs)) B S j ≤ (i.val + 1) * (d + 1) + d := by
    apply (fit j (hb.symm ▸ i.isLt)).trans
    rw [hb]
    exact Nat.add_le_add_left ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hA) _
  refine ⟨B, S, fun j k hjk => ?_, fun j => (step j).1, ?_⟩
  · exact (fit j (hjk.trans_le (step k).2.1)).trans (mono hjk)
  · exact (budget_iff d xs _).mpr ⟨A, hL, fun i => onTime _ i (b₀ i),
      fun i hi => onTime _ i ((b₁ i).trans (ite_eq_left hi))⟩

end Slots

private theorem schedule_iff (d : ℕ) (xs : List ℕ) (ht : xs.sum = d * 2) :
    UnboundedParallelBatchingReleaseWeightedLateJobsFeasible (make d xs) ↔
      ∃ A : Finset (Fin xs.length), ∑ i ∈ A, xs.get i = d := by
  have total (A : Finset (Fin xs.length)) :
      (∑ i ∈ A, xs.get i) + (∑ i ∈ Aᶜ, xs.get i) = d * 2 := by
    rw [Finset.sum_add_sum_compl, ← List.sum_ofFn, List.ofFn_get, ht]
  constructor
  · rintro ⟨B, S, hseq, hr, hcost⟩
    obtain ⟨A, hL, h₀, h₁⟩ := (budget_iff d xs (completion _ B S)).mp hcost
    let j := fun i => if i ∈ A then item d xs i else anchor d xs i
    have hA : ∑ i ∈ A, xs.get i ≤ d := by
      have h := capacity (d := d) hseq (fun i => if i ∈ A then xs.get i else 0) j
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at h
      apply h
      · intro i
        by_cases hi : i ∈ A <;> simp only [j, hi, ↓reduceIte, proc, get_item, get_anchor, slot]
      · intro i
        have hi := hr (j i)
        by_cases hmem : i ∈ A <;>
          simpa only [j, hmem, ↓reduceIte, release, get_item, get_anchor, slot] using hi
      · intro i
        unfold j
        split
        · exact h₁ i ‹i ∈ A›
        · exact h₀ i
    exact ⟨A, by have := total A; omega⟩
  · rintro ⟨A, hA⟩
    exact schedule_of_split d xs A hA.le (by have := total A; omega)

private theorem answer (d : ℕ) (xs : List ℕ) (ht : xs.sum = d * 2) :
    unboundedParallelBatchingReleaseWeightedLateJobsDec (bitEncode (make d xs)) = true ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  classical
  have hw : WellFormed (make d xs) := by
    intro j hj
    rcases List.mem_append.mp hj with hj | hj <;>
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj <;> simp [slot]
  have h := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange xs.length) xs.get d
  rw [← List.ofFn_eq_map, List.ofFn_get] at h
  simp [unboundedParallelBatchingReleaseWeightedLateJobsDec, hw, schedule_iff d xs ht, h]

/-- **SAT reduces to UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS WITH RELEASE DATES
(`1|p-batch;r_i|Σw_iU_i`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Brucker et al. (1998); Brucker and Knust, class bat_p. -/
public theorem satDec_polyManyOneRed_unboundedParallelBatchingReleaseWeightedLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unboundedParallelBatchingReleaseWeightedLateJobsDec := by
  obtain ⟨f, hf, he⟩ := Karp.subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP
  obtain ⟨g, hg, hg'⟩ := poly_make
  refine ⟨_, ((hf.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hg, fun x => ?_⟩
  obtain ⟨xs, hx⟩ : ∃ xs : List ℕ, Partition.reduceFromSubsetSum (f x) = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  simp only [Function.comp_apply]
  rw [he, Partition.reduceFromSubsetSum_correct, hx, Partition.reduceToSubsetSum,
    bitDecode_bitEncode, Bool.eq_iff_iff, Partition.partitionDec_bitEncode,
    Partition.feasible_iff_doubled_sublist]
  change _ ↔ unboundedParallelBatchingReleaseWeightedLateJobsDec
    (g (Karp.encodeSS (xs.map (· * 2)) xs.sum)) = true
  rw [← Karp.SSVerify.bitEncode_cons_eq_encodeSS, PolyRaw.encode_cons, ← PolyRaw.encode_pair, hg']
  exact (answer xs.sum (xs.map (· * 2)) (by simpa using List.sum_map_mul_right xs id 2)).symm

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedLateJobs
