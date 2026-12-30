/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# SAT reduces to weighted completion time with release times

The reduction goes through PARTITION. Each positive entry gives a job whose length and weight
are twice the entry. A unit-length job of weight two is released at half the total length of
the other jobs. Removing idle time gives a baseline completion cost computed with the job
lengths as weights. The extra weight on the unit job forces it to start at its release time
with no idle time before it, so the preceding jobs encode a balanced partition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

open Finset Partition
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private def packed {n : ℕ} (l key : Fin n → ℕ) (A : Finset (Fin n)) (t : Fin n) : ℕ :=
  ∑ j ∈ A.filter (fun j => key j < key t), l j

private theorem packed_schedule {n : ℕ} {l key : Fin n → ℕ}
    (hl : ∀ t, 0 < l t) (hk : Function.Injective key) :
    IsOneProcessorSchedule l (packed l key univ) := by
  have finish {s t : Fin n} (h : key s < key t) :
      packed l key univ s + l s ≤ packed l key univ t := by
    have hm : s ∉ univ.filter (fun j => key j < key s) := by simp
    rw [packed, ← add_comm, ← sum_insert hm, packed]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_filter.mpr ⟨mem_univ _, h⟩
    · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans h⟩
  constructor
  · intro s t h
    rcases lt_trichotomy (key s) (key t) with hlt | he | hgt
    · have := finish hlt
      have := hl s
      omega
    · exact hk he
    · have := finish hgt
      have := hl t
      omega
  · intro t s h
    rcases lt_trichotomy (key s) (key t) with hlt | he | hgt
    · exact finish hlt
    · exact (lt_irrefl _ (hk he ▸ h)).elim
    · have := finish hgt
      omega

private theorem packed_le {n : ℕ} {l σ : Fin n → ℕ} (hs : IsOneProcessorSchedule l σ)
    (t : Fin n) : packed l σ univ t ≤ σ t := by
  have load (A : Finset (Fin n)) (u : ℕ) (hu : ∀ j ∈ A, σ j + l j ≤ u) :
      ∑ j ∈ A, l j ≤ u := by
    induction A using Finset.induction_on_max_value σ generalizing u with
    | empty => simp
    | insert j A hnot hmax ih =>
      have hbefore (i) (hi : i ∈ A) : σ i + l i ≤ σ j :=
        hs.2 j i ((hmax i hi).lt_of_ne fun he => hnot (hs.1 he ▸ hi))
      rw [sum_insert hnot]
      have := ih (σ j) hbefore
      have := hu j (mem_insert_self _ _)
      omega
  exact load _ _ fun j hj => hs.2 t j (mem_filter.mp hj).2

private theorem packed_cost {n : ℕ} (l key : Fin n → ℕ) (hk : Function.Injective key)
    (A : Finset (Fin n)) :
    2 * (∑ t ∈ A, l t * (packed l key A t + l t)) =
      (∑ t ∈ A, l t) ^ 2 + ∑ t ∈ A, (l t) ^ 2 := by
  induction A using Finset.induction_on_max_value key with
  | empty => simp
  | insert t A hnot hmax ih =>
    have ht : packed l key (insert t A) t = ∑ j ∈ A, l j := by
      unfold packed
      rw [filter_insert]
      simp only [lt_self_iff_false, ite_false]
      rw [filter_eq_self.mpr]
      exact fun j hj => (hmax j hj).lt_of_ne fun he => hnot (hk he ▸ hj)
    have hold (j) (hj : j ∈ A) : packed l key (insert t A) j = packed l key A j := by
      unfold packed
      rw [filter_insert, ite_eq_right (not_lt_of_ge (hmax j hj))]
    rw [sum_insert hnot, sum_insert hnot, sum_insert hnot, ht,
      sum_congr rfl (fun j hj => congrArg (fun p => l j * (p + l j)) (hold j hj))]
    calc
      _ = (∑ j ∈ A, l j) ^ 2 + (∑ j ∈ A, (l j) ^ 2) +
          2 * (l t * ((∑ j ∈ A, l j) + l t)) := by rw [Nat.mul_add, ih]; ac_rfl
      _ = _ := by ring

private def lengths (xs : List ℕ) : List ℕ :=
  (xs.map (2 * ·)).filter (· != 0)

private theorem lengths_cons (x : ℕ) (xs : List ℕ) :
    lengths (x :: xs) = if x = 0 then lengths xs else 2 * x :: lengths xs := by
  rw [lengths, List.map_cons, List.filter_cons]
  by_cases hx : x = 0
  · simp [hx, lengths]
  · have h : (2 * x != 0) = true := bne_iff_ne.mpr (by omega)
    simp [h, hx, lengths]

private theorem lengths_sums (xs : List ℕ) :
    (lengths xs).sum = 2 * xs.sum ∧
      ((lengths xs).map (· ^ 2)).sum = 4 * (xs.map (· ^ 2)).sum := by
  induction xs with
  | nil => simp [lengths]
  | cons x xs ih =>
    rw [lengths_cons]
    by_cases h : x = 0
    · simpa [h] using ih
    · rw [ite_eq_right h]
      simp only [List.map_cons, List.sum_cons]
      rw [ih.1, ih.2]
      constructor <;> ring

private theorem pick_lengths (xs : List ℕ) :
    PartitionFeasible xs ↔ ∃ ys : List ℕ, ys.Sublist (lengths xs) ∧ ys.sum = xs.sum := by
  rw [feasible_iff_doubled_sublist]
  simp only [lengths, mul_comm _ 2]
  constructor
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys.filter (· != 0), hy.filter _, (List.sum_filter_bne_zero ys).trans he⟩
  · rintro ⟨ys, hy, he⟩
    exact ⟨ys, hy.trans List.filter_sublist, he⟩

private def regularJob (a : ℕ) : ℕ × ℕ × ℕ := (a, 0, a)

private def bound (s q : ℕ) : ℕ := 2 * s ^ 2 + 2 * q + 3 * s + 2

private abbrev target (xs : List ℕ) : WeightedCompletionTimeWithReleaseTimesInstance :=
  ((1, xs.sum, 2) :: (lengths xs).map regularJob, bound xs.sum (xs.map (· ^ 2)).sum)

private theorem target_wellFormed (xs : List ℕ) : WellFormed (target xs) := by
  refine ⟨?_, by unfold target bound; omega⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · change 0 < 1 ∧ 0 < 2
    decide
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have ha' : a ≠ 0 := by simpa using (List.mem_filter.mp ha).2
    exact ⟨Nat.pos_of_ne_zero ha', Nat.pos_of_ne_zero ha'⟩

private theorem target_correct (xs : List ℕ) :
    PartitionFeasible xs ↔ WeightedCompletionTimeWithReleaseTimesFeasible (target xs) := by
  let n := ((lengths xs).map regularJob).length
  let l : Fin (n + 1) → ℕ := taskLength (target xs)
  let w (t : Fin n) := l t.succ
  let s := xs.sum
  let q := (xs.map (· ^ 2)).sum
  let base := 2 * s ^ 2 + 2 * q + 2 * s + 1
  have lzero : l 0 = 1 := rfl
  have hpos (t : Fin (n + 1)) : 0 < l t :=
    ((target_wellFormed xs).1 _ (List.get_mem (target xs).1 t)).1
  have hlist : (List.finRange n).map w = lengths xs := by
    change (List.finRange n).map (Prod.fst ∘ ((lengths xs).map regularJob).get) = _
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get, List.map_map]
    exact List.map_id _
  have hsum : ∑ t, l t = 1 + 2 * s := by
    rw [Fin.sum_univ_succ, lzero, ← Fin.sum_ofFn, List.ofFn_eq_map]
    change 1 + ((List.finRange n).map w).sum = _
    rw [hlist, (lengths_sums xs).1]
  have hsq : ∑ t, (l t) ^ 2 = 1 + 4 * q := by
    rw [Fin.sum_univ_succ, lzero, ← Fin.sum_ofFn, List.ofFn_eq_map]
    change 1 + ((List.finRange n).map ((· ^ 2) ∘ w)).sum = _
    rw [← List.map_map, hlist, (lengths_sums xs).2]
  have hbase (key : Fin (n + 1) → ℕ) (hk : Function.Injective key) :
      ∑ t, l t * (packed l key univ t + l t) = base := by
    have h := packed_cost l key hk univ
    rw [hsum, hsq] at h
    have e : (1 + 2 * s) ^ 2 + (1 + 4 * q) = 2 * base := by dsimp [base]; ring
    omega
  have hcost (σ : Fin (n + 1) → ℕ) :
      (∑ t : Fin (n + 1), weight (target xs) t * (σ t + l t)) =
        2 * (σ 0 + 1) + ∑ t : Fin n, w t * (σ t.succ + w t) := by
    rw [Fin.sum_univ_succ]
    change 2 * (σ 0 + 1) + (∑ t : Fin n, weight (target xs) t.succ * (σ t.succ + w t)) = _
    congr 1
    apply sum_congr rfl
    intro t _
    have hw : weight (target xs) t.succ = w t := by
      change (((lengths xs).map regularJob).get t).2.2 =
        (((lengths xs).map regularJob).get t).1
      simp [regularJob]
    rw [hw]
  have hreleases (σ : Fin (n + 1) → ℕ) :
      (∀ t, releaseTime (target xs) t ≤ σ t) ↔ s ≤ σ 0 := by
    refine ⟨fun h => h 0, fun h => Fin.cases h (fun t => ?_)⟩
    change (((lengths xs).map regularJob).get t).2.1 ≤ σ t.succ
    simp [regularJob]
  have pick : PartitionFeasible xs ↔ ∃ A : Finset (Fin n), ∑ t ∈ A, w t = s := by
    rw [pick_lengths, ← hlist, List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _)]
    simp [s]
  rw [pick]
  change _ ↔ ∃ σ : Fin (n + 1) → ℕ, IsOneProcessorSchedule l σ ∧
    (∀ t : Fin (n + 1), releaseTime (target xs) t ≤ σ t) ∧
    (∑ t : Fin (n + 1), weight (target xs) t * (σ t + l t)) ≤ bound s q
  constructor
  · rintro ⟨A, hA⟩
    let key : Fin (n + 1) → ℕ :=
      Fin.cases (n + 1) (fun t => if t ∈ A then t.val else n + 2 + t.val)
    have hk : Function.Injective key := by
      intro a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · simp
      · simp only [key, Fin.cases_zero, Fin.cases_succ]
        have := j.isLt
        split <;> omega
      · simp only [key, Fin.cases_zero, Fin.cases_succ]
        have := i.isLt
        split <;> omega
      · simp only [key, Fin.cases_succ, Fin.succ_inj]
        have := i.isLt
        have := j.isLt
        intro h
        apply Fin.ext
        split at h <;> split at h <;> omega
    let σ := packed l key univ
    have hzero : σ 0 = s := by
      change (∑ t ∈ univ.filter (fun t => key t < key 0), l t) = s
      rw [sum_filter, Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add]
      have he (t : Fin n) : key t.succ < key 0 ↔ t ∈ A := by
        simp only [key, Fin.cases_succ, Fin.cases_zero]
        by_cases ht : t ∈ A
        · rw [ite_eq_left ht]
          exact iff_of_true (Nat.lt_succ_of_lt t.isLt) ht
        · rw [ite_eq_right ht]
          exact iff_of_false (by omega) ht
      simp_rw [he]
      rwa [sum_ite_mem, univ_inter]
    have hb := hbase key hk
    change (∑ t, l t * (σ t + l t)) = base at hb
    rw [Fin.sum_univ_succ, lzero, one_mul] at hb
    refine ⟨σ, packed_schedule hpos hk, (hreleases _).mpr hzero.ge, ?_⟩
    rw [hcost, hzero]
    rw [hzero] at hb
    change (s + 1) + (∑ t : Fin n, w t * (σ t.succ + w t)) = base at hb
    unfold bound
    dsimp only [base] at hb
    omega
  · rintro ⟨σ, hσ, hr, hc⟩
    let τ := packed l σ univ
    have hb := hbase σ hσ.1
    change (∑ t, l t * (τ t + l t)) = base at hb
    rw [Fin.sum_univ_succ, lzero, one_mul] at hb
    change (τ 0 + 1) + (∑ t : Fin n, w t * (τ t.succ + w t)) = base at hb
    have ht : τ 0 ≤ σ 0 := packed_le hσ 0
    have htail : ∑ t : Fin n, w t * (τ t.succ + w t) ≤
        ∑ t : Fin n, w t * (σ t.succ + w t) :=
      sum_le_sum fun t _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (packed_le hσ _) _)
    change (∑ t : Fin (n + 1), weight (target xs) t * (σ t + l t)) ≤ bound s q at hc
    rw [hcost] at hc
    have hr' := (hreleases σ).mp hr
    have hz : τ 0 = s := by
      unfold bound at hc
      dsimp only [base] at hb
      omega
    refine ⟨univ.filter (fun t => σ t.succ < σ 0), ?_⟩
    change (∑ t ∈ univ.filter (fun t => σ t < σ 0), l t) = s at hz
    rwa [sum_filter, Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add, ← sum_filter] at hz

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

-- `Reads.total` gives a bit string decoding to the sum, and `polyCanonical_nat` its encoding.
@[local fun_prop]
private theorem polySum : PolyRaw fun xs : List ℕ => xs.sum := by
  obtain ⟨F, hF, hFe⟩ := (Decoded.source (α := List ℕ)).total
  obtain ⟨C, hC, hCe⟩ := polyCanonical_nat
  exact ⟨_, hF.comp hC, fun xs => hCe _ _ (hFe _ xs (bitDecode_bitEncode xs))⟩

private theorem polyTarget : PolyRaw target := by
  unfold target lengths regularJob bound
  simp only [pow_two, bne, beq_eq_decide]
  fun_prop

/-- **SAT reduces to SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann (2000), MINIMUM SEQUENCING WITH RELEASE
TIMES; Lenstra, Rinnooy Kan, and Brucker (1977), Theorem 4(a). -/
public theorem satDec_polyManyOneRed_weightedCompletionTimeWithReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec weightedCompletionTimeWithReleaseTimesDec := by
  obtain ⟨g, hg, eg⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, ef⟩ := polyTarget
  have canon (x : List Bool) : ∃ xs : List ℕ, reduceFromSubsetSum x = bitEncode xs := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  refine ⟨fun x => f (reduceFromSubsetSum (g x)),
    (hg.comp HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hf, fun x => ?_⟩
  obtain ⟨xs, hx⟩ := canon (g x)
  change Cslib.CookLevin.satDec x =
    weightedCompletionTimeWithReleaseTimesDec (f (reduceFromSubsetSum (g x)))
  rw [eg, reduceFromSubsetSum_correct, hx, ef, Bool.eq_iff_iff, partitionDec_bitEncode]
  simp [weightedCompletionTimeWithReleaseTimesDec, target_wellFormed, target_correct]

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes
