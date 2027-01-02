/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitParallelTaskCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to unit-time parallel-task scheduling with a total completion time bound

Use the library reductions through SUBSET-SUM to PARTITION. For the resulting nonempty list
of `n` weights of sum `S`, append `n` zeros and add `B = S + 1` to each of the `2n` entries.
Take half the total size (rounded down) as processor capacity. At most `n` tasks can start at
zero, so a total completion time of at most `3n` forces two batches of `n` tasks, each filling
the capacity. Removing the offsets and the padding recovers a partition of the input.

The construction here is a map on lists of natural numbers, and it is polynomial-time on their
encodings because it is composed of raw polynomial-time list and arithmetic operations. The sum
field of the library map from PARTITION to SUBSET-SUM supplies the sums.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime

open EqualCardinalityPartition (EqualCardinalityPartitionFeasible)
open Finset

/-! ### Two batches of equal size and weight -/

-- Select positions, not distinct sizes: equal entries may go to different batches.
private theorem balanced_iff (w : List ℕ) (n : ℕ) (hw : w.length = 2 * n) :
    EqualCardinalityPartitionFeasible w ↔
      ∃ u : Finset (Fin w.length), u.card = n ∧ (∑ j ∈ u, w.get j) * 2 = w.sum := by
  constructor
  · rintro ⟨l, hl, hc, hs⟩
    rw [← List.map_get_finRange w] at hl
    obtain ⟨js, hjs, rfl⟩ := List.sublist_map_iff.mp hl
    have hnd := (List.nodup_finRange _).sublist hjs
    rw [List.length_map] at hc
    exact ⟨js.toFinset, by rw [List.toFinset_card_of_nodup hnd]; omega,
      by rwa [List.sum_toFinset _ hnd]⟩
  · rintro ⟨u, hu, hs⟩
    let js := (List.finRange w.length).filter (· ∈ u)
    have hjs : js.Sublist (List.finRange w.length) := List.filter_sublist
    have hnd := (List.nodup_finRange _).sublist hjs
    have he : js.toFinset = u := by ext; simp [js]
    have hsub := hjs.map w.get
    rw [List.map_get_finRange] at hsub
    refine ⟨js.map w.get, hsub, ?_, ?_⟩
    · rw [List.length_map, ← List.toFinset_card_of_nodup hnd, he, hu, hw]
    · rwa [← List.sum_toFinset _ hnd, he]

-- Every job outside the first batch costs at least one extra unit. If `n` is the limit
-- on both the first batch and the sum of all start times, no job can start after time one.
private theorem first_batch {w : List ℕ} {n : ℕ} (hw : w.length = 2 * n)
    (s : Fin w.length → ℕ) (ht : ∑ j, (s j + 1) ≤ 3 * n)
    (hc : (univ.filter fun j => s j = 0).card ≤ n) :
    let u := univ.filter fun j => s j = 0
    u.card = n ∧ ∀ j ∈ uᶜ, s j = 1 := by
  let u := univ.filter fun j => s j = 0
  change u.card ≤ n at hc
  have hpos : ∀ j ∈ uᶜ, 1 ≤ s j := by
    intro j hj
    exact Nat.pos_of_ne_zero (by simpa [u] using hj)
  have hone : (∑ _j ∈ uᶜ, (1 : ℕ)) = 2 * n - u.card := by simp [card_compl, hw]
  have hl := sum_le_sum hpos
  have hu : ∑ j ∈ uᶜ, s j ≤ n := by
    have := sum_le_sum_of_subset (f := s) (subset_univ uᶜ)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, hw, smul_eq_mul,
      mul_one] at ht
    omega
  exact ⟨by change u.card = n; omega, fun j hj =>
    ((sum_eq_sum_iff_of_le hpos).mp (by omega) j hj).symm⟩

-- Assign the two halves to start times zero and one. The capacity checks also imply
-- the individual upper bounds required for well-formedness.
private theorem schedule_of_halves {w : List ℕ} {n : ℕ} (hn : 0 < n) (hw : w.length = 2 * n)
    (hpos : ∀ a ∈ w, 0 < a) (u : Finset (Fin w.length)) (hu : u.card = n)
    (hs : (∑ j ∈ u, w.get j) * 2 = w.sum) :
    WellFormed (w.sum / 2, w, 3 * n) ∧
      UnitParallelTaskCompletionTimeFeasible (w.sum / 2, w, 3 * n) := by
  let s : Fin w.length → ℕ := fun j => if j ∈ uᶜ then 1 else 0
  have hcap (t : ℕ) : ∑ j ∈ univ.filter (fun j => s j = t), w.get j ≤ w.sum / 2 := by
    have htotal := sum_add_sum_compl u w.get
    rw [← List.sum_ofFn, List.ofFn_get] at htotal
    by_cases h : t = 0
    · have he : (univ.filter fun j => s j = t) = u := by ext; simp [s, h]
      rw [he]; omega
    · have hsub : (univ.filter fun j => s j = t) ⊆ uᶜ := by
        intro j hj
        by_contra hj'
        exact h ((mem_filter.mp hj).2.symm.trans (ite_eq_right hj'))
      exact (sum_le_sum_of_subset (f := w.get) hsub).trans (by omega)
  have fits (j : Fin w.length) : w.get j ≤ w.sum / 2 := by
    apply le_trans _ (hcap (s j))
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ j, rfl⟩)
  refine ⟨⟨?_, ?_, Nat.mul_pos (by decide) hn⟩, s, hcap, ?_⟩
  · let j : Fin w.length := ⟨0, by omega⟩
    exact (hpos _ (w.get_mem j)).trans_le (fits j)
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨hpos _ ha, fits j⟩
  · change ∑ j : Fin w.length, (s j + 1) ≤ 3 * n
    rw [sum_add_distrib]
    simp only [s, sum_boole, filter_mem_eq_inter, univ_inter, card_compl, Fintype.card_fin,
      hu, hw, Nat.cast_id, sum_const, card_univ, smul_eq_mul, mul_one]
    omega

private theorem two_batches (w : List ℕ) (n B : ℕ) (hn : 0 < n) (hw : w.length = 2 * n)
    (hB : 0 < B) (hmin : ∀ a ∈ w, B ≤ a) (hmax : w.sum / 2 < (n + 1) * B) :
    WellFormed (w.sum / 2, w, 3 * n) ∧
      UnitParallelTaskCompletionTimeFeasible (w.sum / 2, w, 3 * n) ↔
      EqualCardinalityPartitionFeasible w := by
  have total (u : Finset (Fin w.length)) :
      (∑ j ∈ u, w.get j) + (∑ j ∈ uᶜ, w.get j) = w.sum := by
    rw [sum_add_sum_compl, ← List.sum_ofFn, List.ofFn_get]
  rw [balanced_iff w n hw]
  constructor
  · rintro ⟨-, s, hcap, ht⟩
    change Fin w.length → ℕ at s
    change ∀ t, ∑ j ∈ univ.filter (fun j => s j = t), w.get j ≤ w.sum / 2 at hcap
    let u := univ.filter fun j => s j = 0
    have hzero : ∑ j ∈ u, w.get j ≤ w.sum / 2 := hcap 0
    have hc : u.card ≤ n := by
      have h : u.card * B ≤ ∑ j ∈ u, w.get j := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun j _ => hmin _ (w.get_mem j)
      by_contra! hlt
      exact hmax.not_ge ((Nat.mul_le_mul_right B hlt).trans (h.trans hzero))
    obtain ⟨he, hone⟩ := first_batch hw s ht hc
    have hrest : ∑ j ∈ uᶜ, w.get j ≤ w.sum / 2 :=
      (sum_le_sum_of_subset (fun j hj => mem_filter.mpr ⟨mem_univ j, hone j hj⟩)).trans (hcap 1)
    exact ⟨u, he, by have := total u; omega⟩
  · rintro ⟨u, hu, hs⟩
    exact schedule_of_halves hn hw (fun a ha => hB.trans_le (hmin a ha)) u hu hs

/-! ### From a nonempty PARTITION instance to the two batches -/

private def jobs (xs : List ℕ) : List ℕ :=
  (xs ++ List.replicate xs.length 0).map (fun a => xs.sum + 1 + a)

private theorem jobs_correct (xs : List ℕ) (hne : xs ≠ []) :
    WellFormed ((jobs xs).sum / 2, jobs xs, 3 * xs.length) ∧
      UnitParallelTaskCompletionTimeFeasible ((jobs xs).sum / 2, jobs xs, 3 * xs.length) ↔
      Partition.PartitionFeasible xs := by
  let B := xs.sum + 1
  have hlen : (jobs xs).length = 2 * xs.length := by simp [jobs, two_mul]
  have hsum (ys : List ℕ) : (ys.map (fun a => B + a)).sum = ys.length * B + ys.sum := by
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul]
    simp
  have ht : (jobs xs).sum = 2 * xs.length * B + xs.sum := by
    unfold jobs
    rw [hsum]
    simp [two_mul]
  have hmin : ∀ a ∈ jobs xs, B ≤ a := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact Nat.le_add_right _ _
  have hmax : (jobs xs).sum / 2 < (xs.length + 1) * B := by
    rw [ht, mul_assoc, Nat.succ_mul xs.length B]
    unfold B
    omega
  rw [two_batches _ _ B (List.length_pos_of_ne_nil hne) hlen (Nat.succ_pos _) hmin hmax]
  constructor
  · rintro ⟨ys, hys, hc, he⟩
    obtain ⟨zs, hz, rfl⟩ := List.sublist_map_iff.mp hys
    rw [List.length_map, hlen] at hc
    rw [hsum, ht, show zs.length = xs.length by omega, mul_assoc] at he
    obtain ⟨l, r, rfl, hl, hr⟩ := List.sublist_append_iff.mp hz
    obtain ⟨k, -, rfl⟩ := List.sublist_replicate_iff.mp hr
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_zero] at he
    exact ⟨l, hl, by omega⟩
  · rintro ⟨l, hl, he⟩
    let zs := l ++ List.replicate (xs.length - l.length) 0
    have hz : zs.Sublist (xs ++ List.replicate xs.length 0) :=
      hl.append ((List.replicate_sublist_replicate 0).2 (Nat.sub_le _ _))
    have hc : zs.length = xs.length := by simp [zs, Nat.add_sub_of_le hl.length_le]
    refine ⟨_, hz.map (fun a => B + a), by rw [List.length_map, hc, hlen], ?_⟩
    rw [hsum, hc, ht, mul_assoc]
    have hs : zs.sum = l.sum := by simp [zs]
    omega

/-! ### The reduction on all bit strings -/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The first output frame of PARTITION → SUBSET-SUM is the sum, even for an empty list.
@[local fun_prop]
private theorem polySum {f : List ℕ → List ℕ} (hf : PolyRaw f) : PolyRaw fun xs => (f xs).sum :=
  hf.comp ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame,
    fun xs => by simp [Partition.reduceToSubsetSum, encodeSS]⟩

@[local fun_prop]
private theorem polyJobs : PolyRaw jobs := by
  unfold jobs
  simp only [← List.map_const']
  fun_prop

private theorem polySchedule :
    PolyRaw fun xs => ((jobs xs).sum / 2, jobs xs, 3 * xs.length) := by
  fun_prop

-- Some polynomial-time map on bit strings that takes the encoding of each list to that of its
-- scheduling instance. The reduction applies it only to encodings of lists.
private noncomputable def scheduleBits : List Bool → List Bool := polySchedule.choose

private theorem scheduleBits_encode (xs : List ℕ) :
    scheduleBits (bitEncode xs) = bitEncode ((jobs xs).sum / 2, jobs xs, 3 * xs.length) :=
  polySchedule.choose_spec.2 xs

-- The Karp map always produces a canonical, nonempty PARTITION instance. In particular
-- it sends bad SUBSET-SUM strings to `[1]`, whose odd sum prevents two full batches.
private theorem from_subsetSum (x : List Bool) :
    subsetSumDec x = unitParallelTaskCompletionTimeDec
      (scheduleBits (Partition.reduceFromSubsetSum x)) := by
  obtain ⟨xs, hne, he⟩ :
      ∃ xs : List ℕ, xs ≠ [] ∧ Partition.reduceFromSubsetSum x = bitEncode xs := by
    unfold Partition.reduceFromSubsetSum
    cases SSVerify.decodeSS x with
    | none => exact ⟨[1], by simp, rfl⟩
    | some p => exact ⟨Partition.fromSubsetSum p.1 p.2, by simp [Partition.fromSubsetSum], rfl⟩
  rw [Partition.reduceFromSubsetSum_correct, he, scheduleBits_encode, Bool.eq_iff_iff,
    Partition.partitionDec_bitEncode, unitParallelTaskCompletionTimeDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, jobs_correct xs hne]

/-- **SAT reduces to UNIT-TIME PARALLEL-TASK SCHEDULING with total completion time bound
(`P|sizeⱼ, pⱼ = 1|∑ Cⱼ`).** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Drozdowski and Dell'Olmo (2000). -/
public theorem satDec_polyManyOneRed_unitParallelTaskCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitParallelTaskCompletionTimeDec :=
  (subsetSumDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨scheduleBits ∘ Partition.reduceFromSubsetSum,
      Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp polySchedule.choose_spec.1,
      from_subsetSum⟩

end MetaMathlibExt.Complexity.NPComplete.UnitParallelTaskCompletionTime
