/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD

/-!
# SAT reduces to `Pm|r_i|Cmax` for every fixed `m ≥ 2`

This module proves `satDec_polyManyOneRed_parallelFixedMachinesReleaseDatesMakespan`.

The reduction goes through binary PARTITION. For weights `a₁, …, aₙ` of sum `S`, the instance
has deadline `2S + 1`, every release date `0`, and the tasks
* `m - 2` filler tasks of length `2S + 1`,
* two tasks of length `1`,
* one task of length `4aᵢ` for every nonzero weight `aᵢ`.

The fillers must run during the whole schedule, which leaves two processors. The remaining
lengths total `2(2S + 1)`, so both processors are busy until the deadline and their loads are
equal. Each load is odd, so it holds exactly one of the unit tasks, and the weights on its
processor sum to `S / 2`. Conversely a balanced partition gives such a schedule, each
processor running its tasks back to back from time `0`. The unit tasks keep the deadline
positive also when `S = 0`.

To read loads off a schedule on two processors, add the tasks by increasing start time and put
each on a processor whose load does not exceed its start; at most one other task still runs at
that time, so such a processor exists.

On bit strings the map starts from the canonical output of `Partition.reduceToSubsetSum`
(the target `S` followed by the doubled weights): the deadline appends a low bit to `S`,
finite-state scans drop the zero entries, double the others and write one release date per
task.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespan

section Helpers

open Cslib.Complexity Cslib.Complexity.Karp PolynomialEncoding.StreamScan
open BitstringEncoding Computability MultiprocessorScheduling Partition
open DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Release dates `0` and filler tasks -/

private theorem feasible_zero_release (i : MultiprocessorSchedulingInstance) (n : ℕ) :
    ParallelFixedMachinesReleaseDatesMakespanFeasible (i, List.replicate n 0) ↔
      MultiprocessorSchedulingFeasible i := by
  constructor
  · rintro ⟨σ, hrun, -, hend⟩
    exact ⟨σ, hrun, hend⟩
  · rintro ⟨σ, hrun, hend⟩
    refine ⟨σ, hrun, fun t => ?_, hend⟩
    simp [releaseDate]

-- A task put in front adds one to the count exactly while it runs.
private theorem card_running_cons {d m m' D D' : ℕ} {ls : List ℕ} (u : ℕ)
    (s : Fin ls.length → ℕ) (t : ℕ) :
    (running (d :: ls, m, D) (Fin.cons u s) t).card =
      (if u ≤ t ∧ t < u + d then 1 else 0) + (running (ls, m', D') s t).card := by
  unfold running
  rw [Finset.card_filter, Finset.card_filter]
  simp only [MultiprocessorScheduling.Task, List.length_cons, Fin.sum_univ_succ]
  rfl

-- A task as long as the deadline occupies one processor during the whole schedule.
private theorem feasible_cons_deadline (ls : List ℕ) (k D : ℕ) :
    MultiprocessorSchedulingFeasible (D :: ls, k + 1, D) ↔
      MultiprocessorSchedulingFeasible (ls, k, D) := by
  simp only [MultiprocessorSchedulingFeasible, MultiprocessorScheduling.Task, List.length_cons,
    Fin.exists_fin_succ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    card_running_cons (m' := k) (D' := D)]
  constructor
  · rintro ⟨u, s, hrun, hu, hend⟩
    change u + D ≤ D at hu
    obtain rfl : u = 0 := by omega
    refine ⟨s, fun t => ?_, hend⟩
    have h := hrun t
    by_cases ht : t < D
    · have h' : (if 0 ≤ t ∧ t < 0 + D then 1 else 0) + (running (ls, k, D) s t).card ≤ k + 1 := h
      simp only [zero_add, Nat.zero_le, true_and, ht, ↓reduceIte] at h'
      omega
    · have hempty : running (ls, k, D) s t = ∅ := by
        refine Finset.filter_false_of_mem fun j _ => ?_
        have hj : s j + taskLength (ls, k, D) j ≤ D := hend j
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le k
  · rintro ⟨s, hrun, hend⟩
    refine ⟨0, s, fun t => ?_, le_of_eq (Nat.zero_add D), hend⟩
    have h := hrun t
    change _ ≤ k + 1
    split <;> omega

private theorem feasible_fillers (ls : List ℕ) (D : ℕ) : ∀ k : ℕ,
    MultiprocessorSchedulingFeasible (List.replicate k D ++ ls, k + 2, D) ↔
      MultiprocessorSchedulingFeasible (ls, 2, D)
  | 0 => Iff.rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, show k + 1 + 2 = k + 2 + 1 by omega,
      feasible_cons_deadline]
    exact feasible_fillers ls D k

/-! ### Two processors -/

/-- Add the tasks of `T` by increasing start time, each to a processor whose load does not
exceed its start. The tasks of `A` form one processor and those of `T \ A` the other; at every
time `t`, the number of processors with load above `t` is at most the number of tasks of `T`
still running after `t`. -/
private theorem exists_load_split {n : ℕ} (p s : Fin n → ℕ) (hp : ∀ j, 0 < p j)
    (hc : ∀ t, (Finset.univ.filter fun j => s j ≤ t ∧ t < s j + p j).card ≤ 2)
    (T : Finset (Fin n)) :
    ∃ A ⊆ T, ∀ t, (if t < ∑ j ∈ A, p j then 1 else 0) +
      (if t < ∑ j ∈ T \ A, p j then 1 else 0) ≤ (T.filter fun j => t < s j + p j).card := by
  induction T using Finset.induction_on_max_value s with
  | empty => exact ⟨∅, Finset.Subset.refl _, fun t => by simp⟩
  | insert i T hi hmax ih =>
    obtain ⟨A, hAT, h⟩ := ih
    have hiA : i ∉ A := fun hA => hi (hAT hA)
    have hcount (t : ℕ) : ((insert i T).filter fun j => t < s j + p j).card =
        (if t < s i + p i then 1 else 0) + (T.filter fun j => t < s j + p j).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert hi]
    -- When task `i` starts, at most one task of `T` is still running.
    have hlate : (T.filter fun j => s i < s j + p j).card ≤ 1 := by
      have hsub : insert i (T.filter fun j => s i < s j + p j) ⊆
          Finset.univ.filter fun j => s j ≤ s i ∧ s i < s j + p j := by
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨le_rfl, Nat.lt_add_of_pos_right (hp j)⟩
        · exact ⟨hmax j (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
      have hle := (Finset.card_le_card hsub).trans (hc (s i))
      rw [Finset.card_insert_of_notMem fun hj => hi (Finset.mem_filter.mp hj).1] at hle
      omega
    have hfree := h (s i)
    by_cases hA : ∑ j ∈ A, p j ≤ s i
    · refine ⟨insert i A, Finset.insert_subset_insert i hAT, fun t => ?_⟩
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hi, Finset.sum_insert hiA,
        hcount]
      have ht := h t
      split_ifs at ht ⊢ <;> omega
    · have hB : ∑ j ∈ T \ A, p j ≤ s i := by
        by_contra hB
        split_ifs at hfree <;> omega
      refine ⟨A, hAT.trans (Finset.subset_insert i T), fun t => ?_⟩
      rw [Finset.insert_sdiff_of_notMem _ hiA,
        Finset.sum_insert fun hj => hi (Finset.mem_sdiff.mp hj).1, hcount]
      have ht := h t
      split_ifs at ht ⊢ <;> omega

-- A schedule on two processors of positive lengths totaling `2D` splits them in half.
private theorem exists_half_of_feasible (ls : List ℕ) (D : ℕ) (hp : ∀ j, 0 < ls.get j)
    (ht : ls.sum = 2 * D) (h : MultiprocessorSchedulingFeasible (ls, 2, D)) :
    ∃ a : List ℕ, a.Sublist ls ∧ a.sum = D := by
  classical
  obtain ⟨s, hrun, hend⟩ := h
  obtain ⟨A, -, hA⟩ := exists_load_split ls.get s hp hrun Finset.univ
  have hnone : (Finset.univ.filter fun j => D < s j + ls.get j).card = 0 :=
    Finset.card_filter_eq_zero_iff.mpr fun j _ => not_lt.mpr (hend j)
  have hD := hA D
  rw [hnone] at hD
  have htot := Finset.sum_sdiff (Finset.subset_univ A) (f := ls.get)
  rw [show ∑ j, ls.get j = ls.sum from Fin.sum_univ_getElem ls] at htot
  have hh := List.exists_sublist_map_sum_eq_iff (List.finRange ls.length)
    (List.nodup_finRange _) ls.get D
  rw [← List.ofFn_eq_map, List.ofFn_get] at hh
  exact hh.mpr ⟨A, fun j _ => List.mem_finRange j, by split_ifs at hD <;> omega⟩

-- Run the tasks of the sublist back to back from time `0`, and the other tasks likewise.
private theorem exists_schedule_of_sublist {a ls : List ℕ} (h : a.Sublist ls) (D : ℕ) :
    ∃ s : Fin ls.length → ℕ, ∀ t, (running (ls, 2, D) s t).card =
      (if t < a.sum then 1 else 0) + (if t + a.sum < ls.sum then 1 else 0) := by
  induction h with
  | slnil => exact ⟨Fin.elim0, fun t => by simp [running]⟩
  | @cons a ls d h ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨Fin.cons (ls.sum - a.sum) s, fun t => ?_⟩
    rw [card_running_cons (m' := 2) (D' := D), hs, List.sum_cons]
    have := h.sum_le_sum fun _ _ => Nat.zero_le _
    split_ifs <;> omega
  | @cons_cons a ls d _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨Fin.cons a.sum s, fun t => ?_⟩
    rw [card_running_cons (m' := 2) (D' := D), hs, List.sum_cons, List.sum_cons]
    split_ifs <;> omega

private theorem feasible_of_sublist {a ls : List ℕ} (h : a.Sublist ls) (D : ℕ)
    (hp : ∀ j, 0 < ls.get j) (ha : a.sum = D) (ht : ls.sum = 2 * D) :
    MultiprocessorSchedulingFeasible (ls, 2, D) := by
  obtain ⟨s, hs⟩ := exists_schedule_of_sublist h D
  refine ⟨s, fun t => (hs t).trans_le (by split_ifs <;> simp), fun j => ?_⟩
  change s j + ls.get j ≤ D
  have hj := hp j
  by_contra hlt
  have hz := hs (s j + ls.get j - 1)
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hz
  have hmem : j ∈ running (ls, 2, D) s (s j + ls.get j - 1) := by
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
    change s j ≤ s j + ls.get j - 1 ∧ s j + ls.get j - 1 < s j + ls.get j
    omega
  rw [Finset.card_eq_zero.mp hz] at hmem
  exact Finset.notMem_empty j hmem

/-! ### The PARTITION weights -/

-- Each half holds one unit task, as its sum is odd and the other lengths are even.
private theorem odd_target_iff (zs : List ℕ) (S : ℕ) :
    (∃ a : List ℕ, a.Sublist (1 :: 1 :: zs.map (· * 2)) ∧ a.sum = 2 * S + 1) ↔
      ∃ b : List ℕ, b.Sublist zs ∧ b.sum = S := by
  have hsum (b : List ℕ) : (b.map (· * 2)).sum = 2 * b.sum := by
    rw [mul_comm]
    simpa using List.sum_map_mul_right b id 2
  have key (c : List ℕ) (hc : c.Sublist (zs.map (· * 2))) :
      ∃ b : List ℕ, b.Sublist zs ∧ c.sum = 2 * b.sum := by
    obtain ⟨b, hb, rfl⟩ := List.sublist_map_iff.mp hc
    exact ⟨b, hb, hsum b⟩
  constructor
  · rintro ⟨a, ha, hs⟩
    rcases List.sublist_cons_iff.mp ha with ha | ⟨r, rfl, hr⟩
    · rcases List.sublist_cons_iff.mp ha with ha | ⟨r, rfl, hr⟩
      · obtain ⟨b, -, he⟩ := key a ha
        omega
      · obtain ⟨b, hb, he⟩ := key r hr
        rw [List.sum_cons] at hs
        exact ⟨b, hb, by omega⟩
    · rcases List.sublist_cons_iff.mp hr with hr | ⟨r', rfl, hr'⟩
      · obtain ⟨b, hb, he⟩ := key r hr
        rw [List.sum_cons] at hs
        exact ⟨b, hb, by omega⟩
      · obtain ⟨b, -, he⟩ := key r' hr'
        rw [List.sum_cons, List.sum_cons] at hs
        omega
  · rintro ⟨b, hb, rfl⟩
    refine ⟨1 :: b.map (· * 2), List.Sublist.cons 1 (List.Sublist.cons_cons 1 (hb.map _)), ?_⟩
    rw [List.sum_cons, hsum]
    omega

private theorem sum_filter_ne_zero (xs : List ℕ) : (xs.filter (· != 0)).sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      simp [ih]
    · rw [List.filter_cons_of_pos (by simpa using hx), List.sum_cons, List.sum_cons, ih]

private theorem sublist_filter_iff (xs : List ℕ) (S : ℕ) :
    (∃ b : List ℕ, b.Sublist (xs.filter (· != 0)) ∧ b.sum = S) ↔
      ∃ b : List ℕ, b.Sublist xs ∧ b.sum = S := by
  constructor
  · rintro ⟨b, hb, he⟩
    exact ⟨b, hb.trans List.filter_sublist, he⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.filter (· != 0), hb.filter _, sum_filter_ne_zero b⟩

/-- The task lengths: fillers, the two unit tasks, and the doubled entries `zs`. -/
private def lengths (m S : ℕ) (zs : List ℕ) : List ℕ :=
  List.replicate (m - 2) (2 * S + 1) ++ 1 :: 1 :: zs.map (· * 2)

/-- The instance built from the target `S` and the nonzero doubled weights `zs`. -/
private def instanceOf (m S : ℕ) (zs : List ℕ) :
    ParallelFixedMachinesReleaseDatesMakespanInstance :=
  ((lengths m S zs, m, 2 * S + 1), List.replicate (zs.length + m) 0)

private theorem accept_iff (m : ℕ) (hm : 2 ≤ m) (as : List ℕ) :
    (WellFormed m (instanceOf m as.sum ((as.map (· * 2)).filter (· != 0))) ∧
      ParallelFixedMachinesReleaseDatesMakespanFeasible
        (instanceOf m as.sum ((as.map (· * 2)).filter (· != 0)))) ↔ PartitionFeasible as := by
  set zs := (as.map (· * 2)).filter (· != 0) with hzs
  have hpos (z : ℕ) (hz : z ∈ zs) : 0 < z := by
    rw [hzs, List.mem_filter] at hz
    have := hz.2
    simp only [bne_iff_ne, ne_eq] at this
    omega
  have hposL (l : ℕ) (hl : l ∈ 1 :: 1 :: zs.map (· * 2)) : 0 < l := by
    simp only [List.mem_cons, List.mem_map] at hl
    rcases hl with rfl | rfl | ⟨z, hz, rfl⟩
    · exact Nat.one_pos
    · exact Nat.one_pos
    · have := hpos z hz
      omega
  have hdouble : (as.map (· * 2)).sum = 2 * as.sum := by
    rw [mul_comm]
    simpa using List.sum_map_mul_right as id 2
  have htotal : (1 :: 1 :: zs.map (· * 2)).sum = 2 * (2 * as.sum + 1) := by
    have h2 : (zs.map (· * 2)).sum = 2 * zs.sum := by
      rw [mul_comm]
      simpa using List.sum_map_mul_right zs id 2
    have h3 : zs.sum = 2 * as.sum := by rw [hzs, sum_filter_ne_zero, hdouble]
    rw [List.sum_cons, List.sum_cons, h2, h3]
    ring
  have hwf : WellFormed m (instanceOf m as.sum zs) := by
    refine ⟨⟨fun l hl => ?_, show 0 < m by omega, show 0 < 2 * as.sum + 1 by omega⟩, rfl, ?_⟩
    · change l ∈ lengths m as.sum zs at hl
      rcases List.mem_append.mp hl with hl | hl
      · rw [List.eq_of_mem_replicate hl]
        omega
      · exact hposL l hl
    · change (List.replicate (zs.length + m) 0).length = (lengths m as.sum zs).length
      simp only [lengths, List.length_replicate, List.length_append, List.length_cons,
        List.length_map]
      omega
  rw [and_iff_right hwf, instanceOf, feasible_zero_release, lengths]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel, feasible_fillers, feasible_iff_doubled_sublist,
    ← sublist_filter_iff, ← hzs, ← odd_target_iff]
  have hp : ∀ j, 0 < (1 :: 1 :: zs.map (· * 2)).get j := fun j => hposL _ (List.get_mem _ j)
  constructor
  · exact exists_half_of_feasible _ _ hp htotal
  · rintro ⟨a, ha, he⟩
    exact feasible_of_sublist ha _ hp he htotal

/-! ### The map on bit strings -/

/-- Copy every frame with a nonempty payload and drop the empty frames. -/
private def dropEmpty : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun last => if last = none then [] else [false])

private theorem dropEmpty_encode (ds : List ℕ) :
    dropEmpty (bitEncode ds) = bitEncode (ds.filter (· != 0)) := by
  induction ds with
  | nil => simp [dropEmpty, bitEncode_eq_flatMap]
  | cons d ds ih =>
    rw [bitEncode_cons, BinaryNatEncoding.bitEncode_nat, dropEmpty, blocks_frame, ← dropEmpty, ih]
    by_cases hd : d = 0
    · subst hd
      simp [show encodeNat 0 = [] from rfl]
    · rw [List.filter_cons_of_pos (by simpa using hd), bitEncode_cons,
        BinaryNatEncoding.bitEncode_nat, delimit_eq]
      have hl : (encodeNat d).getLast? ≠ none := by simp [Emit3.encodeNat_eq_nil, hd]
      simp [hl]

/-- Double the number in every frame by a new low bit; meant for nonempty payloads. -/
private def doubleFrames : List Bool → List Bool :=
  blocks [true, false] (fun b => [true, b]) (fun _ => [false])

private theorem doubleFrames_encode (ds : List ℕ) (hd : ∀ d ∈ ds, d ≠ 0) :
    doubleFrames (bitEncode ds) = bitEncode (ds.map (· * 2)) := by
  induction ds with
  | nil => simp [doubleFrames, bitEncode_eq_flatMap]
  | cons d ds ih =>
    rw [bitEncode_cons, BinaryNatEncoding.bitEncode_nat, doubleFrames, blocks_frame,
      ← doubleFrames, ih fun x hx => hd x (List.mem_cons_of_mem d hx), List.map_cons,
      bitEncode_cons, BinaryNatEncoding.bitEncode_nat, mul_comm,
      Emit3.encodeNat_bit0 d (Nat.pos_of_ne_zero (hd d List.mem_cons_self)), delimit_eq]
    simp

private theorem marks_encode (ds : List ℕ) :
    marks [false] (bitEncode ds) = List.replicate ds.length false := by
  induction ds with
  | nil => simp [marks, bitEncode_eq_flatMap]
  | cons d ds ih =>
    rw [bitEncode_cons, marks, blocks_frame, ← marks, ih]
    simp [List.replicate_succ]

private theorem bitEncode_zeros (k : ℕ) :
    bitEncode (List.replicate k (0 : ℕ)) = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bitEncode_cons, ih, List.replicate_succ]
    rfl

private theorem bitEncode_replicate_append (k D : ℕ) (l : List ℕ) :
    bitEncode (List.replicate k D ++ l) =
      (List.replicate k (delimit (encodeNat D))).flatten ++ bitEncode l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, bitEncode_cons, ih, List.replicate_succ,
      List.flatten_cons, BinaryNatEncoding.bitEncode_nat, List.append_assoc]

/-- The task lengths, from the target `S` (first frame) and the doubled weights. -/
private def lengthsBits (m : ℕ) (y : List Bool) : List Bool :=
  (List.replicate (m - 2) (delimit (true :: field true false y))).flatten ++
    ([true, true, false, true, true, false] ++ doubleFrames (dropEmpty (field false true y)))

/-- The whole instance: lengths, `m`, the deadline `2S + 1`, and the release dates. -/
private def reduce (m : ℕ) (y : List Bool) : List Bool :=
  delimit (delimit (lengthsBits m y) ++ (delimit (encodeNat m) ++ true :: field true false y)) ++
    (marks [false] (dropEmpty (field false true y)) ++ List.replicate m false)

private theorem polyReplicate {f : List Bool → List Bool} (hf : IsPolyTime f) (k : ℕ) :
    IsPolyTime fun y => (List.replicate k (f y)).flatten := by
  induction k with
  | zero => exact polyConst []
  | succ k ih => exact polyAppend hf ih

private theorem polyReduce (m : ℕ) : IsPolyTime (reduce m) := by
  have hS := polyField true false
  have hX := (polyField false true).comp (polyBlocks [] (fun b => [true, b])
    (fun last => if last = none then [] else [false]))
  have hD := hX.comp (polyBlocks [true, false] (fun b => [true, b]) (fun _ => [false]))
  have hT : IsPolyTime fun y => true :: field true false y := polyAppend (polyConst [true]) hS
  have hL : IsPolyTime (lengthsBits m) :=
    polyAppend (polyReplicate (hT.comp polyDelimit) (m - 2))
      (polyAppend (polyConst [true, true, false, true, true, false]) hD)
  exact polyAppend
    ((polyAppend (hL.comp polyDelimit) (polyAppend (polyConst (delimit (encodeNat m))) hT)).comp
      polyDelimit)
    (polyAppend (hX.comp (polyBlocks [] (fun _ => []) (fun _ => [false])))
      (polyConst (List.replicate m false)))

private theorem reduce_encode (m : ℕ) (xs : List ℕ) (S : ℕ) :
    reduce m (encodeSS xs S) = bitEncode (instanceOf m S (xs.filter (· != 0))) := by
  have hy : encodeSS xs S = delimit (encodeNat S) ++ bitEncode xs := by
    rw [bitEncode_eq_flatMap]
    rfl
  have hS : field true false (encodeSS xs S) = encodeNat S := by
    rw [hy, field_delimit]
    simp
  have hX : field false true (encodeSS xs S) = bitEncode xs := by
    rw [hy, field_delimit]
    simp
  have hnz : ∀ d ∈ xs.filter (· != 0), d ≠ 0 := fun d hd => by
    simpa using (List.mem_filter.mp hd).2
  have hpair (L : List ℕ) (a b : ℕ) (R : List ℕ) :
      bitEncode (((L, a, b), R) : ParallelFixedMachinesReleaseDatesMakespanInstance) =
        delimit (delimit (bitEncode L) ++ (delimit (encodeNat a) ++ encodeNat b)) ++
          bitEncode R := rfl
  rw [instanceOf, hpair, lengths, bitEncode_replicate_append, bitEncode_cons, bitEncode_cons,
    bitEncode_zeros, Emit3.encodeNat_bit1, List.replicate_add, reduce, lengthsBits, hS, hX,
    dropEmpty_encode, doubleFrames_encode _ hnz, marks_encode]
  rfl

end Helpers

/-- **SAT reduces to MULTIPROCESSOR SCHEDULING WITH RELEASE DATES for every fixed number `m ≥ 2`
of processors (`Pm|r_i|Cmax`).** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Lenstra, Rinnooy Kan and Brucker (1977), Theorems 3(a) and
1(c), as recorded in the Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_parallelFixedMachinesReleaseDatesMakespan (m : ℕ)
    (hm : 2 ≤ m) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (parallelFixedMachinesReleaseDatesMakespanDec m)
    := by
  open Cslib.Complexity Cslib.Complexity.Karp BitstringEncoding Partition in
  refine NPHard.of_polyManyOneRed subsetSumDec_npHard
    ⟨reduce m ∘ reduceToSubsetSum ∘ reduceFromSubsetSum,
      (HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
        MembershipMachine.isPolyTime_reduceToSubsetSum).comp (polyReduce m), ?_⟩ _
    SatVerifier.Machine.satDec_mem_NP
  intro x
  classical
  obtain ⟨as, he⟩ : ∃ as : List ℕ, reduceFromSubsetSum x = bitEncode as := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  rw [reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, he]
  simp only [reduceToSubsetSum, bitDecode_bitEncode, reduce_encode]
  rw [Bool.eq_iff_iff, partitionDec_bitEncode, parallelFixedMachinesReleaseDatesMakespanDec,
    bitDecode_bitEncode, decide_eq_true_eq]
  exact (accept_iff m hm as).symm

end MetaMathlibExt.Complexity.NPComplete.ParallelFixedMachinesReleaseDatesMakespan
