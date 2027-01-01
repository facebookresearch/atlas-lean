/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange

/-!
# SAT reduces to three-processor parallel task scheduling

For PARTITION weights of sum `D`, run one task of length `D` and one of length `2a` for
each weight `a`, with deadline `D`. All tasks have size one. The first task occupies one
processor for the whole schedule, so the doubled weights must fit in two bins of capacity `D`.
Omit zero lengths, including the first task when `D = 0`.

`Partition.reduceToSubsetSum` already writes these lengths in order: the target of its
SUBSET-SUM instance is `D`. We use that map only on the canonical encodings produced by
`Partition.reduceFromSubsetSum`, which sends malformed inputs to the encoding of `[1]`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan

open Cslib.Complexity Cslib.Complexity.Karp PolynomialEncoding.StreamScan
open BitstringEncoding Computability MultiprocessorScheduling Partition
open DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)

/-! ### A full-length task leaves two processors -/

-- Attaching size one changes neither the start times nor the number of processors in use.
private theorem unit_size (ls : List ℕ) (D : ℕ) :
    ThreeProcessorParallelTaskMakespanFeasible (ls.map (fun d => (d, 1)), D) ↔
      MultiprocessorSchedulingFeasible (ls, 3, D) := by
  let e : Fin (ls.map (fun d => (d, (1 : ℕ)))).length ≃ Fin ls.length :=
    finCongr (List.length_map _)
  have he (j) : (e j).val = j.val := rfl
  apply (e.arrowCongr (Equiv.refl ℕ)).exists_congr
  intro s
  rw [and_comm]
  refine and_congr (forall_congr' fun t => ?_) (e.forall_congr fun j => ?_)
  · unfold running
    rw [Finset.sum_filter, Finset.card_filter, ← e.sum_comp]
    simp [taskLength, Equiv.arrowCongr_apply, he]
  · simp [taskLength, Equiv.arrowCongr_apply, he]

-- The count depends only on the jobs and their starts, not on the processor limit.
private theorem running_cons (k : ℕ) {d m D : ℕ} {ls : List ℕ}
    (u : ℕ) (s : Fin ls.length → ℕ) (t : ℕ) :
    (running (d :: ls, m, D) (Fin.cons u s) t).card =
      (if u ≤ t ∧ t < u + d then 1 else 0) + (running (ls, k, D) s t).card := by
  unfold running
  rw [Finset.card_filter, Finset.card_filter]
  simp only [MultiprocessorScheduling.Task, List.length_cons, Fin.sum_univ_succ]
  rfl

private theorem reserve (ls : List ℕ) (D : ℕ) :
    MultiprocessorSchedulingFeasible (D :: ls, 3, D) ↔
      MultiprocessorSchedulingFeasible (ls, 2, D) := by
  simp only [MultiprocessorSchedulingFeasible, MultiprocessorScheduling.Task, List.length_cons,
    Fin.exists_fin_succ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, running_cons 2]
  constructor
  · rintro ⟨u, s, h, hu, hs⟩
    change u + D ≤ D at hu
    have hz : u = 0 := by omega
    subst u
    refine ⟨s, fun t => ?_, hs⟩
    by_cases ht : t < D
    · specialize h t
      simp only [zero_add, Nat.zero_le, true_and, ht, ↓reduceIte] at h
      omega
    · unfold running
      rw [Finset.filter_false_of_mem fun j _ => ?_]
      · simp
      · have hj : s j + taskLength (ls, 2, D) j ≤ D := hs j
        omega
  · rintro ⟨s, h, hs⟩
    refine ⟨0, s, fun t => ?_, by simp [taskLength], hs⟩
    specialize h t
    split <;> omega

/-! ### Two equal bins, represented by a sublist and its complement -/

/-- Pack the jobs in start order. At each time `t`, the number of bins whose load exceeds `t`
is at most the number of jobs finishing after `t`. Thus when the next job starts at most one
bin can have load greater than its start time.

The order of insertion follows `CSLibExt.Complexity.NPComplete.MultiprocessorScheduling`
(`exists_coloring`); the load invariant here avoids constructing a coloring. -/
private theorem packByStart {n : ℕ} (p s : Fin n → ℕ) (hp : ∀ j, 0 < p j)
    (hc : ∀ t, (Finset.univ.filter fun j => s j ≤ t ∧ t < s j + p j).card ≤ 2)
    (T : Finset (Fin n)) :
    ∃ a b : List ℕ, (a ++ b).Perm (T.toList.map p) ∧ ∀ t : ℕ,
      (if t < a.sum then 1 else 0) + (if t < b.sum then 1 else 0) ≤
        (T.filter fun j => t < s j + p j).card := by
  induction T using Finset.induction_on_max_value s with
  | empty => exact ⟨[], [], by simp, by simp⟩
  | insert i T hi hmax ih =>
    obtain ⟨a, b, hab, h⟩ := ih
    have hperm := (hab.cons (p i)).trans ((Finset.toList_insert hi).map p).symm
    have hfree : a.sum ≤ s i ∨ b.sum ≤ s i := by
      let U := T.filter fun j => s i < s j + p j
      have hsub : insert i U ⊆ Finset.univ.filter (fun j => s j ≤ s i ∧ s i < s j + p j) := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨le_rfl, Nat.lt_add_of_pos_right (hp _)⟩
        · exact ⟨hmax j (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
      have hle := (Finset.card_le_card hsub).trans (hc _)
      rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1)] at hle
      have hbound := h (s i)
      split_ifs at hbound <;> omega
    have step (t : ℕ) : ((insert i T).filter fun j => t < s j + p j).card =
        (if t < s i + p i then 1 else 0) + (T.filter fun j => t < s j + p j).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_insert hi]
    rcases hfree with ha | hb
    · refine ⟨p i :: a, b, hperm, fun t => ?_⟩
      rw [step, List.sum_cons]
      specialize h t
      split_ifs at h ⊢ <;> omega
    · refine ⟨a, p i :: b, List.perm_middle.trans hperm, fun t => ?_⟩
      rw [step, List.sum_cons]
      specialize h t
      split_ifs at h ⊢ <;> omega

/-- A sublist specifies one processor. Run each list without gaps in reverse order, so the
number of tasks running at `t` is the number of lists with sum greater than `t`. -/
private theorem runSublist (D : ℕ) {a ls : List ℕ} (h : a.Sublist ls) :
    ∃ s : Fin ls.length → ℕ, ∀ t : ℕ, (running (ls, 2, D) s t).card =
      (if t < a.sum then 1 else 0) + (if t < ls.sum - a.sum then 1 else 0) := by
  induction h with
  | slnil => exact ⟨Fin.elim0, by simp [running, MultiprocessorScheduling.Task]⟩
  | @cons a ls d h ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨Fin.cons (ls.sum - a.sum) s, fun t => ?_⟩
    rw [running_cons 2, hs, List.sum_cons]
    have := h.sum_le_sum fun _ _ => Nat.zero_le _
    split_ifs <;> omega
  | @cons_cons a ls d h ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨Fin.cons a.sum s, fun t => ?_⟩
    rw [running_cons 2, hs, List.sum_cons, List.sum_cons]
    split_ifs <;> omega

/-- For positive job lengths totaling `2D`, a schedule on two processors by `D` is equivalent
to a packing into two full bins: some sublist sums to `D`.

Adapted from `CSLibExt.Complexity.NPComplete.MultiprocessorScheduling`
(`feasible_iff_binPackingFeasible`), proved here directly for two bins. -/
private theorem feasible_iff_binPackingFeasible (ls : List ℕ) (D : ℕ)
    (hp : ∀ j, 0 < ls.get j) (ht : ls.sum = 2 * D) :
    MultiprocessorSchedulingFeasible (ls, 2, D) ↔ ∃ a : List ℕ, a.Sublist ls ∧ a.sum = D := by
  constructor
  · rintro ⟨s, hc, hd⟩
    obtain ⟨a, b, hab, h⟩ := packByStart ls.get s hp hc Finset.univ
    have horder := (List.toFinset_toList (List.nodup_finRange ls.length)).map ls.get
    rw [List.toFinset_finRange, List.map_get_finRange] at horder
    have hperm := hab.trans horder
    obtain ⟨u, hu, hs⟩ := List.exists_perm_sublist (List.sublist_append_left a b) hperm
    refine ⟨u, hs, ?_⟩
    have hsum := hperm.sum_eq
    rw [List.sum_append] at hsum
    have hzero : (Finset.univ.filter fun j => D < s j + ls.get j).card = 0 :=
      Finset.card_filter_eq_zero_iff.mpr fun j _ => not_lt.mpr (hd j)
    specialize h D
    rw [hzero] at h
    rw [hu.sum_eq]
    split_ifs at h <;> omega
  · rintro ⟨a, h, he⟩
    obtain ⟨s, hs⟩ := runSublist D h
    rw [he, ht, show 2 * D - D = D by omega] at hs
    refine ⟨s, fun t => (hs t).trans_le (by split <;> simp), fun j => ?_⟩
    have hz := hs (max (s j) D)
    rw [ite_eq_right (not_lt.mpr (le_max_right _ _))] at hz
    unfold running at hz
    have hn := Finset.card_filter_eq_zero_iff.mp hz j (Finset.mem_univ _)
    change s j + ls.get j ≤ D
    change ¬(s j ≤ max (s j) D ∧ max (s j) D < s j + ls.get j) at hn
    specialize hp j
    omega

/-- The nonzero doubled entries have a sublist summing to the original total exactly when
the original list admits a balanced partition.

Adapted from `CSLibExt.Computability.Complexity.Karp.BinPacking` (`two_bins`), using the
sublist description of a full bin and discarding zero entries. -/
public theorem two_bins (as : List ℕ) :
    (∃ a : List ℕ, a.Sublist ((as.map (· * 2)).filter (· != 0)) ∧ a.sum = as.sum) ↔
      PartitionFeasible as := by
  rw [feasible_iff_doubled_sublist]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨a, ha.trans List.filter_sublist, he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨_, ha.filter (· != 0), by simpa using he⟩

private theorem accept_iff (as : List ℕ) :
    threeProcessorParallelTaskMakespanDec (bitEncode
      (((as.sum :: as.map (· * 2)).filter (· != 0)).map (fun d => (d, 1)), as.sum)) = true ↔
      PartitionFeasible as := by
  classical
  have hw (ls : List ℕ) : WellFormed ((ls.filter (· != 0)).map (fun d => (d, 1)), as.sum) := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact ⟨Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hd).2), by simp⟩
  rw [threeProcessorParallelTaskMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (hw _), unit_size]
  by_cases hz : as.sum = 0
  · have hnil : (as.sum :: as.map (· * 2)).filter (· != 0) = [] := by
      simpa [List.filter_eq_nil_iff, hz] using List.sum_eq_zero_iff.mp hz
    rw [hnil]
    exact iff_of_true ⟨Fin.elim0, fun _ => by simp [running, MultiprocessorScheduling.Task],
      fun j => Fin.elim0 j⟩ ⟨[], List.nil_sublist _, by simp [hz]⟩
  · rw [List.filter_cons_of_pos (p := (· != 0)) (bne_iff_ne.mpr hz), reserve,
      feasible_iff_binPackingFeasible, two_bins]
    · intro j
      exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp (List.get_mem _ j)).2)
    · simpa [mul_comm] using List.sum_map_mul_right as id 2

/-! ### Reframe the SUBSET-SUM target and entries as tasks -/

/-- Write a size-one task for each nonempty number frame. The pair framing adapts the
`itemsBits` scan in `CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap`:
a payload bit passes through two delimiters; an empty frame contributes nothing. -/
private def taskFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, b])
    (fun last => if last = none then [] else [true, false, true, true, false])

private theorem taskFrames_encode (ds : List ℕ) :
    taskFrames (bitEncode ds) = bitEncode ((ds.filter (· != 0)).map fun d => (d, (1 : ℕ))) := by
  induction ds with
  | nil => simp [taskFrames, bitEncode_eq_flatMap]
  | cons d ds ih =>
    rw [bitEncode_cons, BinaryNatEncoding.bitEncode_nat, taskFrames, blocks_frame,
      ← taskFrames, ih]
    by_cases hd : d = 0
    · subst d
      rfl
    · rw [List.filter_cons_of_pos (p := (· != 0)) (bne_iff_ne.mpr hd), List.map_cons,
        bitEncode_cons]
      have hp : (encodeNat d).getLast? ≠ none := by simp [Emit3.encodeNat_eq_nil, hd]
      rw [ite_eq_right hp, List.nil_append]
      have pair (a b : ℕ) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
      rw [pair, BinaryNatEncoding.bitEncode_nat, show bitEncode (1 : ℕ) = [true] by decide]
      simp only [delimit_eq, List.flatMap_append, List.flatMap_assoc, List.append_assoc]
      rfl

private def schedule (x : List Bool) : List Bool :=
  delimit (taskFrames x) ++ field true false x

private theorem schedule_correct (as : List ℕ) :
    partitionDec (bitEncode as) =
      threeProcessorParallelTaskMakespanDec (schedule (reduceToSubsetSum (bitEncode as))) := by
  have he (ds : List ℕ) (D : ℕ) : encodeSS ds D = bitEncode (D :: ds) := by
    rw [bitEncode_eq_flatMap, List.flatMap_cons]
    rfl
  simp only [reduceToSubsetSum, bitDecode_bitEncode, schedule, he, taskFrames_encode]
  rw [bitEncode_cons, field_delimit]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  exact Bool.eq_iff_iff.mpr ((partitionDec_bitEncode as).trans (accept_iff as).symm)

/-- **SAT reduces to THREE-PROCESSOR PARALLEL TASK SCHEDULING `P3|size_i|Cmax`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS8], with every size `1`; Du
and Leung (1989). -/
public theorem satDec_polyManyOneRed_threeProcessorParallelTaskMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeProcessorParallelTaskMakespanDec := by
  have ht : IsPolyTime schedule :=
    polyAppend ((polyBlocks _ _ _).comp polyDelimit) (polyField true false)
  refine NPHard.of_polyManyOneRed subsetSumDec_npHard
    ⟨schedule ∘ reduceToSubsetSum ∘ reduceFromSubsetSum,
      (HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
        MembershipMachine.isPolyTime_reduceToSubsetSum).comp ht, ?_⟩ _
    SatVerifier.Machine.satDec_mem_NP
  intro x
  obtain ⟨as, he⟩ : ∃ as : List ℕ, reduceFromSubsetSum x = bitEncode as := by
    unfold reduceFromSubsetSum
    split <;> exact ⟨_, rfl⟩
  rw [reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, he]
  exact schedule_correct as

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorParallelTaskMakespan
