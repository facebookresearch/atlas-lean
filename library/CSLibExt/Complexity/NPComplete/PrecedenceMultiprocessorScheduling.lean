/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceMultiprocessorSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to precedence-constrained multiprocessor scheduling

We reduce via PARTITION. Double each entry to obtain the job durations, set the deadline to
the original sum and use two machines with no precedence edges. A schedule must fill both
machines, so the jobs on the first machine witness a partition. Conversely, fold two consecutive
windows of the same length onto the two machines.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan

-- Every job goes on one of two machines. The total duration leaves no spare capacity.
private theorem sublist_of_schedule {ds : List ℕ} {D : ℕ} (htotal : ds.sum = D * 2)
    (h : PrecedenceMultiprocessorSchedulingFeasible (ds, [], 2, D)) :
    ∃ s : List ℕ, s.Sublist ds ∧ s.sum = D := by
  obtain ⟨t, _, m, _, hm, hend, _, hsep⟩ := h
  dsimp only at hm hend hsep
  -- Lay the second machine's schedule after the first, preserving separation within each.
  let serial (j : ℕ) := if m.getD j 0 = 0 then t.getD j 0 else D + t.getD j 0
  refine FlowShop.sublist_of_two_windows (r := D) (by omega) serial ?_ ?_ ?_
  · intro j hj
    have := hend j hj
    unfold serial
    split <;> omega
  · intro j hj
    have := hend j hj
    unfold serial
    split <;> omega
  · intro i hi j hj hij
    have ei := hend i hi
    have ej := hend j hj
    have mi := hm i hi
    have mj := hm j hj
    unfold serial
    by_cases he : m.getD i 0 = m.getD j 0
    · have := hsep i hi j hj hij he
      rw [he]
      split <;> omega
    · split_ifs <;> omega

-- Use the starting time to choose the window; a zero-length job at the join goes on machine 1.
private theorem schedule_of_sublist {ds s : List ℕ} {D : ℕ} (htotal : ds.sum = D * 2)
    (hs : s.Sublist ds) (hsum : s.sum = D) :
    PrecedenceMultiprocessorSchedulingFeasible (ds, [], 2, D) := by
  obtain ⟨t, ht, window, sep⟩ := FlowShop.placeSublist hs (l := 0) (r := D) (b := D)
    (d := D * 2) le_rfl (by omega) (by omega)
  let start := fun u : ℕ => if u < D then u else u - D
  let machine := fun u : ℕ => if u < D then 0 else 1
  have atJob (f : ℕ → ℕ) (j : ℕ) (hj : j < ds.length) :
      (t.map f).getD j 0 = f (t.getD j 0) := by simp [ht, hj]
  dsimp only [PrecedenceMultiprocessorSchedulingFeasible]
  refine ⟨t.map start, by simp [ht], t.map machine, by simp [ht], ?_, ?_, by simp, ?_⟩
  · intro j hj
    rw [atJob machine j hj]
    unfold machine
    split <;> decide
  · intro j hj
    rw [atJob start j hj]
    have := window j hj
    unfold start
    split <;> omega
  · intro i hi j hj hij hm
    rw [atJob machine i hi, atJob machine j hj] at hm
    rw [atJob start i hi, atJob start j hj]
    have := sep i hi j hj hij
    unfold machine at hm
    unfold start
    split_ifs at hm ⊢ <;> omega

-- The PARTITION membership map already produces the sum followed by the doubled entries.
-- The precedence payload is empty for valid framing and an incomplete frame otherwise.
private def fromPartition (x : List Bool) : List Bool :=
  let y := Partition.reduceToSubsetSum x
  delimit (field false true y) ++ (delimit (listRejectSuffix x) ++
    (delimit (bitEncode (2 : ℕ)) ++ field true false y))

private theorem poly_fromPartition : IsPolyTime fromPartition := by
  have h := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  exact polyAppend ((h.comp (polyField false true)).comp polyDelimit)
    (polyAppend (polyListRejectSuffix.comp polyDelimit)
      (polyAppend (KeyTheorems.PHCollapse.polyConst (delimit (bitEncode (2 : ℕ))))
        (h.comp (polyField true false))))

private theorem fromPartition_correct (x : List Bool) :
    Partition.partitionDec x = precedenceMultiprocessorSchedulingDec (fromPartition x) := by
  classical
  unfold Partition.partitionDec fromPartition Partition.reduceToSubsetSum listRejectSuffix
  rw [decode_list_nat]
  cases hx : undelimitBlocks x with
  | none =>
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Cslib.Complexity.Karp.noSS, Cslib.Complexity.Karp.encodeSS, field_delimit]
    rfl
  | some blocks =>
    let as := blocks.map Computability.decodeNat
    let ds := as.map (· * 2)
    have enc : Cslib.Complexity.Karp.encodeSS ds as.sum =
        delimit (bitEncode as.sum) ++ bitEncode ds := by
      change delimit (bitEncode as.sum) ++ ds.flatMap _ =
        delimit (bitEncode as.sum) ++ ((ds.map bitEncode).map delimit).flatten
      simp [List.flatMap_def, Function.comp_def, BinaryNatEncoding.bitEncode_nat]
    change decide (Partition.PartitionFeasible as) = precedenceMultiprocessorSchedulingDec
      (delimit (field false true (Cslib.Complexity.Karp.encodeSS ds as.sum)) ++
        (delimit [] ++ (delimit (bitEncode (2 : ℕ)) ++
          field true false (Cslib.Complexity.Karp.encodeSS ds as.sum))))
    simp only [enc, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
    change _ = precedenceMultiprocessorSchedulingDec
      (bitEncode ((ds, [], 2, as.sum) : PrecedenceMultiprocessorSchedulingInstance))
    have ht : ds.sum = as.sum * 2 := by simpa [ds] using List.sum_map_mul_right as id 2
    rw [precedenceMultiprocessorSchedulingDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      Partition.feasible_iff_doubled_sublist]
    exact ⟨fun ⟨_, hs, he⟩ => ⟨by simp [WellFormed], schedule_of_sublist ht hs he⟩,
      fun h => sublist_of_schedule ht h.2⟩

/-- **SAT reduces to PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), PRECEDENCE-CONSTRAINED MULTIPROCESSOR SCHEDULING; J. D. Ullman,
"NP-complete scheduling problems" (1975). -/
public theorem satDec_polyManyOneRed_precedenceMultiprocessorScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceMultiprocessorSchedulingDec :=
  (Partition.partition_npComplete.2 _ cook_levin_SAT_np_complete.1).trans
    ⟨fromPartition, poly_fromPartition, fromPartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceMultiprocessorScheduling
