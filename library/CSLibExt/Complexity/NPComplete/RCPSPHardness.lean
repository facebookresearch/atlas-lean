/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RCPSPDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to resource-constrained project scheduling

Use the reduction from SAT to PARTITION, then pack the doubled weights into two time slots.
Each job lasts one unit, there are no precedences, and the capacity is the sum of the original
weights. The total demand equals twice the capacity, so every feasible schedule must fill
both slots exactly.

The PARTITION to SUBSET-SUM machine already computes the capacity and doubled demands. A scan
inserts the unit durations. We check decodability on the original input, since the SUBSET-SUM
fallback for malformed input has no items and would give a feasible empty schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RCPSP

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def twoSlots (w : List ℕ) (c : ℕ) : RCPSPInstance :=
  (w.map (Prod.mk 1), [], c, 2)

-- Use job indices throughout the split, so equal weights need not be scheduled together.
private theorem feasible_twoSlots (w : List ℕ) (c : ℕ) (htotal : w.sum = c * 2) :
    RCPSPFeasible (twoSlots w c) ↔ ∃ s : List ℕ, s.Sublist w ∧ s.sum = c := by
  let jobs := w.map (Prod.mk 1)
  let indices := List.range jobs.length
  let demand := fun j => (jobs.getD j (0, 0)).2
  have duration (j : ℕ) (hj : j < jobs.length) : (jobs.getD j (0, 0)).1 = 1 := by
    rw [List.getD_eq_getElem _ _ hj]
    simp [jobs]
  have weights : indices.map demand = w := by
    apply List.ext_getElem (by simp [indices, jobs])
    intro j _ hj
    rw [List.getElem_map, List.getElem_range]
    unfold demand
    rw [List.getD_eq_getElem _ _ (show j < jobs.length by simpa [jobs] using hj)]
    simp [jobs]
  have splitSum {a b : List ℕ} (hp : indices.Perm (a ++ b)) :
      (a.map demand).sum + (b.map demand).sum = c * 2 := by
    rw [← List.sum_append, ← List.map_append, ← (hp.map demand).sum_eq, weights, htotal]
  change RCPSPFeasible (jobs, [], c, 2) ↔ _
  dsimp only [RCPSPFeasible]
  constructor
  · rintro ⟨start, -, hdeadline, -, hcap⟩
    let early := fun j => decide (start.getD j 0 = 0)
    have bound (t : ℕ) (ht : t < 2) (p : ℕ → Bool)
        (h : ∀ j < jobs.length, p j → start.getD j 0 = t) :
        ((indices.filter p).map demand).sum ≤ c := by
      apply le_of_not_gt
      intro hover
      refine hcap t ht ⟨indices.filter p, List.nodup_range.filter _, ?_, hover⟩
      intro j hj
      obtain ⟨hj, hp⟩ := List.mem_filter.mp hj
      have hj' := List.mem_range.mp hj
      refine ⟨hj', (h j hj' hp).le, ?_⟩
      rw [h j hj' hp, duration j hj']
      exact Nat.lt_succ_self _
    have h₀ := bound 0 (by decide) early fun _ _ hp => of_decide_eq_true hp
    have h₁ := bound 1 (by decide) (fun j => !early j) fun j hj hp => by
      have hd := hdeadline j hj
      rw [duration j hj] at hd
      have hne : start.getD j 0 ≠ 0 := by simpa [early] using hp
      omega
    have hs := splitSum (List.filter_append_perm early indices).symm
    refine ⟨(indices.filter early).map demand, ?_, by omega⟩
    exact weights ▸ List.filter_sublist.map demand
  · rintro ⟨s, hs, he⟩
    rw [← weights] at hs
    obtain ⟨a, ha, rfl⟩ := List.sublist_map_iff.mp hs
    obtain ⟨b, hp⟩ := ha.exists_perm_append
    have hb : (b.map demand).sum = c := by have := splitSum hp; omega
    let slot := fun j => if j ∈ a then 0 else 1
    let start := indices.map slot
    have starts (j : ℕ) (hj : j < jobs.length) : start.getD j 0 = slot j := by
      rw [List.getD_eq_getElem _ _ (by simpa [start, indices] using hj), List.getElem_map,
        List.getElem_range]
    refine ⟨start, by simp [start, indices], ?_, by simp, ?_⟩
    · intro j hj
      rw [starts j hj, duration j hj]
      unfold slot
      split <;> decide
    · rintro t _ ⟨active, hn, hactive, hover⟩
      let side := if t = 0 then a else b
      have hside : (side.map demand).sum = c := by unfold side; split <;> assumption
      have hsub : active ⊆ side := by
        intro j hj
        obtain ⟨hidx, hlo, hhi⟩ := hactive j hj
        rw [starts j hidx] at hlo hhi
        rw [duration j hidx] at hhi
        have htime : t = slot j := by omega
        have hj' := hp.mem_iff.mp (List.mem_range.mpr hidx)
        rw [List.mem_append] at hj'
        by_cases hja : j ∈ a
        · simp [side, htime, slot, hja]
        · simpa [side, htime, slot, hja] using hj'.resolve_left hja
      obtain ⟨l, hperm, hle⟩ := List.subperm_iff.mp (hn.subperm hsub)
      have hsum := (hle.map demand).sum_le_sum fun _ _ => Nat.zero_le _
      rw [(hperm.map demand).sum_eq, hside] at hsum
      exact (not_lt_of_ge hsum) hover

-- Insert the framed encoding of duration one at the start of each demand payload, inside
-- the outer frame for the job. The demand itself keeps its original bit order.
private def unitJobFrames : List Bool → List Bool :=
  blocks ((delimit (bitEncode (1 : ℕ))).flatMap fun b => [true, b])
    (fun b => [true, b]) (fun _ => [false])

private theorem unitJobFrames_eq (w : List ℕ) :
    unitJobFrames (w.flatMap fun a => delimit (Computability.encodeNat a)) =
      bitEncode (w.map (Prod.mk (1 : ℕ))) := by
  induction w with
  | nil => exact blocks_nil _ _ _
  | cons a w ih =>
    unfold unitJobFrames at *
    rw [List.flatMap_cons, blocks_frame, ih]
    change _ = delimit (delimit (bitEncode (1 : ℕ)) ++ bitEncode a) ++
      bitEncode (w.map (Prod.mk (1 : ℕ)))
    rw [Cslib.Complexity.DenseSAT.Converter.delimit_eq (_ ++ _), List.flatMap_append,
      BinaryNatEncoding.bitEncode_nat a]

private def partitionToRCPSP (x : List Bool) : List Bool :=
  if (bitDecode (α := List ℕ) x).isSome then
    let y := Partition.reduceToSubsetSum x
    delimit (unitJobFrames (field false true y)) ++
      (delimit [] ++ (delimit (field true false y) ++ bitEncode (2 : ℕ)))
  else []

private theorem poly_partitionToRCPSP : IsPolyTime partitionToRCPSP := by
  have hy := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have hj : IsPolyTime unitJobFrames := polyBlocks _ _ _
  exact polyIte (polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime bitEncode⟩)
    (polyPack ((hy.comp (polyField false true)).comp hj)
      (polyPack (polyConst []) (polyPack (hy.comp (polyField true false))
        (polyConst (bitEncode (2 : ℕ)))))) (polyConst [])

private theorem partitionToRCPSP_correct (x : List Bool) :
    Partition.partitionDec x = rcpspDec (partitionToRCPSP x) := by
  classical
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    rw [Partition.partitionDec, partitionToRCPSP, hx]
    rfl
  | some as =>
    let w := as.map (· * 2)
    have hsum : w.sum = as.sum * 2 := by simpa using List.sum_map_mul_right as id 2
    have henc : partitionToRCPSP x = bitEncode (twoSlots w as.sum) := by
      simp only [partitionToRCPSP, hx, Option.isSome_some, ↓reduceIte, Partition.reduceToSubsetSum,
        Cslib.Complexity.Karp.encodeSS, field_delimit, Bool.false_eq_true, List.nil_append,
        List.append_nil, unitJobFrames_eq]
      rfl
    have hwf : WellFormed (twoSlots w as.sum) := by simp [WellFormed, twoSlots]
    rw [henc, Partition.partitionDec, hx, rcpspDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, and_iff_right hwf,
      feasible_twoSlots w _ hsum, Partition.feasible_iff_doubled_sublist]

/-- **SAT reduces to RESOURCE-CONSTRAINED PROJECT SCHEDULING.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), BIN PACKING; J. Blazewicz, J. K. Lenstra, and A. H. G. Rinnooy Kan,
"Scheduling subject to resource constraints: classification and complexity", Discrete Applied
Mathematics 5 (1983), 11-24 (classification). -/
public theorem satDec_polyManyOneRed_rcpsp :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec rcpspDec :=
  (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨partitionToRCPSP, poly_partitionToRCPSP, partitionToRCPSP_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RCPSP
