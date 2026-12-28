/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneralizedAssignmentDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to GENERALIZED ASSIGNMENT

`satDec_polyManyOneRed_generalizedAssignment` factors through PARTITION. Each job
charges its doubled weight to either machine zero's capacity or the cost budget.
Both limits equal the original total, so a feasible assignment exhausts both.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment

section Helpers

open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop FrameMap
open Cslib.Complexity.Karp (encodeSS)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def jobs (w : List ℕ) (t : ℕ) : GeneralizedAssignmentInstance :=
  (w.map (fun a => [a, 0]), w.map (fun a => [0, a]), [t, 0], t)

private theorem entry (w : List ℕ) (f : ℕ → List ℕ) {j : ℕ} (hj : j < w.length) :
    (w.map f).getD j [] = f (w.getD j 0) := by
  simp [List.getD, List.getElem?_eq_getElem hj]

private theorem jobs_iff (w : List ℕ) (t : ℕ) (ht : w.sum = t * 2) :
    (∃ s : List ℕ, s.Sublist w ∧ s.sum = t) ↔
      WellFormed (jobs w t) ∧ GeneralizedAssignmentFeasible (jobs w t) := by
  have wf : WellFormed (jobs w t) := by simp [WellFormed, jobs]
  let v := fun j => w.getD j 0
  let J := range w.length
  have total : ∑ j ∈ J, v j = t * 2 := by
    rw [← ht]
    simpa only [J, v, List.toFinset_range, Cslib.Complexity.Karp.EmitClique.map_getD_range]
      using List.sum_toFinset v (List.nodup_range (n := w.length))
  have sub := List.exists_sublist_map_sum_eq_iff (List.range w.length) List.nodup_range
    (fun j => w.getD j 0) t
  rw [Cslib.Complexity.Karp.EmitClique.map_getD_range] at sub
  rw [and_iff_right wf]
  simp only [GeneralizedAssignmentFeasible, jobs, List.length_map, List.length_cons,
    List.length_nil]
  constructor
  · intro h
    obtain ⟨S, hS, he⟩ := sub.mp h
    have hs : S ⊆ J := fun j hj => mem_range.mpr (List.mem_range.mp (hS j hj))
    have hf : J.filter (· ∈ S) = S := by
      ext j
      exact mem_filter.trans (and_iff_right_of_imp fun h => hs h)
    let a : ℕ → ℕ := fun j => if j ∈ S then 0 else 1
    have ha (j : ℕ) (hj : j < w.length) : ((List.range w.length).map a).getD j 0 = a j := by
      simp [List.getD, hj]
    refine ⟨(List.range w.length).map a, by simp, fun j hj => ?_, fun m hm => ?_, ?_⟩
    · rw [ha j hj]
      unfold a
      split <;> decide
    · have hm' : m = 0 ∨ m = 1 := by omega
      rcases hm' with rfl | rfl
      · apply le_of_eq
        change _ = t
        rw [← he, ← hf, sum_filter]
        apply sum_congr rfl
        intro j hj
        rw [ha j (mem_range.mp hj), entry w _ (mem_range.mp hj)]
        by_cases h : j ∈ S <;> simp [a, h]
      · apply le_of_eq
        change _ = 0
        apply sum_eq_zero
        intro j hj
        rw [entry w _ (mem_range.mp hj)]
        simp
    · have hcost : ∑ j ∈ J, (if j ∈ S then 0 else v j) ≤ t := by
        have hsum := sum_filter_add_sum_filter_not J (· ∈ S) v
        rw [hf, sum_filter, total] at hsum
        change ∑ j ∈ S, v j = t at he
        simp only [ite_not] at hsum
        omega
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hcost
      intro j hj
      rw [ha j (mem_range.mp hj), entry w _ (mem_range.mp hj)]
      by_cases h : j ∈ S <;> simp [a, h, v]
  · rintro ⟨a, _, ha, hr, hc⟩
    let S := J.filter fun j => a.getD j 0 = 0
    refine sub.mpr ⟨S, fun j hj => List.mem_range.mpr (mem_range.mp (mem_filter.mp hj).1), ?_⟩
    change ∑ j ∈ S, v j = t
    unfold S
    rw [sum_filter]
    specialize hr 0 (by decide)
    change _ ≤ t at hr
    have eq (j : ℕ) (hj : j ∈ J) :
        (if a.getD j 0 = 0 then ((w.map fun x => [x, 0]).getD j []).getD 0 0 else 0) =
          if a.getD j 0 = 0 then v j else 0 := by
      rw [entry w _ (mem_range.mp hj)]
      rfl
    rw [sum_congr (s₂ := J) rfl eq] at hr
    have add : (∑ j ∈ J, if a.getD j 0 = 0 then v j else 0) +
        (∑ j ∈ J, ((w.map fun x => [0, x]).getD j []).getD (a.getD j 0) 0) = t * 2 := by
      rw [← sum_add_distrib, ← total]
      apply sum_congr rfl
      intro j hj
      rw [entry w _ (mem_range.mp hj)]
      have hb := ha j (mem_range.mp hj)
      have : a.getD j 0 = 0 ∨ a.getD j 0 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> simp [v]
    unfold J at *
    omega

-- The state records whether a leading zero is still due. The final output
-- also handles the empty payload, which represents the number zero.
private def step (leading b : Bool) : Bool × List Bool :=
  (false, (if leading then [false] else []) ++ [true, b])

private def finish (cost leading : Bool) : List Bool :=
  (if leading then [false] else []) ++ (if cost then [false] else [false, false])

private theorem scan_row (cost leading : Bool) (p : List Bool) :
    scan step (finish cost) leading p =
      (if leading then [false] else []) ++
        (delimit p ++ if cost then [] else [false]) := by
  induction p generalizing leading with
  | nil => cases cost <;> cases leading <;> rfl
  | cons b p ih =>
    rw [scan]
    simp only [step, ih, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
    rfl

private def row (cost : Bool) (a : ℕ) : List ℕ := if cost then [0, a] else [a, 0]

private theorem rows_eq (cost : Bool) (w : List ℕ) :
    frameMap step (finish cost) cost (w.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (w.map (row cost)) := by
  have h : (w.flatMap fun a => delimit (encodeNat a)) =
      ((w.map encodeNat).map delimit).flatten := by
    simp only [List.flatMap_def, List.map_map, Function.comp_def]
  rw [h, frameMap_frames]
  change _ = (((w.map (row cost)).map bitEncode).map delimit).flatten
  simp only [List.map_map, Function.comp_def, scan_row]
  cases cost <;> simp [row, bitEncode, BitstringEncoding.toEncoding, encodingNatBool,
    encodeNat, delimit] <;> rfl

private def output (x : List Bool) : List Bool :=
  delimit (frameMap step (finish false) false (afterFrame x)) ++
    (delimit (frameMap step (finish true) true (afterFrame x)) ++
      (delimit (delimit (firstFrame x) ++ [false]) ++ firstFrame x))

private theorem output_eq (w : List ℕ) (t : ℕ) :
    output (encodeSS w t) = bitEncode (jobs w t) := by
  simp only [output, encodeSS, firstFrame_delimit, afterFrame_delimit, rows_eq]
  rfl

private def reduce (x : List Bool) : List Bool :=
  if (bitDecode (α := List ℕ) x).isSome then output (Partition.reduceToSubsetSum x) else []

private theorem poly_reduce : IsPolyTime reduce := by
  have hp : IsPolyTime output :=
    polyPack (polyAfterFrame.comp (polyFrameMap step (finish false) false))
      (polyPack (polyAfterFrame.comp (polyFrameMap step (finish true) true))
        (polyPack (polyPack polyFirstFrame (polyConst [false])) polyFirstFrame))
  exact polyIte (polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime _⟩)
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp hp) (polyConst [])

private theorem correct (x : List Bool) :
    Partition.partitionDec x = generalizedAssignmentDec (reduce x) := by
  classical
  unfold Partition.partitionDec reduce Partition.reduceToSubsetSum
  cases h : bitDecode (α := List ℕ) x with
  | none => rfl
  | some w =>
    have ht : (w.map (· * 2)).sum = w.sum * 2 := by
      simpa using List.sum_map_mul_right w id 2
    rw [Bool.eq_iff_iff]
    simp only [Option.isSome_some, ↓reduceIte, output_eq, generalizedAssignmentDec,
      bitDecode_bitEncode, decide_eq_true_eq]
    exact (Partition.feasible_iff_doubled_sublist w).trans (jobs_iff _ _ ht)

end Helpers

-- Source credit in the frozen statement (not read; unverified)

/-- **SAT reduces to GENERALIZED ASSIGNMENT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), GENERALIZED ASSIGNMENT PROBLEM. -/
public theorem satDec_polyManyOneRed_generalizedAssignment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec generalizedAssignmentDec
    := by
  exact Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
    ⟨reduce, poly_reduce, correct⟩ _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.GeneralizedAssignment
