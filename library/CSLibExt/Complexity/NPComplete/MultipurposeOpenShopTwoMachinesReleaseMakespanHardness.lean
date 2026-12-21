/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to two-machine multipurpose open shop with release dates via PARTITION
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan

open Finset
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)

-- Each job has a single operation, eligible on either machine and released at time zero.
private def shop (xs : List ℕ) (d : ℕ) : MultipurposeOpenShopTwoMachinesReleaseMakespanInstance :=
  ((2, [[0, 1]], xs.map (fun x => [x]), d), List.replicate xs.length 0)

/-- If jobs of total length `2d` finish by `d` on two machines with disjoint slots on each,
some sublist sums to `d`. The slot count follows `ParallelMachinesDeadlinesHardness`. -/
private theorem half_of_slots {xs : List ℕ} {d : ℕ} (total : xs.sum = d * 2)
    (t : Fin xs.length → ℕ) (m : Fin xs.length → Fin 2)
    (finish : ∀ j, t j + xs.getD j.val 0 ≤ d)
    (sep : ∀ i j, i ≠ j → m i = m j → Disjoint (Ico (t i) (t i + xs.getD i.val 0))
      (Ico (t j) (t j + xs.getD j.val 0))) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  let slots (i : Fin xs.length) := Ico (t i) (t i + xs.getD i.val 0)
  have cap (k : Fin 2) : ∑ i ∈ univ.filter (fun i => m i = k), xs.get i ≤ d := by
    let S := univ.filter fun i => m i = k
    have disj : (S : Set (Fin xs.length)).PairwiseDisjoint slots := by
      intro i hi j hj hne
      exact sep i j hne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have sub : S.biUnion slots ⊆ range d := by
      intro u hu
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp hu
      exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (finish j))
    have len (i : Fin xs.length) : (slots i).card = xs.get i := by
      unfold slots
      rw [Nat.card_Ico, Nat.add_sub_cancel_left, List.getD_eq_getElem xs 0 i.isLt]
      rfl
    simpa only [card_biUnion disj, len, card_range] using card_le_card sub
  have sum := sum_fiberwise univ m xs.get
  rw [Fin.sum_univ_two, show ∑ i, xs.get i = xs.sum from Fin.sum_univ_getElem xs, total] at sum
  have sublists := List.exists_sublist_map_sum_eq_iff (List.finRange xs.length)
    (List.nodup_finRange _) xs.get d
  rw [← List.ofFn_eq_map, List.ofFn_get] at sublists
  apply sublists.mpr
  exact ⟨univ.filter (fun i => m i = 0), fun _ _ => List.mem_finRange _, by
    have := cap 0
    have := cap 1
    omega⟩

private theorem shop_iff {xs : List ℕ} {d : ℕ} (total : xs.sum = d * 2) :
    (WellFormed (shop xs d) ∧ MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible (shop xs d)) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = d := by
  have wf : WellFormed (shop xs d) := by
    simp [WellFormed, MultipurposeOpenShopMakespan.WellFormed, StagesWellFormed, shop]
  have p : processingTime (shop xs d).1 = fun j _ => xs.getD j.val 0 := by
    funext j s
    have hj : j.val < xs.length := by simpa [shop] using j.isLt
    have hs : s.val = 0 := by have : s.val < 1 := s.isLt; omega
    change ((xs.map fun x => [x]).get ⟨j.val, j.isLt⟩).getD s.val 0 = xs.getD j.val 0
    rw [List.get_eq_getElem, List.getElem_map, hs, List.getD_cons_zero,
      List.getD_eq_getElem xs 0 hj]
  rw [and_iff_right wf, MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible, p]
  dsimp only [shop, Job, Stage]
  rw [List.length_map]
  constructor
  · rintro ⟨σ, a, ⟨-, -, sep⟩, -, finish⟩
    refine half_of_slots total (fun j => σ j 0) (fun j => a j 0) (fun j => ?_) ?_
    · exact (Finset.sup_le_iff.mp (finish j)) 0 (mem_univ _)
    · exact fun i j h => sep i 0 j 0 (fun e => h (congrArg Prod.fst e))
  · rintro ⟨ys, hys, hd⟩
    -- Run the two halves in consecutive windows, then slide the second onto machine one.
    obtain ⟨t, -, win, sep⟩ := FlowShop.placeSublist hys (l := 0) (b := d) (r := d)
      (d := d + d) le_rfl (by omega) (by omega)
    let m (j : Fin xs.length) : Fin 2 := if t.getD j.val 0 < d then 0 else 1
    let start (j : Fin xs.length) := t.getD j.val 0 - if m j = 0 then 0 else d
    have shift (j : Fin xs.length) : start j + (if m j = 0 then 0 else d) = t.getD j.val 0 := by
      unfold start m
      split_ifs <;> omega
    have unique (s s' : Fin 1) : s = s' := Subsingleton.elim _ _
    refine ⟨fun j _ => start j, fun j _ => m j, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j s
      exact (show ∀ k : Fin 2, ∀ s : Fin 1, k.val ∈ [[0, 1]].get s by decide) (m j) s
    · exact fun _ s s' h => (h (unique s s')).elim
    · intro i s j s' hne he
      have hij : i ≠ j := fun e => hne (Prod.ext e (unique _ _))
      have order := (lt_or_gt_of_ne hij).elim (sep i i.isLt j j.isLt)
        (fun h => (sep j j.isLt i i.isLt h).symm)
      dsimp only at he ⊢
      have hi := shift i
      rw [he] at hi
      have hj := shift j
      apply disjoint_left.mpr
      intro u hu hv
      obtain ⟨_, _⟩ := mem_Ico.mp hu
      obtain ⟨_, _⟩ := mem_Ico.mp hv
      omega
    · intro j s
      rw [List.getD_replicate _ j.isLt]
      exact Nat.zero_le _
    · intro j
      apply Finset.sup_le
      intro s _
      have := win j j.isLt
      simp only [start, m]
      split_ifs <;> omega

open BitstringEncoding ComplexityTheory Partition
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop FrameMap
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open Cslib.Complexity.Karp (encodeSS)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

/-- Reframe each length as a singleton list and emit one zero per length for the releases.
The two scans follow the encoding approach of `TwoProcessorFlowShopBoundedBufferHardness`. -/
private def reframe (y : List Bool) : List Bool :=
  let xs := afterFrame y
  let jobs := frameMap (fun (_ : Unit) b => ((), [true, b])) (fun _ => [false]) () xs
  delimit (delimit (bitEncode (2 : ℕ)) ++ (delimit (bitEncode ([[0, 1]] : List (List ℕ))) ++
    (delimit jobs ++ firstFrame y))) ++ marks [false] xs

private theorem polyReframe : IsPolyTime reframe := by
  exact polyPack (polyPack (polyConst _) (polyPack (polyConst _)
    (polyPack (polyAfterFrame.comp (polyFrameMap _ _ _)) polyFirstFrame)))
    (polyAfterFrame.comp (polyBlocks _ _ _))

private theorem reframe_encode (xs : List ℕ) (d : ℕ) :
    reframe (encodeSS xs d) = bitEncode (shop xs d) := by
  have jobs : frameMap (fun (_ : Unit) b => ((), [true, b])) (fun _ => [false]) ()
      (bitEncode xs) = bitEncode (xs.map fun x => [x]) := by
    have inner (p : List Bool) : scan (fun (_ : Unit) b => ((), [true, b]))
        (fun _ => [false]) () p = delimit p := by
      induction p with
      | nil => rfl
      | cons b p ih => simp [scan, delimit, ih]
    change frameMap _ _ _ ((xs.map bitEncode).map delimit).flatten =
      (((xs.map fun x => [x]).map bitEncode).map delimit).flatten
    rw [frameMap_frames]
    simp only [List.map_map, Function.comp_def, inner, bitEncode_cons,
      show bitEncode ([] : List ℕ) = [] from rfl, List.append_nil]
  have releases : marks [false] (bitEncode xs) = bitEncode (List.replicate xs.length (0 : ℕ)) := by
    change marks _ ((xs.map bitEncode).map delimit).flatten =
      (((List.replicate xs.length (0 : ℕ)).map bitEncode).map delimit).flatten
    rw [marks_frames, List.length_map, List.map_replicate, List.map_replicate]
    rfl
  rw [← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS, bitEncode_cons]
  simp only [reframe, firstFrame_delimit, afterFrame_delimit, jobs, releases]
  rfl

/-- **SAT reduces to `OMPM2|r_i|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification; Lawler, Lenstra, and
Rinnooy Kan (1981; erratum 1982). -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesReleaseMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopTwoMachinesReleaseMakespanDec := by
  refine (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans ?_
  -- The PARTITION machine gives doubled lengths and the original sum as deadline.
  -- Reject malformed inputs separately: an empty list of jobs would be feasible.
  have valid := polyDecodable_list polyDecodable_nat (fun x => x) (polyDecode polyEncode)
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyReframe)
    (polyConst []), fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, hx, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some xs =>
    have total : (xs.map (· * 2)).sum = xs.sum * 2 := by
      simpa using List.sum_map_mul_right xs id 2
    rw [Bool.eq_iff_iff]
    simp only [partitionDec, hx, Option.isSome_some, ite_true, Function.comp_apply,
      reduceToSubsetSum, reframe_encode, multipurposeOpenShopTwoMachinesReleaseMakespanDec,
      bitDecode_bitEncode, decide_eq_true_eq, shop_iff total, feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan
