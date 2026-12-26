/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespanDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to multipurpose parallel-machine makespan

For a PARTITION instance of total weight `D`, give each weight `w` a single operation of
duration `2 * w` eligible on either of two machines. Each machine can run for at most `D`.
Since the total duration is `2 * D`, both machines must receive exactly half the work.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation eligible opLength)
open MultipurposeParallelTwoMachinesMakespan (MultipurposeParallelTwoMachinesMakespanFeasible)
open Finset

private def job (w : ℕ) : List (ℕ × List ℕ) := [(w, [1, 2])]

private def shop (ws : List ℕ) (d : ℕ) : MPMJobShopInstance := (2, ws.map job, d)

private theorem shop_wellFormed (ws : List ℕ) (d : ℕ) : WellFormed (shop ws d) := by
  simp [WellFormed, MultiPurposeJobShopThreeJobs.MPMWellFormed, shop, job]

private theorem row_eq (ws : List ℕ) (d : ℕ) (j : Fin (shop ws d).2.1.length) :
    (shop ws d).2.1.get j = job (ws.get ⟨j.val, by simpa [shop] using j.isLt⟩) := by
  change Fin (ws.map job).length at j
  change (ws.map job)[j.val] = job (ws[j.val]'(by simpa using j.isLt))
  rw [List.getElem_map]

private theorem row_length (ws : List ℕ) (d : ℕ) (j : Fin (shop ws d).2.1.length) :
    ((shop ws d).2.1.get j).length = 1 := congrArg List.length (row_eq ws d j)

-- A job has just one operation, so its list position identifies the operation uniquely.
private def index (ws : List ℕ) (d : ℕ) : Operation (shop ws d) ≃ Fin ws.length where
  toFun t := ⟨t.1.val, by simpa [shop] using t.1.isLt⟩
  invFun j := ⟨⟨j.val, by simp [shop]⟩, ⟨0, by rw [row_length]; decide⟩⟩
  left_inv := by
    rintro ⟨j, k, hk⟩
    have hk' : k = 0 := Nat.lt_one_iff.mp (hk.trans_le (row_length ws d j).le)
    subst k
    rfl
  right_inv _ := rfl

private theorem operation_data {ws : List ℕ} {d : ℕ} (t : Operation (shop ws d)) :
    opLength _ t = ws.get (index ws d t) ∧ eligible _ t = [1, 2] := by
  have row : (shop ws d).2.1.get t.1 = job (ws.get (index ws d t)) := row_eq ws d t.1
  have entry : ∀ k : Fin ((shop ws d).2.1.get t.1).length,
      ((shop ws d).2.1.get t.1).get k = (ws.get (index ws d t), [1, 2]) := by
    rw [row]
    rintro ⟨k, hk⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    rfl
  exact ⟨congrArg Prod.fst (entry t.2), congrArg Prod.snd (entry t.2)⟩

-- For a fixed assignment, the occupied integer time slots measure the load on each machine.
-- Conversely, the prefix load on the assigned machine gives a valid start for each job.
private theorem time_iff_load {n : ℕ} (w a : Fin n → ℕ) (d : ℕ) :
    (∃ s : Fin n → ℕ, (∀ i, s i + w i ≤ d) ∧
      ∀ i j, i ≠ j → a i = a j → 0 < w i → 0 < w j →
        s i + w i ≤ s j ∨ s j + w j ≤ s i) ↔
    ∀ m, ∑ i ∈ univ.filter (fun i => a i = m), w i ≤ d := by
  constructor
  · rintro ⟨s, finish, separate⟩ m
    let group := univ.filter fun i => a i = m
    let slots (i) := Ico (s i) (s i + w i)
    have disj : (group : Set (Fin n)).PairwiseDisjoint slots := by
      intro i hi j hj hij
      apply disjoint_left.mpr
      intro t hti htj
      obtain ⟨h₁, h₂⟩ := mem_Ico.mp hti
      obtain ⟨h₃, h₄⟩ := mem_Ico.mp htj
      have same := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      rcases separate i j hij same (by omega) (by omega) <;> omega
    have contained : group.biUnion slots ⊆ range d := by
      intro t ht
      obtain ⟨i, _, hit⟩ := mem_biUnion.mp ht
      exact mem_range.mpr ((mem_Ico.mp hit).2.trans_le (finish i))
    simpa [card_biUnion disj, slots, group] using card_le_card contained
  · intro cap
    let earlier (i : Fin n) := univ.filter fun j => a j = a i ∧ j < i
    let s (i) := ∑ j ∈ earlier i, w j
    have ends (i) : s i + w i = ∑ j ∈ insert i (earlier i), w j := by
      rw [sum_insert (by simp [earlier]), add_comm]
    have fits (i) : s i + w i ≤ d := by
      rw [ends]
      apply le_trans (sum_le_sum_of_subset ?_) (cap (a i))
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
    have ordered {i j} (lt : i < j) (same : a i = a j) : s i + w i ≤ s j := by
      rw [ends]
      apply sum_le_sum_of_subset
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_filter.mpr ⟨mem_univ _, same, lt⟩
      · obtain ⟨_, eq, hki⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨mem_univ _, eq.trans same, hki.trans lt⟩
    refine ⟨s, fits, fun i j hij ha _ _ => ?_⟩
    exact (lt_or_gt_of_ne hij).imp (fun h => ordered h ha) (fun h => ordered h ha.symm)

private theorem shop_load (ws : List ℕ) (d : ℕ) :
    MultipurposeParallelTwoMachinesMakespanFeasible (shop ws d) ↔
      ∃ a : Fin ws.length → ℕ, (∀ i, a i ∈ [1, 2]) ∧
        ∀ m, ∑ i ∈ univ.filter (fun i => a i = m), ws.get i ≤ d := by
  let e := index ws d
  have duration (t) : opLength (shop ws d) t = ws.get (e t) := (operation_data t).1
  have length_at (j) : opLength (shop ws d) (e.symm j) = ws.get j := by
    rw [duration, e.apply_symm_apply]
  constructor
  · rintro ⟨a, s, ⟨ha, hs, -⟩, hd⟩
    refine ⟨a ∘ e.symm, fun j => (operation_data (e.symm j)).2 ▸ ha _,
      (time_iff_load _ _ _).mp ?_⟩
    refine ⟨s ∘ e.symm, fun i => ?_, fun i j hij same hi hj => ?_⟩
    · rw [← length_at]
      exact hd _
    · rw [← length_at] at hi hj
      rw [← length_at, ← length_at j]
      exact hs _ _ (e.symm.injective.ne hij) same hi hj
  · rintro ⟨a, ha, cap⟩
    obtain ⟨s, hd, hs⟩ := (time_iff_load _ _ _).mpr cap
    refine ⟨a ∘ e, s ∘ e, ⟨fun t => (operation_data t).2.symm ▸ ha _, ?_, ?_⟩, ?_⟩
    · intro t u hne same ht hu
      rw [duration] at ht hu
      rw [duration, duration]
      exact hs _ _ (e.injective.ne hne) same ht hu
    · intro j k k' hsucc
      have hk := k'.isLt.trans_le (row_length ws d j).le
      omega
    · intro t
      rw [duration]
      exact hd _

private theorem shop_half (ws : List ℕ) (d : ℕ) (total : ws.sum = d + d) :
    MultipurposeParallelTwoMachinesMakespanFeasible (shop ws d) ↔
      ∃ ys : List ℕ, ys.Sublist ws ∧ ys.sum = d := by
  have split := List.exists_sublist_map_sum_eq_iff (List.finRange ws.length)
    (List.nodup_finRange _) ws.get d
  simp only [List.map_get_finRange, List.mem_finRange, implies_true, true_and] at split
  rw [shop_load, split]
  have both (S : Finset (Fin ws.length)) :
      (∑ i ∈ S, ws.get i) + (∑ i ∈ Sᶜ, ws.get i) = d + d :=
    (sum_add_sum_compl S ws.get).trans ((Fin.sum_univ_getElem ws).trans total)
  constructor
  · rintro ⟨a, ha, cap⟩
    let S := univ.filter fun i => a i = 1
    have complement : Sᶜ = univ.filter fun i => a i = 2 := by
      ext i
      have h := ha i
      simp [S] at h ⊢
      omega
    have h₁ := cap 1
    have h₂ := cap 2
    have hsum := both S
    rw [complement] at hsum
    exact ⟨S, by dsimp [S] at *; omega⟩
  · rintro ⟨S, hS⟩
    let a (i : Fin ws.length) : ℕ := if i ∈ S then 1 else 2
    refine ⟨a, fun i => by by_cases h : i ∈ S <;> simp [a, h], fun m => ?_⟩
    have hsum := both S
    by_cases h₁ : m = 1
    · subst m
      simpa [a] using hS.le
    by_cases h₂ : m = 2
    · subst m
      have he : univ.filter (fun i => a i = 2) = Sᶜ := by ext i; simp [a]
      rw [he]
      omega
    · have he : univ.filter (fun i => a i = m) = ∅ := by
        ext i
        by_cases hi : i ∈ S <;> simp [a, hi, Ne.symm h₁, Ne.symm h₂]
      simp [he]

open BitstringEncoding Partition ComplexityTheory
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- Three nested frames enclose each duration: the pair, its singleton job, and the job list.
private def jobStream : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, true, true, true, true, b])
    (fun _ => delimit (bitEncode (job 0)))

private theorem jobStream_encode (ws : List ℕ) :
    jobStream (bitEncode ws) = bitEncode (ws.map job) := by
  induction ws with
  | nil => simp [jobStream, bitEncode_eq_flatMap]
  | cons w ws ih =>
    rw [bitEncode_cons, jobStream, blocks_frame, ← jobStream, ih, List.map_cons, bitEncode_cons]
    have he : bitEncode (job w) = delimit (delimit (bitEncode w) ++ bitEncode ([1, 2] : List ℕ)) :=
      List.append_nil _
    simp only [he, delimit_eq, List.flatMap_append, List.flatMap_assoc, List.append_assoc,
      List.nil_append]
    rfl

private def fromDoubled (x : List Bool) : List Bool :=
  delimit (bitEncode (2 : ℕ)) ++ (delimit (jobStream (afterFrame x)) ++ firstFrame x)

private theorem fromDoubled_encode (ws : List ℕ) (d : ℕ) :
    fromDoubled (Cslib.Complexity.Karp.encodeSS ws d) = bitEncode (shop ws d) := by
  have he : Cslib.Complexity.Karp.encodeSS ws d = delimit (bitEncode d) ++ bitEncode ws := by
    rw [bitEncode_eq_flatMap]
    rfl
  rw [he, fromDoubled, afterFrame_delimit, firstFrame_delimit, jobStream_encode]
  rfl

/-- **SAT reduces to `PMPM||C_max`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS8], and Garey and Johnson
(1978), via the case `μᵢ = {M₁, …, M_m}`; Brucker (2007), Chapter 10; Brucker and Knust, class
"Multipurpose machine problems". -/
public theorem satDec_polyManyOneRed_multipurposeParallelMachinesMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeParallelMachinesMakespanDec := by
  have poly : IsPolyTime fromDoubled :=
    polyPack (polyConst _) (polyPack (polyAfterFrame.comp (polyBlocks _ _ _)) polyFirstFrame)
  have valid := polyDecodable_list polyDecodable_nat id
    (show IsPolyTime (id : List Bool → List Bool) from ⟨Turing.idComputableInPolyTime _⟩)
  apply (partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
  refine ⟨_, polyIte valid (MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly)
    (polyConst []), fun x => ?_⟩
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have reject : multipurposeParallelMachinesMakespanDec [] = false := rfl
    simp [partitionDec, hx, reject]
  | some ws =>
    have total : (ws.map (· * 2)).sum = ws.sum + ws.sum := by
      simp [Nat.mul_two]
    rw [Bool.eq_iff_iff]
    simp only [id_eq, partitionDec, reduceToSubsetSum, Function.comp_apply, hx, Option.isSome_some,
      ite_true, fromDoubled_encode, multipurposeParallelMachinesMakespanDec, bitDecode_bitEncode,
      decide_eq_true_eq, shop_wellFormed, true_and, shop_half _ _ total,
      feasible_iff_doubled_sublist]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelMachinesMakespan
