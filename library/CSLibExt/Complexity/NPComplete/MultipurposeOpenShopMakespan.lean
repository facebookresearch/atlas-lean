/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionHardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to multipurpose open-shop makespan

`satDec_polyManyOneRed_multipurposeOpenShopMakespan` uses a single stage with two machines.
A PARTITION instance supplies jobs with doubled durations and a makespan bound equal to
the sum of the original durations.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

section Helpers

private abbrev shop (ps : List ℕ) (bound : ℕ) : MultipurposeOpenShopMakespanInstance :=
  (2, [[0, 1]], ps.map (fun p => [p]), bound)

private theorem shop_wellFormed (ps : List ℕ) (bound : ℕ) :
    WellFormed (shop ps bound) := by
  refine ⟨by simp [StagesWellFormed], by simp, ?_⟩
  rintro _ hj
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
  rfl

-- On each machine the cardinality of the occupied time slots is its total load.
private theorem load_le_bound {n bound : ℕ} {p start : Fin n → ℕ} (jobs : Finset (Fin n))
    (hend : ∀ j, start j + p j ≤ bound)
    (hsep : (jobs : Set (Fin n)).PairwiseDisjoint (fun j => Ico (start j) (start j + p j))) :
    ∑ j ∈ jobs, p j ≤ bound := by
  have cover : jobs.biUnion (fun j => Ico (start j) (start j + p j)) ⊆ range bound := by
    intro t ht
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp ht
    exact mem_range.mpr ((mem_Ico.mp hj).2.trans_le (hend j))
  simpa only [card_biUnion hsep, Nat.card_Ico, Nat.add_sub_cancel_left, card_range]
    using card_le_card cover

private theorem shop_feasible_iff_loads (ps : List ℕ) (bound : ℕ) :
    MultipurposeOpenShopMakespanFeasible (shop ps bound) ↔
      ∃ machine : Job (shop ps bound) → Fin 2, ∀ k,
        (∑ j ∈ univ.filter (fun j => machine j = k),
          processingTime (shop ps bound) j (0 : Fin 1)) ≤ bound := by
  let p : Job (shop ps bound) → ℕ := fun j => processingTime (shop ps bound) j (0 : Fin 1)
  have uniqueStage (s : Stage (shop ps bound)) : s = (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) _ _
  constructor
  · rintro ⟨σ, a, hs, hb⟩
    refine ⟨fun j => a j (0 : Fin 1), ?_⟩
    intro k
    refine load_le_bound (p := p) (start := fun j => σ j (0 : Fin 1)) _ ?_ ?_
    · intro j
      exact (le_sup (f := fun s => σ j s + processingTime (shop ps bound) j s)
        (mem_univ (0 : Fin 1))).trans (hb j)
    · intro i hi j hj hij
      exact hs.2.2 i (0 : Fin 1) j (0 : Fin 1) (fun h => hij (congrArg Prod.fst h))
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · rintro ⟨machine, hload⟩
    let earlier (j : Job (shop ps bound)) :=
      univ.filter (fun i => machine i = machine j ∧ i < j)
    let start (j : Job (shop ps bound)) := ∑ i ∈ earlier j, p i
    have finish (j : Job (shop ps bound)) :
        start j + p j = ∑ i ∈ insert j (earlier j), p i := by
      rw [sum_insert (by simp [earlier])]
      exact Nat.add_comm _ _
    have before (i j : Job (shop ps bound)) (hij : i < j) (h : machine i = machine j) :
        start i + p i ≤ start j := by
      rw [finish]
      apply sum_le_sum_of_subset
      apply insert_subset
      · simp [earlier, h, hij]
      · intro t ht
        obtain ⟨htm, hti⟩ := (mem_filter.mp ht).2
        exact mem_filter.mpr ⟨mem_univ _, htm.trans h, hti.trans hij⟩
    have separate (i j : Job (shop ps bound)) (hij : i < j) (h : machine i = machine j) :
        Disjoint (Ico (start i) (start i + p i)) (Ico (start j) (start j + p j)) :=
      disjoint_left.mpr fun _ hi hj =>
        ((mem_Ico.mp hi).2.trans_le (before i j hij h)).not_ge (mem_Ico.mp hj).1
    refine ⟨fun j _ => start j, fun j _ => machine j, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j s
      rw [uniqueStage s]
      change (machine j : ℕ) ∈ [0, 1]
      have hj := (machine j).isLt
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · intro _ s t hst
      exact (hst ((uniqueStage s).trans (uniqueStage t).symm)).elim
    · intro i s j t hst h
      rw [uniqueStage s, uniqueStage t] at hst ⊢
      change Disjoint (Ico (start i) (start i + p i)) (Ico (start j) (start j + p j))
      have hij : i ≠ j := fun he => hst (by rw [he])
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact separate i j hlt h
      · exact (separate j i hlt h.symm).symm
    · intro j
      unfold completionTime
      refine Finset.sup_le fun (s : Fin 1) _ => ?_
      rw [uniqueStage s]
      change start j + p j ≤ bound
      rw [finish]
      refine (sum_le_sum_of_subset (insert_subset (by simp) ?_)).trans (hload (machine j))
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩

private theorem shop_feasible_iff (ps : List ℕ) (bound : ℕ) (htotal : ps.sum = bound * 2) :
    MultipurposeOpenShopMakespanFeasible (shop ps bound) ↔
      ∃ sub : List ℕ, sub.Sublist ps ∧ sub.sum = bound := by
  let n := (shop ps bound).2.2.1.length
  let p : Fin n → ℕ := fun j => processingTime (shop ps bound) j (0 : Fin 1)
  have weights : (List.finRange n).map p = ps := by
    rw [← List.ofFn_eq_map]
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact List.length_map (fun p => [p])
    · intro i _ hi
      rw [List.getElem_ofFn]
      change ((ps.map (fun p => [p]))[i]'(by simpa only [List.length_map] using hi))[0]?.getD 0 =
        ps[i]
      rw [List.getElem_map]
      rfl
  have total : ∑ j, p j = bound * 2 := by
    rwa [← List.sum_ofFn, List.ofFn_eq_map, weights]
  have sublists := List.exists_sublist_map_sum_eq_iff (List.finRange n)
    (List.nodup_finRange n) p bound
  rw [weights] at sublists
  rw [shop_feasible_iff_loads, sublists]
  constructor
  · rintro ⟨machine, hm⟩
    let left := univ.filter (fun j : Fin n => machine j = 0)
    have right : leftᶜ = univ.filter (fun j : Fin n => machine j = 1) := by
      ext j
      simp only [left, mem_compl, mem_filter, mem_univ, true_and]
      omega
    have h₀ : ∑ j ∈ left, p j ≤ bound := hm 0
    have h₁ : ∑ j ∈ leftᶜ, p j ≤ bound := right ▸ hm 1
    have hsum := sum_add_sum_compl left p
    rw [total] at hsum
    exact ⟨left, fun _ _ => List.mem_finRange _, by omega⟩
  · rintro ⟨left, _, hleft⟩
    have hsum := sum_add_sum_compl left p
    rw [total, hleft] at hsum
    let machine (j : Fin n) : Fin 2 := if j ∈ left then 0 else 1
    refine ⟨machine, ?_⟩
    have zero : univ.filter (fun j => machine j = 0) = left := by
      ext j
      by_cases hj : j ∈ left <;> simp [machine, hj]
    have one : univ.filter (fun j => machine j = 1) = leftᶜ := by
      ext j
      by_cases hj : j ∈ left <;> simp [machine, hj]
    intro k
    change ∑ j ∈ univ.filter (fun j => machine j = k), p j ≤ bound
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · rw [zero, hleft]
    · rw [one]
      omega

private theorem shop_accepts_partition (as : List ℕ) :
    multipurposeOpenShopMakespanDec (bitEncode (shop (as.map (· * 2)) as.sum)) = true ↔
      Partition.PartitionFeasible as := by
  have total : (as.map (· * 2)).sum = as.sum * 2 := by
    simpa using List.sum_map_mul_right as id 2
  simp only [multipurposeOpenShopMakespanDec, bitDecode_bitEncode, decide_eq_true_eq,
    shop_wellFormed, true_and, shop_feasible_iff _ _ total, Partition.feasible_iff_doubled_sublist]

-- A duration frame becomes the sole entry in a processing-time row. The four bits
-- per payload bit and the three closing bits encode the two levels of framing.
private def rows : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

private theorem rows_encode (ps : List ℕ) :
    rows (bitEncode ps) = bitEncode (ps.map (fun p => [p])) := by
  induction ps with
  | nil => exact blocks_nil _ _ _
  | cons p ps ih =>
    rw [List.map_cons, bitEncode_cons, bitEncode_cons]
    unfold rows at *
    rw [blocks_frame, ih, bitEncode_cons]
    change _ = delimit (delimit (bitEncode p) ++ []) ++ bitEncode (ps.map (fun p => [p]))
    simp [delimit_eq, List.flatMap_append, List.flatMap_assoc]

private def reframe (x : List Bool) : List Bool :=
  delimit (bitEncode (2 : ℕ)) ++ delimit (bitEncode ([[0, 1]] : List (List ℕ))) ++
    (delimit (rows (field false true x)) ++ field true false x)

private theorem poly_reframe : IsPolyTime reframe :=
  polyAppend (polyConst _) (polyAppend (((polyField false true).comp (polyBlocks _ _ _)).comp
    polyDelimit) (polyField true false))

private theorem reframe_encode (ps : List ℕ) (bound : ℕ) :
    reframe (Cslib.Complexity.Karp.encodeSS ps bound) = bitEncode (shop ps bound) := by
  have input : Cslib.Complexity.Karp.encodeSS ps bound =
      delimit (bitEncode bound) ++ bitEncode ps := by
    rw [bitEncode_eq_flatMap]
    rfl
  rw [input]
  simp only [reframe, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, rows_encode]
  simp only [List.append_assoc]
  rfl

private def reducePartition (x : List Bool) : List Bool :=
  if (undelimitBlocks x).isSome then reframe (Partition.reduceToSubsetSum x) else []

private theorem partition_reduction :
    Cslib.Complexity.PolyManyOneRed Partition.partitionDec multipurposeOpenShopMakespanDec := by
  refine ⟨reducePartition, FrameLoop.polyIte polyUndelimitBlocksIsSome
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_reframe) (polyConst []), ?_⟩
  intro x
  have bad : multipurposeOpenShopMakespanDec [] = false := rfl
  cases hx : undelimitBlocks x with
  | none =>
    simp [reducePartition, hx, Partition.partitionDec, decode_list_nat, bad]
  | some bs =>
    have hd : bitDecode (α := List ℕ) x = some (bs.map decodeNat) := by
      simp [decode_list_nat, hx]
    rw [Bool.eq_iff_iff]
    simp only [reducePartition, hx, Option.isSome_some, ite_true, Partition.reduceToSubsetSum, hd,
      reframe_encode, shop_accepts_partition, Partition.partitionDec, decide_eq_true_eq]

end Helpers

/-- **SAT reduces to `OMPM||C_max`.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (Lenstra, unpublished);
Garey and Johnson (1979), [SS14]; Gonzalez and Sahni (1976). -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopMakespanDec
    := by
  obtain ⟨f, hf, hcorrect⟩ :=
    Cslib.Complexity.Karp.subsetSumDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨g, hg, hshop⟩ := partition_reduction
  refine ⟨g ∘ Partition.reduceFromSubsetSum ∘ f,
    (hf.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp hg, fun x => ?_⟩
  exact (hcorrect x).trans ((Partition.reduceFromSubsetSum_correct (f x)).trans
    (hshop (Partition.reduceFromSubsetSum (f x))))

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
