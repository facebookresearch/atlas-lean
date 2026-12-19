/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespanDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to two-machine multipurpose open-shop makespan

`satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesChainsMakespan` gives a polynomial-time
many-one reduction from SAT. The construction passes through PARTITION, representing doubled
weights as single-stage jobs eligible for either machine and using no chain arcs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan

open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime StagesWellFormed)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeOpenShopMakespan (MultipurposeOpenShopMakespanInstance)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp
open scoped BigOperators

section Helpers

private abbrev shop (as : List ℕ) (K : ℕ) :
    MultipurposeOpenShopTwoMachinesChainsMakespanInstance :=
  ((2, [[0, 1]], as.map fun a => [a], K), [])

private theorem no_chain (i j : ℕ) : ¬ Relation.TransGen (fun _ _ : ℕ => False) i j := by
  intro h
  induction h with
  | single h => exact h
  | tail _ _ ih => exact ih

private theorem shop_wellFormed (as : List ℕ) (K : ℕ) : WellFormed (shop as K) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩
  · simp [StagesWellFormed]
  · simp
  · simp
  · simp only [ChainsWellFormed, List.nodup_nil, List.not_mem_nil,
      false_implies, forall_const, true_and]
    intro i
    exact no_chain i i

private theorem bounded_load {n : ℕ} (p σ : Fin n → ℕ) (a : Fin n → Fin 2) (K : ℕ)
    (hd : ∀ i j, i ≠ j → a i = a j →
      Disjoint (Finset.Ico (σ i) (σ i + p i)) (Finset.Ico (σ j) (σ j + p j)))
    (hb : ∀ i, σ i + p i ≤ K) (m : Fin 2) :
    ∑ i ∈ Finset.univ.filter (fun i => a i = m), p i ≤ K := by
  classical
  let t := Finset.univ.filter (fun i => a i = m)
  have hdis : (t : Set (Fin n)).PairwiseDisjoint
      (fun i => Finset.Ico (σ i) (σ i + p i)) := by
    intro i hi j hj hij
    exact hd i j hij ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm)
  have hsub : t.biUnion (fun i => Finset.Ico (σ i) (σ i + p i)) ⊆ Finset.Ico 0 K := by
    intro x hx
    obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx
    have hx' := Finset.mem_Ico.mp hx
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, hx'.2.trans_le (hb i)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis] at hc
  simpa [t, Nat.card_Ico] using hc

private theorem schedule_of_load {n : ℕ} (p : Fin n → ℕ) (a : Fin n → Fin 2) (K : ℕ)
    (hb : ∀ m, ∑ i ∈ Finset.univ.filter (fun i => a i = m), p i ≤ K) :
    ∃ σ : Fin n → ℕ,
      (∀ i j, i ≠ j → a i = a j →
        Disjoint (Finset.Ico (σ i) (σ i + p i)) (Finset.Ico (σ j) (σ j + p j))) ∧
      ∀ i, σ i + p i ≤ K := by
  classical
  let before (j : Fin n) := Finset.univ.filter (fun i => i < j ∧ a i = a j)
  let σ (j : Fin n) := ∑ i ∈ before j, p i
  have hmem (j : Fin n) : j ∉ before j := by simp [before]
  have hsum (j : Fin n) : ∑ i ∈ insert j (before j), p i = σ j + p j := by
    rw [Finset.sum_insert (hmem j)]
    exact Nat.add_comm _ _
  have hle (i j : Fin n) (hij : i < j) (ha : a i = a j) : σ i + p i ≤ σ j := by
    rw [← hsum]
    apply Finset.sum_le_sum_of_subset
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [before, hij, ha]
    · obtain ⟨_, hki, hka⟩ := Finset.mem_filter.mp hk
      simp [before, hki.trans hij, hka.trans ha]
  refine ⟨σ, ?_, ?_⟩
  · intro i j hij ha
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.disjoint_left.mpr fun x hi hj =>
        (not_lt_of_ge ((hle i j h ha).trans (Finset.mem_Ico.mp hj).1))
          (Finset.mem_Ico.mp hi).2
    · exact (Finset.disjoint_left.mpr fun x hj hi =>
        (not_lt_of_ge ((hle j i h ha.symm).trans (Finset.mem_Ico.mp hi).1))
          (Finset.mem_Ico.mp hj).2).symm
  · intro j
    apply le_trans _ (hb (a j))
    rw [← hsum]
    apply Finset.sum_le_sum_of_subset
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩

private theorem shop_feasible_iff (as : List ℕ) (K : ℕ) :
    MultipurposeOpenShopTwoMachinesChainsMakespanFeasible (shop as K) ↔
      ∃ a : Fin as.length → Fin 2,
        ∀ m, ∑ i ∈ Finset.univ.filter (fun i => a i = m), as.get i ≤ K := by
  classical
  let : Subsingleton (Stage (shop as K).1) := ⟨by
    intro s s'
    apply Fin.ext
    have hs := s.isLt
    have hs' := s'.isLt
    change s.val < 1 at hs
    change s'.val < 1 at hs'
    omega⟩
  have hp (j : Job (shop as K).1) (s : Stage (shop as K).1) :
      processingTime (shop as K).1 j s = as.get ⟨j, by simpa using j.isLt⟩ := by
    have hs : s = 0 := Subsingleton.elim _ _
    subst s
    simp [processingTime, List.get_eq_getElem]
  constructor
  · rintro ⟨σ, a, hsch, _, hb⟩
    let idx (i : Fin as.length) : Job (shop as K).1 := ⟨i, by simp⟩
    refine ⟨fun i => a (idx i) 0, fun m => bounded_load (fun i => as.get i)
      (fun i => σ (idx i) 0) (fun i => a (idx i) 0) K ?_ ?_ m⟩
    · intro i j hij ha
      have hn : (idx i, (0 : Stage (shop as K).1)) ≠ (idx j, 0) := by
        intro h
        exact hij (Fin.ext (congrArg (fun q => q.1.val) h))
      simpa only [hp, idx] using hsch.2.2 (idx i) 0 (idx j) 0 hn ha
    · intro i
      have h := (Finset.le_sup (f := fun s => σ (idx i) s +
        processingTime (shop as K).1 (idx i) s) (Finset.mem_univ 0)).trans (hb (idx i))
      simpa [hp, idx] using h
  · rintro ⟨a, hb⟩
    obtain ⟨σ, hd, ht⟩ := schedule_of_load (fun i => as.get i) a K hb
    let idx (j : Job (shop as K).1) : Fin as.length := ⟨j, by simpa using j.isLt⟩
    refine ⟨fun j _ => σ (idx j), fun j _ => a (idx j), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j s
      have hs : s = 0 := Subsingleton.elim _ _
      subst s
      have h := (a (idx j)).isLt
      have hcases : a (idx j) = 0 ∨ a (idx j) = 1 := by omega
      rcases hcases with h | h <;> simp [h]
    · intro j s s' h
      exact (h (Subsingleton.elim _ _)).elim
    · intro j s j' s' h ha
      have hij : idx j ≠ idx j' := by
        intro he
        apply h
        apply Prod.ext
        · apply Fin.ext
          exact congrArg (fun i : Fin as.length => i.val) he
        · exact Subsingleton.elim _ _
      simpa [hp, idx] using hd (idx j) (idx j') hij ha
    · simp [Prec]
    · intro j
      apply Finset.sup_le
      intro s _
      change σ (idx j) + processingTime (shop as K).1 j s ≤ K
      rw [hp]
      exact ht (idx j)

private theorem pick_ofFn_sum {n : ℕ} (p : Fin n → ℕ) (c : Fin n → Bool) :
    (SSVerify.pick (List.ofFn p) (List.ofFn c)).sum =
      ∑ i, if c i then p i else 0 := by
  induction n with
  | zero => simp [SSVerify.pick]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, SSVerify.sum_pick_cons, Fin.sum_univ_succ]
    simpa using congrArg ((if c 0 then p 0 else 0) + ·)
      (ih (fun i => p i.succ) (fun i => c i.succ))

private theorem partition_choice_iff {n : ℕ} (p : Fin n → ℕ) :
    Partition.PartitionFeasible (List.ofFn p) ↔
      ∃ c : Fin n → Bool, (∑ i, if c i then p i else 0) * 2 = ∑ i, p i := by
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨w, hw, rfl⟩ := SSVerify.exists_pick hs
    have hw' : w.length = n := by simpa using hw
    let c (i : Fin n) : Bool := w.get ⟨i, by omega⟩
    have hc : List.ofFn c = w := by
      apply List.ext_getElem
      · simp [hw']
      · intro i hi hj
        simp [c]
    refine ⟨c, ?_⟩
    rw [← hc, pick_ofFn_sum, List.sum_ofFn] at he
    exact he
  · rintro ⟨c, he⟩
    refine ⟨SSVerify.pick (List.ofFn p) (List.ofFn c), SSVerify.pick_sublist _ _, ?_⟩
    simpa [pick_ofFn_sum, List.sum_ofFn] using he

private theorem total_load {n : ℕ} (p : Fin n → ℕ) (a : Fin n → Fin 2) :
    (∑ i ∈ Finset.univ.filter (fun i => a i = 0), p i) +
      (∑ i ∈ Finset.univ.filter (fun i => a i = 1), p i) = ∑ i, p i := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ha : a i = 0 ∨ a i = 1 := by have := (a i).isLt; omega
  rcases ha with h | h <;> simp [h]

private theorem partition_load_iff {n : ℕ} (p : Fin n → ℕ) :
    Partition.PartitionFeasible (List.ofFn p) ↔
      ∃ a : Fin n → Fin 2,
        ∀ m, ∑ i ∈ Finset.univ.filter (fun i => a i = m), p i * 2 ≤ ∑ i, p i := by
  classical
  rw [partition_choice_iff]
  constructor
  · rintro ⟨c, hc⟩
    let a (i : Fin n) : Fin 2 := if c i then 0 else 1
    have h0 : (∑ i ∈ Finset.univ.filter (fun i => a i = 0), p i) * 2 = ∑ i, p i := by
      rw [Finset.sum_filter]
      simpa [a] using hc
    have h1 := total_load p a
    refine ⟨a, fun m => ?_⟩
    rw [← Finset.sum_mul]
    fin_cases m
    · exact h0.le
    · change (∑ i ∈ Finset.univ.filter (fun i => a i = 1), p i) * 2 ≤ ∑ i, p i
      omega
  · rintro ⟨a, hb⟩
    have ht := total_load p a
    have h0 := hb 0
    have h1 := hb 1
    rw [← Finset.sum_mul] at h0 h1
    refine ⟨fun i => decide (a i = 0), ?_⟩
    simp only [decide_eq_true_eq]
    rw [← Finset.sum_filter]
    omega

private theorem shop_partition_iff (as : List ℕ) :
    MultipurposeOpenShopTwoMachinesChainsMakespanFeasible
      (shop (as.map (· * 2)) as.sum) ↔ Partition.PartitionFeasible as := by
  rw [shop_feasible_iff]
  have hp := partition_load_iff (fun i : Fin as.length => as.get i)
  have he : List.ofFn (fun i : Fin as.length => as.get i) = as := by
    apply List.ext_getElem <;> simp
  rw [he] at hp
  have hsum : (∑ i : Fin as.length, as.get i) = as.sum := by
    rw [← List.sum_ofFn, he]
  rw [hsum] at hp
  classical
  let e : Fin (as.map (· * 2)).length ≃ Fin as.length :=
    finCongr (List.length_map ..)
  have hsum (a : Fin as.length → Fin 2) (m : Fin 2) :
      (∑ i : Fin (as.map (· * 2)).length,
        if a (e i) = m then (as.map (· * 2)).get i else 0) =
      ∑ i : Fin as.length, if a i = m then as.get i * 2 else 0 := by
    calc
      _ = ∑ i : Fin (as.map (· * 2)).length,
          if a (e i) = m then as.get (e i) * 2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [e, List.get_eq_getElem]
      _ = _ := Equiv.sum_comp e
        (fun i : Fin as.length => if a i = m then as.get i * 2 else 0)
  constructor
  · rintro ⟨a, hb⟩
    apply hp.mpr
    refine ⟨fun i => a (e.symm i), fun m => ?_⟩
    have h := hb m
    rw [Finset.sum_filter] at h ⊢
    have heq := hsum (fun i => a (e.symm i)) m
    simp only [Equiv.symm_apply_apply] at heq
    rw [heq] at h
    exact h
  · intro h
    obtain ⟨a, hb⟩ := hp.mp h
    refine ⟨fun i => a (e i), fun m => ?_⟩
    rw [Finset.sum_filter, hsum]
    simpa only [Finset.sum_filter] using hb m

private theorem encode_list {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap (fun a => delimit (bitEncode a)) := by
  change ((xs.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, List.map_map, Function.comp_def]

private def jobsBits : List Bool → List Bool :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

private theorem double_delimit (p : List Bool) :
    delimit (delimit p) =
      p.flatMap (fun b => [true, true, true, b]) ++ [true, false, false] := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem jobsBits_frame (p r : List Bool) :
    jobsBits (delimit p ++ r) = delimit (delimit p) ++ jobsBits r := by
  unfold jobsBits
  rw [blocks_frame, double_delimit]
  simp [List.append_assoc]

private theorem jobsBits_encode (as : List ℕ) :
    jobsBits (bitEncode as) = bitEncode (as.map fun a => [a]) := by
  induction as with
  | nil => simp [jobsBits, encode_list]
  | cons a as ih =>
    simp only [encode_list, List.flatMap_cons, List.map_cons]
    rw [jobsBits_frame]
    simpa [encode_list] using congrArg (delimit (delimit (bitEncode a)) ++ ·) ih

private theorem encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

private theorem decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x : List Bool) : bitDecode (α := α × β) x =
      match undelimit x with
      | none => none
      | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

private def shopPrefix : List Bool :=
  delimit (bitEncode (2 : ℕ)) ++ delimit (bitEncode ([[0, 1]] : List (List ℕ)))

private def shopBits (x : List Bool) : List Bool :=
  delimit (shopPrefix ++ delimit (jobsBits (field false true x)) ++ field true false x)

private theorem shopBits_encode (as : List ℕ) (K : ℕ) :
    shopBits (encodeSS as K) = bitEncode (shop as K) := by
  unfold shopBits encodeSS
  rw [field_delimit, field_delimit]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  have he : as.flatMap (fun a => delimit (Computability.encodeNat a)) = bitEncode as := by
    simpa only [BinaryNatEncoding.bitEncode_nat] using (encode_list as).symm
  rw [he, jobsBits_encode]
  simp only [encode_pair, encode_nil, List.append_nil, shopPrefix, List.append_assoc,
    BinaryNatEncoding.bitEncode_nat]

private theorem polyShopBits : IsPolyTime shopBits := by
  have hj : IsPolyTime jobsBits := polyBlocks _ _ _
  have hp : IsPolyTime (fun _ : List Bool => shopPrefix) := by
    let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])
    have h : scan step (fun _ => shopPrefix) () = (fun _ : List Bool => shopPrefix) := by
      funext x
      induction x with
      | nil => rfl
      | cons b x ih => simpa only [scan, step, List.nil_append] using ih
    exact h ▸ polyScan step (fun _ => shopPrefix) ()
  exact (polyAppend (polyAppend hp ((polyField false true).comp hj |>.comp polyDelimit))
    (polyField true false)).comp polyDelimit

private def reducePartition (x : List Bool) : List Bool :=
  shopBits (Partition.reduceToSubsetSum x) ++ listRejectSuffix x

private theorem polyReducePartition : IsPolyTime reducePartition :=
  polyAppend (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyShopBits)
    polyListRejectSuffix

private theorem decoded_shop (as : List ℕ) (K : ℕ) :
    multipurposeOpenShopTwoMachinesChainsMakespanDec (bitEncode (shop as K)) = true ↔
      MultipurposeOpenShopTwoMachinesChainsMakespanFeasible (shop as K) := by
  classical
  simp [multipurposeOpenShopTwoMachinesChainsMakespanDec, shop_wellFormed]

private theorem reject_trailing (x : List Bool) :
    multipurposeOpenShopTwoMachinesChainsMakespanDec (delimit x ++ [true]) = false := by
  have hn : bitDecode (α := List (ℕ × ℕ)) [true] = none := rfl
  unfold multipurposeOpenShopTwoMachinesChainsMakespanDec
  have hd : bitDecode (α := MultipurposeOpenShopTwoMachinesChainsMakespanInstance)
      (delimit x ++ [true]) = none := by
    rw [decode_pair, undelimit_delimit]
    dsimp only
    rw [hn]
    cases bitDecode (α := MultipurposeOpenShopMakespanInstance) x <;> rfl
  rw [hd]

private theorem reducePartition_correct (x : List Bool) :
    Partition.partitionDec x =
      multipurposeOpenShopTwoMachinesChainsMakespanDec (reducePartition x) := by
  classical
  have hd := Cslib.Complexity.PolynomialEncoding.decode_list_nat x
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    have hn : undelimitBlocks x = none := by
      rw [hx] at hd
      cases hu : undelimitBlocks x <;> simp_all
    simp only [reducePartition, listRejectSuffix, hn, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, shopBits, reject_trailing,
      Partition.partitionDec, hx]
  | some as =>
    have hn : (undelimitBlocks x).isSome = true := by
      rw [hx] at hd
      cases hu : undelimitBlocks x <;> simp_all
    rw [reducePartition, listRejectSuffix, hn]
    simp only [↓reduceIte, List.append_nil]
    rw [Partition.reduceToSubsetSum, hx, shopBits_encode]
    rw [Bool.eq_iff_iff, decoded_shop, shop_partition_iff]
    simp [Partition.partitionDec, hx]

end Helpers

/-- **SAT reduces to `OMPM2|chains|C_max`.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification; Tanaev, Sotskov, and
Strusevich (1994). -/
public theorem satDec_polyManyOneRed_multipurposeOpenShopTwoMachinesChainsMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeOpenShopTwoMachinesChainsMakespanDec
    := by
  obtain ⟨f, hf, hcorrect⟩ := Partition.partition_npComplete.2 Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1
  exact ⟨fun x => reducePartition (f x), hf.comp polyReducePartition,
    fun x => (hcorrect x).trans (reducePartition_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesChainsMakespan
