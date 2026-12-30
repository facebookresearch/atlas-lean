/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLatenessDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.InitFamily
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SAT reduces to two-machine unit-time no-wait job shop with release dates and maximum lateness

We reduce from binary PARTITION. The PARTITION-to-SUBSET-SUM machine gives doubled weights
of total `2 * b`, where `b` is the original sum. Discard zero weights. For each remaining `a`,
make a job of `2 * a` operations starting on machine 1, with release and due date zero.

The parity of a job's start time selects one of two tracks: jobs on the same track must be
disjoint, whereas jobs on opposite tracks can run simultaneously. The bound `2 * b + 1` gives
each track capacity `b` in pairs of operations, even though the odd track starts one tick later.
We use `FlowShop.placeSublist` and `FlowShop.capacity` for the two packing arguments.

This proof uses the binary operation counts in the definition, not a strong hardness result.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness

open BitstringEncoding Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def job (a : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ := (1, 2 * a, 0, 0, 0)

private def shop (as : List ℕ) (b : ℕ) : TwoMachineUnitNoWaitJobShopReleaseLatenessInstance :=
  (as.map job, 2 * b + 1, 0)

-- Use natural indices to match the packing lemmas, but distinguish occurrences of equal weights.
private def Tracks (as : List ℕ) (b : ℕ) : Prop :=
  ∃ t : ℕ → ℕ, (∀ j < as.length, t j + 2 * as.getD j 0 ≤ 2 * b + 1) ∧
    ∀ j < as.length, ∀ k < as.length, j ≠ k → t j % 2 = t k % 2 →
      t j + 2 * as.getD j 0 ≤ t k ∨ t k + 2 * as.getD k 0 ≤ t j

private theorem tracks_of_sublist {as s : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (hs : s.Sublist as) (he : s.sum = b) : Tracks as b := by
  obtain ⟨u, -, hw, hd⟩ := FlowShop.placeSublist hs (l := 0) (b := b) (r := b)
    (d := 2 * b) le_rfl (by omega) (by omega)
  -- Fold the second window back over the first, shifting it to odd starting times.
  let t (j : ℕ) := if u.getD j 0 < b then 2 * u.getD j 0 else 2 * (u.getD j 0 - b) + 1
  refine ⟨t, ?_, ?_⟩
  · intro j hj
    have := hw j hj
    unfold t
    split <;> omega
  · intro j hj k hk hne hp
    have h : u.getD j 0 + as.getD j 0 ≤ u.getD k 0 ∨
        u.getD k 0 + as.getD k 0 ≤ u.getD j 0 :=
      (lt_or_gt_of_ne hne).elim (hd j hj k hk) fun h => (hd k hk j hj h).symm
    unfold t at hp ⊢
    split_ifs at hp ⊢ <;> omega

private theorem sublist_of_tracks {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (ht : Tracks as b) : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  obtain ⟨t, hend, hsep⟩ := ht
  let weight (j : ℕ) := as.getD j 0
  let js := List.range as.length
  have hmap : js.map weight = as := by
    simpa only [id_eq, List.map_id] using
      Cslib.Complexity.CookLevin.InitFamily.map_range_getD as id
  have bound (p : ℕ → Prop) [DecidablePred p] (hp : ∀ j k, p j → p k → t j % 2 = t k % 2) :
      ((js.filter fun j => decide (p j)).map weight).sum ≤ b := by
    have mem (j : ℕ) (hj : j ∈ (js.filter fun i => decide (p i)).toFinset) :
        j < as.length ∧ p j := by simpa [js] using hj
    rw [← List.sum_toFinset weight (List.nodup_range.filter _)]
    refine FlowShop.capacity (lo := 0) (hi := b) (t := fun j => t j / 2)
      (fun _ _ => Nat.zero_le _) ?_ ?_
    · intro j hj
      have := hend j (mem j hj).1
      unfold weight
      omega
    · intro j hj k hk hlt
      obtain ⟨hj', hjp⟩ := mem j hj
      obtain ⟨hk', hkp⟩ := mem k hk
      have := hsep j hj' k hk' hlt.ne (hp j k hjp hkp)
      unfold weight
      omega
  let even (j : ℕ) := t j % 2 = 0
  have h₀ := bound even (fun _ _ hj hk => hj.trans hk.symm)
  have h₁ := bound (fun j => ¬even j) (by unfold even; intros; omega)
  have total := List.sum_map_filter_add_sum_map_filter_not even weight js
  rw [hmap, hsum] at total
  refine ⟨(js.filter fun j => decide (even j)).map weight, ?_, by omega⟩
  exact hmap ▸ (List.filter_sublist.map weight)

private theorem row {as : List ℕ} {b : ℕ} (j : Fin (shop as b).1.length) :
    (shop as b).1.get j = job (as.getD j.val 0) := by
  have hj : j.val < as.length := by simpa [shop] using j.isLt
  rw [List.getD_eq_getElem _ _ hj, List.get_eq_getElem]
  exact List.getElem_map ..

private theorem feasible_of_tracks {as : List ℕ} {b : ℕ} (ht : Tracks as b) :
    TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible (shop as b) := by
  obtain ⟨t, hend, hsep⟩ := ht
  have idx (j : Fin (shop as b).1.length) : j.val < as.length := by
    simpa [shop] using j.isLt
  refine ⟨fun o => t o.1.val + o.2.val, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne hm
    change t j.val + k.val + 1 ≤ t j'.val + k'.val ∨ t j'.val + k'.val + 1 ≤ t j.val + k.val
    by_cases hj : j = j'
    · subst j'
      have hk : k.val ≠ k'.val := fun e => hne (by rw [Fin.ext e])
      omega
    simp only [machine, row, job] at hm
    have hk := k.isLt
    have hk' := k'.isLt
    simp only [row, job] at hk hk'
    have hp : k.val % 2 = k'.val % 2 := by split_ifs at hm <;> omega
    by_contra! h
    exact (hsep _ (idx j) _ (idx j') (Fin.val_ne_of_ne hj) (by omega)).elim
      (by omega) (by omega)
  · intro j k k' he
    exact congrArg (t j.val + ·) he |>.trans (Nat.add_assoc _ _ _).symm
  · intro j k _
    rw [row]
    exact Nat.zero_le _
  · intro j k he
    have h := hend _ (idx j)
    simp only [row, job] at he ⊢
    change ((t j.val + k.val + 1 : ℕ) : ℤ) - (0 - 0) ≤ ((2 * b + 1 : ℕ) : ℤ) - 0
    omega

private theorem tracks_of_feasible {as : List ℕ} {b : ℕ} (hpos : ∀ a ∈ as, 0 < a)
    (hf : TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible (shop as b)) : Tracks as b := by
  obtain ⟨σ, hdis, hnext, -, hlast⟩ := hf
  have len : (shop as b).1.length = as.length := List.length_map job
  have pos (j : Fin (shop as b).1.length) : 0 < ((shop as b).1.get j).2.1 := by
    have hj := j.isLt.trans_eq len
    rw [row, List.getD_eq_getElem _ _ hj]
    exact Nat.mul_pos (by decide) (hpos _ (List.getElem_mem hj))
  let t (i : ℕ) := if hi : i < (shop as b).1.length then
    σ ⟨⟨i, hi⟩, ⟨0, pos _⟩⟩ else 0
  have time (j : Fin (shop as b).1.length) (k : Fin ((shop as b).1.get j).2.1) :
      σ ⟨j, k⟩ = t j.val + k.val := by
    obtain ⟨n, hn⟩ := k
    induction n with
    | zero => simp [t, j.isLt]
    | succ n ih =>
      rw [hnext j ⟨n, by omega⟩ _ rfl, ih, Nat.add_assoc]
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    let j : Fin (shop as b).1.length := ⟨i, len.symm ▸ hi⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pos j).ne'
    have h := hlast j ⟨n, by omega⟩ hn.symm
    rw [time] at h
    simp only [row, job] at hn h
    change 2 * as.getD i 0 = n.succ at hn
    change ((t i + n + 1 : ℕ) : ℤ) - (0 - 0) ≤ ((2 * b + 1 : ℕ) : ℤ) - 0 at h
    omega
  · intro i hi i' hi' hne hp
    let j : Fin (shop as b).1.length := ⟨i, len.symm ▸ hi⟩
    let j' : Fin (shop as b).1.length := ⟨i', len.symm ▸ hi'⟩
    by_contra! hover
    -- At the later start both jobs would be active, at offsets of the same parity.
    let k : Fin ((shop as b).1.get j).2.1 := ⟨t i' - t i, by
      have h := pos j
      simp only [row, job, j] at h ⊢
      omega⟩
    let k' : Fin ((shop as b).1.get j').2.1 := ⟨t i - t i', by
      have h := pos j'
      simp only [row, job, j'] at h ⊢
      omega⟩
    have hm : machine (shop as b) ⟨j, k⟩ = machine (shop as b) ⟨j', k'⟩ := by
      simp only [machine, row, job, k, k']
      split_ifs <;> omega
    have h := hdis _ _ (fun e => hne (congrArg Fin.val (Sigma.mk.inj e).1)) hm
    rw [time, time] at h
    simp only [k, k', j, j'] at h
    omega

/-- A list of natural weights admits a sublist of half the total weight if and only if the
encoded two-machine unit-time no-wait job shop accepts the following instance. Double each
weight and discard zeros; for each remaining `a` in order, use a job starting on machine 1 with
`2 * a` operations, release date zero and due date zero. The maximum lateness bound is twice
the original sum plus one. The negative components of the due dates and bound are zero.

Source: derived here. -/
public theorem partitionFeasible_iff_shop (as : List ℕ) :
    Partition.PartitionFeasible as ↔
      twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode
        (α := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance)
        ((((as.map (· * 2)).filter (· != 0)).map fun a => (1, 2 * a, 0, 0, 0)),
          2 * as.sum + 1, 0)) = true := by
  let ws := (as.map (· * 2)).filter (· != 0)
  have hpos : ∀ a ∈ ws, 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp ha).2)
  have hsum : ws.sum = 2 * as.sum := by
    rw [List.sum_filter_bne_zero, Nat.mul_comm 2]
    exact (List.sum_map_mul_right as id 2).trans (by rw [List.map_id])
  have hw : WellFormed (shop ws as.sum) := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    exact ⟨Or.inl rfl, Nat.mul_pos (by decide) (hpos a ha)⟩
  change _ ↔ twoMachineUnitNoWaitJobShopReleaseLatenessDec (bitEncode (shop ws as.sum)) = true
  rw [Partition.feasible_iff_doubled_sublist]
  simp only [twoMachineUnitNoWaitJobShopReleaseLatenessDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and]
  constructor
  · rintro ⟨s, hs, he⟩
    exact feasible_of_tracks (tracks_of_sublist hsum (hs.filter (· != 0))
      ((List.sum_filter_bne_zero s).trans he))
  · intro hf
    obtain ⟨s, hs, he⟩ := sublist_of_tracks hsum (tracks_of_feasible hpos hf)
    exact ⟨s, hs.trans List.filter_sublist, he⟩

/-! ### Computing the reduction on arbitrary bit strings -/

-- After normalization by the PARTITION machine, exactly the zero entries have empty frames.
private def dropEmptyFrames : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun last => if last.isSome then [false] else [])

private theorem dropEmptyFrames_encode (as : List ℕ) :
    dropEmptyFrames (as.flatMap fun a => delimit (encodeNat a)) =
      (as.filter (· != 0)).flatMap fun a => delimit (encodeNat a) := by
  unfold dropEmptyFrames
  induction as with
  | nil => exact blocks_nil ..
  | cons a as ih =>
    rw [List.flatMap_cons, blocks_frame, ih]
    by_cases ha : a = 0
    · subst a
      simp [show encodeNat 0 = [] from rfl]
    have hn := List.getLast?_isSome.mpr (mt Emit3.encodeNat_eq_nil.mp ha)
    rw [List.filter_cons_of_pos (p := (· != 0)) (bne_iff_ne.mpr ha), List.flatMap_cons,
      Emit3.delimit_eq (encodeNat a), ite_eq_left hn, List.nil_append]

-- Each output job is itself a frame. The prefix writes the machine field and the low zero
-- bit of the operation count. Each payload bit is framed twice. The three final zeros end
-- the count and encode the release and due dates (the last component needs no delimiter).
private def jobFrames : List Bool → List Bool :=
  blocks ((delimit (encodeNat 1) ++ [true, false]).flatMap fun b => [true, b])
    (fun b => [true, true, true, b]) (fun _ => delimit [false, false, false])

private theorem jobFrames_encode (as : List ℕ) (hpos : ∀ a ∈ as, 0 < a) :
    jobFrames (as.flatMap fun a => delimit (encodeNat a)) = bitEncode (as.map job) := by
  unfold jobFrames
  induction as with
  | nil => exact blocks_nil ..
  | cons a as ih =>
    rw [List.flatMap_cons, blocks_frame, ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx)),
      List.map_cons, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    congr 1
    have hjob (m n : ℕ) : bitEncode (m, n, 0, 0, 0) = delimit (encodeNat m) ++
        (delimit (encodeNat n) ++ [false, false]) := rfl
    rw [job, hjob, Emit3.encodeNat_bit0 _ (hpos a (by simp)),
      Emit3.delimit_eq (false :: encodeNat a), Emit3.delimit_eq (_ ++ _)]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_assoc, List.append_assoc]
    rfl

private def assemble (s : List Bool) : List Bool :=
  delimit (jobFrames (dropEmptyFrames (afterFrame s))) ++ delimit (true :: firstFrame s)

private theorem assemble_encode (as : List ℕ) (b : ℕ) :
    assemble (encodeSS as b) = bitEncode (shop (as.filter (· != 0)) b) := by
  have hp : ∀ a ∈ as.filter (· != 0), 0 < a := fun _ ha =>
    Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp ha).2)
  rw [assemble, encodeSS, firstFrame_delimit, afterFrame_delimit, dropEmptyFrames_encode,
    jobFrames_encode _ hp, ← Emit3.encodeNat_bit1]
  change _ = delimit (bitEncode ((as.filter (· != 0)).map job)) ++
    (delimit (encodeNat (2 * b + 1)) ++ [])
  rw [List.append_nil]

private def reducePartition (x : List Bool) : List Bool :=
  if (bitDecode (α := List ℕ) x).isSome then assemble (Partition.reduceToSubsetSum x) else []

private theorem polyReducePartition : ComplexityTheory.IsPolyTime reducePartition := by
  have read := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have valid := polyDecodable_list polyDecodable_nat id ⟨Turing.idComputableInPolyTime _⟩
  have jobs : ComplexityTheory.IsPolyTime (fun x => jobFrames (dropEmptyFrames (afterFrame x))) :=
    (polyAfterFrame.comp (polyBlocks _ _ _)).comp (polyBlocks _ _ _)
  have bound : ComplexityTheory.IsPolyTime (fun x => delimit (true :: firstFrame x)) :=
    (polyAppend (polyConst [true]) polyFirstFrame).comp polyDelimit
  exact polyIte valid (read.comp (polyPack jobs bound)) (polyConst [])

private theorem reducePartition_correct (x : List Bool) :
    Partition.partitionDec x =
      twoMachineUnitNoWaitJobShopReleaseLatenessDec (reducePartition x) := by
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, reducePartition, h, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    rfl
  | some as =>
    apply Bool.eq_iff_iff.mpr
    simp only [Partition.partitionDec, reducePartition, Partition.reduceToSubsetSum, h,
      Option.isSome_some, ↓reduceIte, assemble_encode, decide_eq_true_eq]
    exact partitionFeasible_iff_shop as

/-- **SAT reduces to TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, MAXIMUM
LATENESS,.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, class table "Job-shop
problems with nowait". -/
public theorem satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopReleaseLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineUnitNoWaitJobShopReleaseLatenessDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reducePartition, polyReducePartition, reducePartition_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness
