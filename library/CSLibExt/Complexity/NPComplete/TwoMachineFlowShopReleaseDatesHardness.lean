/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDatesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.InitFamily
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to the two-machine flow shop with release dates

`satDec_polyManyOneRed_twoMachineFlowShopReleaseDates`: a polynomial-time many-one reduction from
SAT to `F2|r_j|C_max`.

This reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

open BitstringEncoding ComplexityTheory Partition
open Computability (encodeNat)
open FlowShopScheduling (len)

/-! ### The scheduling instance -/

-- From a SUBSET SUM instance `xs` with target `b` and `xs.sum = 2 * b`: two machines, deadline
-- `2 * b + 1`, a separator job with tasks of lengths `1` and `b` released at `b`, and one job
-- with tasks of lengths `x` and `0` released at `0` per item `x`. The separator's first task
-- must start at `b`, so it splits the first machine into the windows `[0, b)` and
-- `[b + 1, 2 * b + 1)`.
private def inst (b : ℕ) (xs : List ℕ) : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [1, b] :: xs.map (fun x => [x, 0]), 2 * b + 1), b :: xs.map fun _ => 0)

-- The task lengths, by machine `p` and job `j` (job `0` is the separator).
private def lenF (b : ℕ) (xs : List ℕ) (p j : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 1 else b) else (if p = 0 then xs.getD (j - 1) 0 else 0)

section Facts

variable {b : ℕ} {xs : List ℕ}

private theorem length_jobs : (inst b xs).1.2.1.length = xs.length + 1 := by
  simp [inst]

private theorem len_eq (p : Fin (inst b xs).1.1) (j : Fin (inst b xs).1.2.1.length) :
    len (inst b xs).1 p j = lenF b xs p j := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨j, hj⟩ := j
  have hp2 : p < 2 := hp
  rw [length_jobs] at hj
  simp only [len, lenF, inst]
  rcases j with _ | j
  · rcases p with _ | _ | p <;> simp
    omega
  · have hj' : j < xs.length := by omega
    rw [List.getD_cons_succ,
      List.getD_eq_getElem (xs.map fun x => [x, 0]) [] (by simpa using hj'), List.getElem_map,
      Nat.add_sub_cancel, List.getD_eq_getElem xs 0 hj']
    rcases p with _ | _ | p <;> simp

private theorem release_eq (j : Fin (inst b xs).1.2.1.length) :
    (inst b xs).2.getD j 0 = if (j : ℕ) = 0 then b else 0 := by
  obtain ⟨j, hj⟩ := j
  rw [length_jobs] at hj
  simp only [inst]
  rcases j with _ | j
  · simp
  · rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using (by omega : j < xs.length))]
    simp

private theorem wellFormed_inst : WellFormed (inst b xs) := by
  refine ⟨rfl, ?_, by simp [inst]⟩
  intro job hjob
  simp only [inst, List.mem_cons, List.mem_map] at hjob
  rcases hjob with rfl | ⟨x, -, rfl⟩ <;> rfl

end Facts

/-! ### Correctness of the scheduling instance -/

section Correctness

variable {b : ℕ} {xs : List ℕ}

-- From a schedule: the separator is released at `b`, its second task of length `b` ends by
-- `2 * b + 1` and starts after its first task, so its first task runs in `[b, b + 1)`. Every item
-- task on the first machine then ends by `b` or starts at `b + 1` or later, and ends by the
-- deadline, so the item lengths split into two windows of length `b`.
private theorem sublist_of_feasible (hsum : xs.sum = 2 * b)
    (hf : TwoMachineFlowShopReleaseDatesFeasible (inst b xs)) :
    ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  obtain ⟨σ, hD, hdis, hord, hrel⟩ := hf
  have h2 : (inst b xs).1.1 = 2 := rfl
  let p0 : Fin (inst b xs).1.1 := ⟨0, by omega⟩
  let p1 : Fin (inst b xs).1.1 := ⟨1, by omega⟩
  let sep : Fin (inst b xs).1.2.1.length := ⟨0, by rw [length_jobs]; omega⟩
  let item (j : ℕ) (hj : j < xs.length) : Fin (inst b xs).1.2.1.length :=
    ⟨j + 1, by rw [length_jobs]; omega⟩
  have hl0 : len (inst b xs).1 p0 sep = 1 := by rw [len_eq]; rfl
  have hl1 : len (inst b xs).1 p1 sep = b := by rw [len_eq]; rfl
  have hr : (inst b xs).2.getD sep 0 = b := by rw [release_eq]; rfl
  have hs0 := hrel p0 rfl sep
  have hso := hord p0 (by simp [p0, h2]) sep
  have hsd := hD p1 sep
  change σ p0 sep + len (inst b xs).1 p0 sep ≤ σ p1 sep at hso
  change σ p1 sep + len (inst b xs).1 p1 sep ≤ 2 * b + 1 at hsd
  rw [hr] at hs0
  rw [hl0] at hso
  rw [hl1] at hsd
  have hsep : σ p0 sep = b := by omega
  have hne (j : ℕ) (hj : j < xs.length) : item j hj ≠ sep := by
    intro h
    simpa [item, sep] using congrArg Fin.val h
  have hlen0 (j : ℕ) (hj : j < xs.length) : len (inst b xs).1 p0 (item j hj) = xs.getD j 0 := by
    rw [len_eq]
    simp [lenF, item, p0]
  refine FlowShop.sublist_of_two_windows (r := b + 1) hsum
    (fun j => if h : j < xs.length then σ p0 (item j h) else 0) ?_ ?_ ?_
  · intro j hj
    simp only [hj, dite_true]
    have h := hdis p0 (item j hj) sep (hne j hj)
    rw [hlen0 j hj, hl0, hsep] at h
    omega
  · intro j hj
    simp only [hj, dite_true]
    have h := hD p0 (item j hj)
    rw [hlen0 j hj] at h
    change _ ≤ 2 * b + 1 at h
    omega
  · intro j hj k hk hjk
    simp only [hj, hk, dite_true]
    have hne' : item j hj ≠ item k hk := by
      intro h
      have := congrArg Fin.val h
      simp [item] at this
      omega
    have h := hdis p0 (item j hj) (item k hk) hne'
    rwa [hlen0 j hj, hlen0 k hk] at h

-- From a split: the chosen items run in `[0, b)` and the others in `[b + 1, 2 * b + 1)` on the
-- first machine, the separator runs at `b` and `b + 1`, and the zero-length second task of an item
-- runs when its first task ends if that is by `b`, and at `2 * b + 1` otherwise, so it never lies
-- strictly inside the separator's second task.
private theorem feasible_of_sublist (hsum : xs.sum = 2 * b) {T : List ℕ} (hT : T.Sublist xs)
    (hTb : T.sum = b) : TwoMachineFlowShopReleaseDatesFeasible (inst b xs) := by
  obtain ⟨t, -, hwin, hsep⟩ := FlowShop.placeSublist hT (l := 0) (r := b + 1) (b := b)
    (d := 2 * b + 1) (by omega) (by omega) (by rw [hsum, hTb]; omega)
  let st : ℕ → ℕ := fun j => t.getD j 0
  let a : ℕ → ℕ := fun j => xs.getD j 0
  let late : ℕ → ℕ := fun j => if st j + a j ≤ b then st j + a j else 2 * b + 1
  refine ⟨fun p j => if (p : ℕ) = 0 then (if (j : ℕ) = 0 then b else st (j - 1))
      else (if (j : ℕ) = 0 then b + 1 else late (j - 1)), ?_, ?_, ?_, ?_⟩
  · intro p j
    rw [len_eq]
    obtain ⟨p, hp⟩ := p
    obtain ⟨j, hj⟩ := j
    have hp2 : p < 2 := hp
    rw [length_jobs] at hj
    change _ ≤ 2 * b + 1
    simp only [lenF]
    rcases j with _ | j
    · rcases p with _ | _ | p <;> simp <;> omega
    · have hw := hwin j (by omega)
      rcases p with _ | _ | p
      · simp only [st, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ↓reduceIte] at hw ⊢
        omega
      · simp only [late, st, a, Nat.add_sub_cancel, Nat.add_one_ne_zero, one_ne_zero, zero_add,
        ↓reduceIte] at hw ⊢
        split_ifs <;> omega
      · omega
  · intro p j k hjk
    rw [len_eq, len_eq]
    obtain ⟨p, hp⟩ := p
    obtain ⟨j, hj⟩ := j
    obtain ⟨k, hk⟩ := k
    have hp2 : p < 2 := hp
    rw [length_jobs] at hj hk
    have hjk' : j ≠ k := fun h => hjk (Fin.ext h)
    simp only [lenF]
    rcases j with _ | j <;> rcases k with _ | k
    · omega
    · have hw := hwin k (by omega)
      rcases p with _ | _ | p
      · simp only [st, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ↓reduceIte] at hw ⊢
        omega
      · simp only [late, st, a, Nat.add_sub_cancel, Nat.add_one_ne_zero, one_ne_zero, zero_add,
        ↓reduceIte] at hw ⊢
        split_ifs <;> omega
      · omega
    · have hw := hwin j (by omega)
      rcases p with _ | _ | p
      · simp only [st, Nat.add_sub_cancel, Nat.add_one_ne_zero,
        ↓reduceIte] at hw ⊢
        omega
      · simp only [late, st, a, Nat.add_sub_cancel, Nat.add_one_ne_zero, one_ne_zero, zero_add,
        ↓reduceIte] at hw ⊢
        split_ifs <;> omega
      · omega
    · have hjk'' : j ≠ k := by omega
      rcases p with _ | _ | p
      · simp only [st, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte]
        rcases lt_or_gt_of_ne hjk'' with h | h
        · exact hsep j (by omega) k (by omega) h
        · exact (hsep k (by omega) j (by omega) h).symm
      · simp only [one_ne_zero, zero_add, Nat.add_one_ne_zero, ↓reduceIte, add_zero]
        exact le_total _ _
      · omega
  · intro p hp j
    rw [len_eq]
    obtain ⟨p, hp'⟩ := p
    obtain ⟨j, hj⟩ := j
    rw [length_jobs] at hj
    simp only at hp ⊢
    have hp0 : p = 0 := by
      have : p + 1 < 2 := hp
      omega
    subst hp0
    simp only [lenF]
    rcases j with _ | j
    · simp
    · have hw := hwin j (by omega)
      simp only [late, st, a, Nat.add_sub_cancel, Nat.add_one_ne_zero, one_ne_zero, zero_add,
        ↓reduceIte] at hw ⊢
      split_ifs <;> omega
  · intro p hp0 j
    rw [release_eq]
    simp only [hp0, ite_true]
    split_ifs <;> omega

private theorem inst_iff (hsum : xs.sum = 2 * b) :
    (WellFormed (inst b xs) ∧ TwoMachineFlowShopReleaseDatesFeasible (inst b xs)) ↔
      ∃ T : List ℕ, T.Sublist xs ∧ T.sum = b := by
  rw [and_iff_right wellFormed_inst]
  exact ⟨sublist_of_feasible hsum, fun ⟨T, hT, hTb⟩ => feasible_of_sublist hsum hT hTb⟩

end Correctness

/-! ### Writing the instance -/

section Writing

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Karp (encodeSS)
open Cslib.Complexity.Karp.Emit3 (encodeNat_bit1)

-- The input `z` is the SUBSET SUM encoding: a frame holding `b`, then one frame per item.
-- One frame `g z p` per item frame `p` of `z`, by index.
private def perItem (g : List Bool → List Bool → List Bool) (z : List Bool) : List Bool :=
  (List.range (afterFrame z).length).flatMap fun i =>
    if frameLt (encodeNat i) (afterFrame z) then
      delimit (g z (frameAt (encodeNat i) (afterFrame z))) else []

-- The job `(2 * x, 2 * x)` of an item `x`, and the due date `2 * b + 1`.
-- The job `(x, 0)` of an item `x`, its release date `0`, the separator job `(1, b)`, and the
-- deadline `2 * b + 1`.
private def jobBits (_ p : List Bool) : List Bool := delimit p ++ delimit []

private def relBits (_ _ : List Bool) : List Bool := []

private def sepBits (z : List Bool) : List Bool :=
  delimit (delimit (encodeNat 1) ++ delimit (firstFrame z))

private def dueBits (z : List Bool) : List Bool := true :: firstFrame z

private def writer (z : List Bool) : List Bool :=
  delimit (delimit (encodeNat 2) ++ (delimit (sepBits z ++ perItem jobBits z) ++ dueBits z)) ++
    (delimit (firstFrame z) ++ perItem relBits z)

private theorem perItem_spec (g : List Bool → List Bool → List Bool) (xs : List ℕ) (b : ℕ) :
    perItem g (encodeSS xs b) =
      xs.flatMap fun x => delimit (g (encodeSS xs b) (encodeNat x)) := by
  have hitems : afterFrame (encodeSS xs b) = ((xs.map encodeNat).map delimit).flatten := by
    simp [encodeSS, List.flatMap, Function.comp_def]
  have hblocks : undelimitBlocks (afterFrame (encodeSS xs b)) = some (xs.map encodeNat) := by
    rw [hitems, undelimitBlocks_flatten_delimit]
  have hn : xs.length ≤ (afterFrame (encodeSS xs b)).length := by
    rw [show afterFrame (encodeSS xs b) = xs.flatMap (fun a => delimit (encodeNat a)) by
      simp [encodeSS]]
    exact Cslib.Complexity.Karp.SSVerify.length_le_flatMap xs
  unfold perItem
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  rw [hr, List.range_add, List.flatMap_append]
  have htail : ((List.range r).map (xs.length + ·)).flatMap (fun i =>
      if frameLt (encodeNat i) (afterFrame (encodeSS xs b)) then
        delimit (g (encodeSS xs b) (frameAt (encodeNat i) (afterFrame (encodeSS xs b))))
      else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
    simp [frameLt, hblocks, Computability.decode_encodeNat]
  rw [htail, List.append_nil]
  have hhead := Cslib.Complexity.CookLevin.InitFamily.map_range_getD xs
    (fun x => delimit (g (encodeSS xs b) (encodeNat x)))
  rw [show xs.flatMap (fun x => delimit (g (encodeSS xs b) (encodeNat x))) =
    (xs.map fun x => delimit (g (encodeSS xs b) (encodeNat x))).flatten from rfl, ← hhead]
  refine congrArg List.flatten (List.map_congr_left ?_)
  intro i hi
  have hi' : i < xs.length := List.mem_range.mp hi
  simp [frameLt, frameAt, hblocks, Computability.decode_encodeNat, hi']

private theorem writer_spec (xs : List ℕ) (b : ℕ) :
    writer (encodeSS xs b) = bitEncode (inst b xs) := by
  have hb : firstFrame (encodeSS xs b) = encodeNat b := by simp [encodeSS]
  have hjobs : perItem jobBits (encodeSS xs b) = bitEncode (xs.map fun x => [x, 0]) := by
    rw [perItem_spec, bitEncode_eq_flatMap, List.flatMap_map]
    rfl
  have hrels : perItem relBits (encodeSS xs b) = bitEncode (xs.map fun _ => 0) := by
    rw [perItem_spec, bitEncode_eq_flatMap, List.flatMap_map]
    rfl
  have hpair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (c : β) :
      bitEncode (a, c) = delimit (bitEncode a) ++ bitEncode c := rfl
  have hcons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
      bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l :=
    Cslib.Complexity.DenseSAT.Converter.bitEncode_cons a l
  unfold writer sepBits dueBits
  rw [hjobs, hrels, hb, ← encodeNat_bit1]
  have hnil : bitEncode ([] : List ℕ) = [] := rfl
  simp only [inst, hpair, hcons, hnil, List.append_nil, BinaryNatEncoding.bitEncode_nat]

private theorem polyPerItem {g : List Bool → List Bool → List Bool}
    (hg : ∀ {u v : List Bool → List Bool}, IsPolyTime u → IsPolyTime v →
      IsPolyTime fun s => g (u s) (v s)) :
    IsPolyTime (perItem g) := by
  have hidx : IsPolyTime fun s : List Bool => encodeNat (firstFrame s).length := by
    simpa using (PolyCount.length polyFirstFrame).binary
  have hitems := polyAfterFrame.comp polyAfterFrame
  have hat := polyFrameAt hidx hitems
  have hlt := polyFrameLt hidx hitems
  have hbody := polyIte hlt ((hg polyAfterFrame hat).comp polyDelimit) (polyConst [])
  exact polyFlatMapRange (n := fun z => (afterFrame z).length)
    (PolyCount.length polyAfterFrame) (by simpa [Function.comp_def] using hbody)

private theorem polyWriter : IsPolyTime writer := by
  have hjob := polyPerItem (g := jobBits)
    (fun _ hv => polyAppend (hv.comp polyDelimit) (polyConst (delimit [])))
  have hrel := polyPerItem (g := relBits) (fun _ _ => polyConst [])
  have hsep : IsPolyTime sepBits :=
    (polyAppend (polyConst (delimit (encodeNat 1))) (polyFirstFrame.comp polyDelimit)).comp
      polyDelimit
  have hdue : IsPolyTime dueBits := polyAppend (polyConst [true]) polyFirstFrame
  exact polyPack (polyAppend (polyConst (delimit (encodeNat 2)))
    (polyPack (polyAppend hsep hjob) hdue)) (polyPack polyFirstFrame hrel)

end Writing

-- PARTITION reduces to the problem: the PARTITION-to-SUBSET-SUM map doubles every item and
-- takes the total as the target, and the writer builds the scheduling instance from it.
private theorem partitionDec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed partitionDec twoMachineFlowShopReleaseDatesDec := by
  classical
  have valid := Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_list
    Cslib.Complexity.PolynomialEncoding.FrameLoop.polyDecodable_nat (fun x => x)
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, Cslib.Complexity.PolynomialEncoding.FrameLoop.polyIte valid
    (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyWriter)
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []), fun x => ?_⟩
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [partitionDec, h, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | some as =>
    have total : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    simp only [partitionDec, h, Option.isSome_some, ite_true, Function.comp_apply,
      reduceToSubsetSum, writer_spec, twoMachineFlowShopReleaseDatesDec, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, inst_iff total,
      feasible_iff_doubled_sublist]

/-- **SAT reduces to TWO-MACHINE FLOW SHOP WITH RELEASE DATES (F2|r_j|C_max).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lenstra, Rinnooy Kan and Brucker (1977). -/
public theorem satDec_polyManyOneRed_twoMachineFlowShopReleaseDates :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoMachineFlowShopReleaseDatesDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionDec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates
