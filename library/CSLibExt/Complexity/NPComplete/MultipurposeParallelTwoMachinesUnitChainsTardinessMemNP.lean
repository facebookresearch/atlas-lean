/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Sort

/-!
# NP membership for two multipurpose machines with chains, unit times and total tardiness

The certificate gives the machine and start time of each job, a precedence reachability table,
and one tardiness allowance per job. The allowances must add up to at most the input budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open StreamScan (marks marks_frames polyBlocks unframeBits unframeBits_encode)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible IsMPMJobShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (Inst good row table table_complete checkRaw checkRaw_iff polyCheck short budget)

private abbrev Input := MultipurposeParallelTwoMachinesUnitChainsTardinessInstance
private abbrev Job (i : Input) := Fin i.1.1.2.1.length
private abbrev BaseWellFormed (i : Input) :=
  MultipurposeParallelTwoMachinesUnitChainsMakespan.WellFormed i.1
private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := (Pairs × Pairs) × List ℕ
private abbrev Bits := List Bool
private abbrev pack (x y : Bits) := delimit x ++ y

private def asMakespan (i : Input) : Inst := ((i.1.1.1, i.1.1.2.1, i.2.length), i.1.2)

private def slot (S : Pairs) (j : ℕ) := S.getD j (0, 0)

/-! ### Schedules as lists of pairs -/

private def operationEquiv {i : Input} (hw : BaseWellFormed i) : Operation i.1.1 ≃ Job i where
  toFun := Sigma.fst
  invFun j := ⟨j, ⟨0, by rw [(hw.2.1 _ (List.get_mem _ j)).1]; decide⟩⟩
  right_inv _ := rfl
  left_inv := by
    rintro ⟨j, k⟩
    have h := (hw.2.1 _ (List.get_mem _ j)).1
    have hk := k.isLt
    exact congrArg (Sigma.mk j) (Fin.ext (by change 0 = k.val; omega))

private theorem unit {i : Input} (hw : BaseWellFormed i) (t : Operation i.1.1) :
    opLength i.1.1 t = 1 := (hw.2.1 _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)

private def Fits (i : Input) (f : Job i → ℕ × ℕ) : Prop :=
  (∀ t : Operation i.1.1, (f t.1).1 ∈ eligible i.1.1 t) ∧ Function.Injective f ∧
    ∀ j k, Prec i.1.2 j k → (f j).2 < (f k).2

private theorem fits_iff {i : Input} (hw : BaseWellFormed i) {f : Job i → ℕ × ℕ} :
    Fits i f ↔ IsMPMJobShopSchedule i.1.1 (fun t => (f t.1).1) (fun t => (f t.1).2) ∧
      ∀ t t' : Operation i.1.1, Prec i.1.2 t.1 t'.1 → (f t.1).2 + opLength i.1.1 t ≤
        (f t'.1).2 := by
  let e := operationEquiv hw
  have job (j : Job i) : (e.symm j).1 = j := e.apply_symm_apply j
  constructor
  · rintro ⟨he, hi, hp⟩
    refine ⟨⟨he, ?_, ?_⟩, fun t t' h => by rw [unit hw]; exact hp t.1 t'.1 h⟩
    · intro t t' hn hm _ _
      rw [unit hw, unit hw]
      have ht : (f t.1).2 ≠ (f t'.1).2 := fun h =>
        hn (e.injective (hi (Prod.ext hm h)))
      change (f t.1).2 + 1 ≤ (f t'.1).2 ∨ (f t'.1).2 + 1 ≤ (f t.1).2
      omega
    · intro j k k' hk
      have h := (hw.2.1 _ (List.get_mem _ j)).1
      have hk' := k'.isLt
      omega
  · rintro ⟨⟨he, hno, _⟩, hp⟩
    refine ⟨he, ?_, fun j k h => ?_⟩
    · intro j k h
      by_contra hn
      have hne : e.symm j ≠ e.symm k := fun hh => hn (e.symm.injective hh)
      have hm : (f (e.symm j).1).1 = (f (e.symm k).1).1 := by
        simpa only [job] using congrArg Prod.fst h
      have := hno _ _ hne hm (by simp [unit hw]) (by simp [unit hw])
      simp only [unit hw, job] at this
      have ht := congrArg Prod.snd h
      omega
    · have he := hp (e.symm j) (e.symm k) (by simpa only [job] using h)
      rw [unit hw, job, job] at he
      exact he

private theorem fits_of_good {i : Input} {S R : Pairs} (hg : good (asMakespan i) S R) :
    BaseWellFormed i ∧ S.length = i.1.1.2.1.length ∧ Fits i (fun j => slot S j) := by
  have hw : BaseWellFormed i := (MultipurposeParallelTwoMachinesUnitChainsMakespan.sound hg).1
  obtain ⟨_, hl, hr, hd, hp, _, _⟩ := hg
  refine ⟨hw, hl, ⟨?_, ?_, fun j k h => (hp _ h).2.2⟩⟩
  · intro t
    have hj : t.1.val < S.length := hl.symm ▸ t.1.isLt
    have hz : t.1.val < (i.1.1.2.1.zip S).length := by
      rw [List.length_zip]
      exact lt_min t.1.isLt hj
    have h := hr _ (List.getElem_mem hz)
    rw [List.getElem_zip] at h
    change (slot S t.1.val).1 ∈ eligible i.1.1 t
    rw [slot, List.getD_eq_getElem _ _ hj]
    exact (h.2.2 _ (List.get_mem _ t.2)).2.2
  · intro j k h
    have hj : j.val < S.length := hl.symm ▸ j.isLt
    have hk : k.val < S.length := hl.symm ▸ k.isLt
    have he : S.get ⟨j.val, hj⟩ = S.get ⟨k.val, hk⟩ := by
      simpa only [slot, List.get_eq_getElem, List.getD_eq_getElem _ _ hj,
        List.getD_eq_getElem _ _ hk] using h
    exact Fin.ext (congrArg (@Fin.val S.length) (List.nodup_iff_injective_get.mp hd he))

private theorem good_of_fits {i : Input} (hw : BaseWellFormed i) {f : Job i → ℕ × ℕ}
    (hf : Fits i f) (hb : ∀ j, (f j).2 < i.2.length) :
    good (asMakespan i) (List.ofFn f) (table i.1.1.2.1.length i.1.2) := by
  have hw' : MultipurposeParallelTwoMachinesUnitChainsMakespan.WellFormed (asMakespan i) := hw
  refine ⟨hw.1.1, List.length_ofFn, ?_, ?_, ?_, table_complete _ hw'⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have h : j < i.1.1.2.1.length := by simpa [asMakespan] using hj
    rw [List.getElem_zip, List.getElem_ofFn]
    change row i.2.length (i.1.1.2.1.get ⟨j, h⟩) (f ⟨j, h⟩)
    refine ⟨hb _, (hw.2.1 _ (List.get_mem _ ⟨j, h⟩)).1, ?_⟩
    intro o ho
    obtain ⟨k, rfl⟩ := List.get_of_mem ho
    let t : Operation i.1.1 := ⟨⟨j, h⟩, k⟩
    refine ⟨unit hw t, ?_, hf.1 t⟩
    intro m hm
    have hM := hw.1.2.2.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2) m hm
    rw [hw.1.1] at hM
    omega
  · apply List.nodup_iff_injective_get.mpr
    intro j k he
    simp only [List.get_ofFn] at he
    exact Fin.ext (congrArg (@Fin.val i.1.1.2.1.length) (hf.2.1 he))
  · intro p hp
    obtain ⟨hj, hk⟩ := hw.2.2.1.1 _ hp
    have hj' : p.1 < (List.ofFn f).length := by simpa using hj
    have hk' : p.2 < (List.ofFn f).length := by simpa using hk
    refine ⟨hj', hk', ?_⟩
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk', List.getElem_ofFn,
      List.getElem_ofFn]
    exact hf.2.2 ⟨p.1, hj⟩ ⟨p.2, hk⟩ hp

private theorem compactTimes {n : ℕ} (σ : Fin n → ℕ) :
    ∃ τ : Fin n → ℕ, (∀ j, τ j < n ∧ τ j ≤ σ j) ∧ ∀ j k, σ j < σ k → τ j < τ k := by
  let used := Finset.univ.image σ
  let e := used.orderIsoOfFin rfl
  let val (j : Fin n) : used := ⟨σ j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have lower (k : ℕ) (hk : k < used.card) : k ≤ (e ⟨k, hk⟩).val := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < used.card := by omega
      have h := e.strictMono (show (⟨k, hk'⟩ : Fin used.card) < ⟨k + 1, hk⟩ from
        Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt ((ih hk').trans_lt h)
  refine ⟨fun j => (e.symm (val j)).val, fun j => ⟨?_, ?_⟩, fun j k hjk => ?_⟩
  · apply (e.symm (val j)).isLt.trans_le
    simpa [used] using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := σ)
  · simpa only [Fin.eta, e.apply_symm_apply] using lower _ (e.symm (val j)).isLt
  · exact e.symm.strictMono (show val j < val k from hjk)

/-! ### The tardiness allowances -/

private def Costs (i : Input) (S : Pairs) (T : List ℕ) : Prop :=
  S.length = i.2.length ∧ T.length = i.2.length ∧
    (∀ j < i.2.length, (slot S j).2 + 1 ≤ i.2.getD j 0 + T.getD j 0) ∧ T.sum ≤ i.1.1.2.2

private theorem sum_operations {i : Input} (hw : BaseWellFormed i) (σ : Job i → ℕ) :
    (∑ t : Operation i.1.1, (σ t.1 + opLength i.1.1 t - dueDate i t.1)) =
      ∑ j : Job i, (σ j + 1 - dueDate i j) := by
  simp only [unit hw]
  exact Equiv.sum_comp (operationEquiv hw) (fun j => σ j + 1 - dueDate i j)

private theorem sound {i : Input} {S R : Pairs} {T : List ℕ} (hg : good (asMakespan i) S R)
    (hc : Costs i S T) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible i := by
  obtain ⟨hw, hS, hf⟩ := fits_of_good hg
  obtain ⟨hD, hT, hcost, hbudget⟩ := hc
  have hd := hD.symm.trans hS
  obtain ⟨hs, hp⟩ := (fits_iff hw).mp hf
  refine ⟨⟨hw, hd⟩, fun t => (slot S t.1).1, fun t => (slot S t.1).2, hs, hp, ?_⟩
  rw [sum_operations hw (fun j => (slot S j).2), ← List.sum_ofFn]
  refine (List.Forall₂.sum_le_sum (List.forall₂_iff_get.mpr ⟨?_, ?_⟩)).trans hbudget
  · rw [List.length_ofFn, hT, hd]
  · intro j hj ht
    rw [List.get_ofFn]
    have hj' : j < i.2.length := hT ▸ ht
    have h := hcost j hj'
    rw [List.getD_eq_getElem _ _ ht] at h
    change (slot S j).2 + 1 - i.2.getD j 0 ≤ T[j]
    omega

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesUnitChainsTardinessFeasible i) :
    ∃ S T, good (asMakespan i) S (table i.1.1.2.1.length i.1.2) ∧ Costs i S T ∧
      T.length = i.2.length ∧ ∀ t ∈ T, t ≤ i.2.length := by
  obtain ⟨a, σ, hs, hp, hB⟩ := hf
  let e := operationEquiv hw.1
  let f (j : Job i) := (a (e.symm j), σ (e.symm j))
  have atOp (t : Operation i.1.1) : e.symm t.1 = t := e.symm_apply_apply t
  have hF : Fits i f := (fits_iff hw.1).mpr (by simpa only [f, atOp] using And.intro hs hp)
  obtain ⟨τ, hτ, ht⟩ := compactTimes (fun j => (f j).2)
  let g (j : Job i) := ((f j).1, τ j)
  have hg : Fits i g := by
    refine ⟨hF.1, ?_, fun j k hjk => ht j k (hF.2.2 j k hjk)⟩
    intro j k h
    apply hF.2.1
    refine Prod.ext (show (g j).1 = (g k).1 from congrArg Prod.fst h) ?_
    exact le_antisymm (le_of_not_gt fun hjk => (ht k j hjk).ne (congrArg Prod.snd h).symm)
      (le_of_not_gt fun hjk => (ht j k hjk).ne (congrArg Prod.snd h))
  let cost (j : Job i) := τ j + 1 - dueDate i j
  have hS : (List.ofFn g).length = i.2.length := List.length_ofFn.trans hw.2.symm
  have hT : (List.ofFn cost).length = i.2.length := List.length_ofFn.trans hw.2.symm
  refine ⟨List.ofFn g, List.ofFn cost, good_of_fits hw.1 hg (fun j => hw.2.symm ▸ (hτ j).1),
    ⟨hS, hT, ?_, ?_⟩, hT, ?_⟩
  · intro j hj
    let k : Job i := ⟨j, hw.2 ▸ hj⟩
    have hSj : j < (List.ofFn g).length := hS.symm ▸ hj
    have hTj : j < (List.ofFn cost).length := hT.symm ▸ hj
    simp only [slot, List.getD_eq_getElem _ _ hSj, List.getD_eq_getElem _ _ hTj, List.getElem_ofFn]
    change τ k + 1 ≤ i.2.getD j 0 + (τ k + 1 - i.2.getD j 0)
    omega
  · rw [List.sum_ofFn]
    have hB' : (∑ j : Job i, ((f j).2 + 1 - dueDate i j)) ≤ i.1.1.2.2 := by
      rw [← sum_operations hw.1]
      simpa only [f, atOp] using hB
    exact (Finset.sum_le_sum fun j _ =>
      Nat.sub_le_sub_right (Nat.succ_le_succ (hτ j).2) _).trans hB'
  · intro t ht'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht'
    exact (Nat.sub_le _ _).trans (hw.2.symm ▸ (hτ j).1)

/-! ### Raw verifier and its polynomial-time bound -/

private def binaryLength (b : Bits) : Bits := encodeNat b.length

private theorem polyBinaryLength : IsPolyTime binaryLength := by
  convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 1
  funext x
  change encodeNat x.length = firstFrame (delimit (encodeNat x.length))
  rw [← List.append_nil (delimit (encodeNat x.length)), firstFrame_delimit]

private def jobsCount (d : Bits) : Bits := binaryLength (marks [true] d)

private theorem polyJobsCount : IsPolyTime jobsCount :=
  (polyBlocks [] (fun _ => []) (fun _ => [true])).comp polyBinaryLength

private theorem marks_length {b : Bits} {l : List ℕ} (h : bitDecode b = some l) :
    (marks [true] b).length = l.length := by
  change (undelimitBlocks b).bind (List.mapM bitDecode) = some l at h
  obtain ⟨ps, hp, hl⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hp, marks_frames, ← length_eq_of_mapM_eq_some bitDecode hl]
  simp

private def rawMakespan (x : Bits) : Bits :=
  let m := firstFrame (firstFrame x)
  pack (pack (firstFrame m) (pack (firstFrame (afterFrame m)) (jobsCount (afterFrame x))))
    (afterFrame (firstFrame x))

private theorem polyRawMakespan : IsPolyTime rawMakespan :=
  let F := polyFirstFrame
  let A := polyAfterFrame
  let M := F.comp F
  polyPack (polyPack (M.comp F) (polyPack ((M.comp A).comp F) (A.comp polyJobsCount))) (F.comp A)

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α} {b : β} {p r : Bits} (hp : bitDecode p = some a) (hr : bitDecode r = some b) :
    bitDecode (pack p r) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hp, hr]

private theorem rawMakespan_decodes {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    bitDecode (rawMakespan x) = some (asMakespan i) := by
  obtain ⟨hb, hd⟩ := decode_pair_fields hx
  obtain ⟨hm, he⟩ := decode_pair_fields hb
  obtain ⟨hc, hjk⟩ := decode_pair_fields hm
  obtain ⟨hj, _⟩ := decode_pair_fields hjk
  have hn : bitDecode (jobsCount (afterFrame x)) = some i.2.length := by
    unfold jobsCount binaryLength
    rw [marks_length hd]
    exact bitDecode_bitEncode _
  exact decode_pack (decode_pack hc (decode_pack hj hn)) he

private def failure (u c : Bits) : Bits :=
  let j := binaryLength u
  let s := decodeNat (afterFrame (frameAt j (firstFrame c)))
  let d := decodeNat (frameAt j (firstFrame (afterFrame c)))
  let t := decodeNat (frameAt j (afterFrame (afterFrame c)))
  if s + 1 ≤ d + t then [] else [true]

private theorem polyFailure : IsPolyTime fun x => failure (firstFrame x) (afterFrame x) := by
  have j := polyFirstFrame.comp polyBinaryLength
  have F := polyAfterFrame.comp polyFirstFrame
  have A := polyAfterFrame.comp polyAfterFrame
  have s := (polyFrameAt j F).comp polyAfterFrame
  have d := polyFrameAt j (A.comp polyFirstFrame)
  have t := polyFrameAt j (A.comp polyAfterFrame)
  have h := polyNatLt (polyEncodeAdd d t) (polyEncodeAdd s (polyConst [true]))
  convert polyIte (polyNotB h) (polyConst []) (polyConst [true]) using 2 with x
  simp only [failure, Function.comp_apply, decode_encodeNat, show decodeNat [true] = 1 from rfl,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

private def sumPayload (t : Bits) : Bits := firstFrame (Partition.reduceToSubsetSum t)

private theorem polySumPayload : IsPolyTime sumPayload :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem sumPayload_decode {t : Bits} {T : List ℕ} (ht : bitDecode t = some T) :
    decodeNat (sumPayload t) = T.sum := by
  simp [sumPayload, Partition.reduceToSubsetSum, ht, Cslib.Complexity.Karp.encodeSS,
    decode_encodeNat]

private def checkCosts (s d t k : Bits) : Bool :=
  frameCountEq (jobsCount d) s && frameCountEq (jobsCount d) t &&
    ((List.range (marks [true] d).length).flatMap fun j =>
      failure (List.replicate j false) (pack s (pack d t))).isEmpty &&
    !decide (decodeNat k < decodeNat (sumPayload t))

private theorem polyCosts {S D T K : Bits → Bits} (hS : IsPolyTime S) (hD : IsPolyTime D)
    (hT : IsPolyTime T) (hK : IsPolyTime K) :
    IsPolyTime fun x => checkCosts (S x) (D x) (T x) (K x) := by
  have count := hD.comp polyJobsCount
  have scan := polyTabulate (hD.comp (polyBlocks [] (fun _ => []) (fun _ => [true])))
    (polyPack hS (polyPack hD hT)) polyFailure
  exact combine Bool.and (combine Bool.and
    (combine Bool.and (polyFrameCountEq count hS) (polyFrameCountEq count hT))
    (scan.comp polyIsEmpty)) (polyNotB (polyNatLt hK (hT.comp polySumPayload)))

private theorem checkCosts_iff {s d t k : Bits} {i : Input} {S : Pairs} {T : List ℕ}
    (hs : bitDecode s = some S) (hd : bitDecode d = some i.2) (ht : bitDecode t = some T)
    (hk : bitDecode k = some i.1.1.2.2) : checkCosts s d t k = true ↔ Costs i S T := by
  simp only [checkCosts, Costs, Bool.and_eq_true, frameCountEq_decode hs, frameCountEq_decode ht,
    decide_eq_true_eq, jobsCount, binaryLength, decode_encodeNat, marks_length hd, List.isEmpty_iff,
    List.flatMap_eq_nil_iff, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    sumPayload_decode ht, Option.some.inj hk, and_assoc]
  refine and_congr_right fun hS => and_congr_right fun hT => and_congr_left fun _ => ?_
  refine forall_congr' fun j => imp_congr_right fun hj => ?_
  have hs' := frameAt_decode (j := encodeNat j) hs (by rw [decode_encodeNat, hS]; exact hj)
  have hd' := frameAt_decode (j := encodeNat j) hd (by rwa [decode_encodeNat])
  have ht' := frameAt_decode (j := encodeNat j) ht (by rw [decode_encodeNat, hT]; exact hj)
  have hSj : j < S.length := hS.symm ▸ hj
  have hTj : j < T.length := hT.symm ▸ hj
  simp only [decode_encodeNat] at hs' hd' ht'
  simp only [failure, binaryLength, List.length_replicate, firstFrame_delimit, afterFrame_delimit,
    Option.some.inj (decode_pair_fields hs').2, Option.some.inj hd', Option.some.inj ht', slot,
    List.getD_eq_getElem _ _ hSj, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hTj]
  split <;> simp_all

private def budgetBits (x : Bits) : Bits := afterFrame (afterFrame (firstFrame (firstFrame x)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw (rawMakespan q.1) (firstFrame q.2) &&
    checkCosts (firstFrame (firstFrame q.2)) (afterFrame q.1) (afterFrame q.2) (budgetBits q.1)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := polyFirstFrame.comp hu
  have W := polyAfterFrame.comp hu
  have M := X.comp polyRawMakespan
  have C := W.comp polyFirstFrame
  have K : IsPolyTime fun s => budgetBits (firstFrame s |> unframeBits) :=
    (((X.comp polyFirstFrame).comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame
  have hi : PolyDecodable Input := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hw : PolyDecodable Certificate := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hi _ X) (hw _ W))
    (polyCheck M C)) (polyCosts (C.comp polyFirstFrame) (X.comp polyAfterFrame)
      (W.comp polyAfterFrame) K)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = pack (bitEncode x) (bitEncode w) := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

private theorem verify_iff {x w : Bits} {i : Input} {S R : Pairs} {T : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some ((S, R), T)) :
    verify (x, w) = true ↔ firstFrame (firstFrame w) = bitEncode S ∧
      good (asMakespan i) S R ∧ Costs i S T := by
  obtain ⟨hsr, ht⟩ := decode_pair_fields hw
  obtain ⟨hs, _⟩ := decode_pair_fields hsr
  obtain ⟨hm, hd⟩ := decode_pair_fields hx
  have hk : bitDecode (budgetBits x) = some i.1.1.2.2 :=
    (decode_pair_fields (decode_pair_fields (decode_pair_fields hm).1).2).2
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    checkRaw_iff (rawMakespan_decodes hx) hsr, checkCosts_iff hs hd ht hk, and_assoc]

/-! ### Certificate length and NP membership -/

private theorem costs_length {x : Bits} {i : Input} (hx : bitDecode x = some i) {T : List ℕ}
    (hl : T.length = i.2.length) (hb : ∀ t ∈ T, t ≤ i.2.length) :
    (bitEncode T).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) := by
  have hn := decoded_snd_list_length_le hx
  exact bounded_nat_list_encode_length_le T _ (by omega) (fun t ht => by have := hb t ht; omega)

/-- **`PMPM2|chains; p_i=1|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesUnitChainsTardiness_mem_NP :
    multipurposeParallelTwoMachinesUnitChainsTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨p, hp⟩ := polyRawMakespan.length_bound
  let q : Polynomial ℕ := Polynomial.X + 1
  refine ⟨Polynomial.C 2 * budget.comp p + 1 + q * (Polynomial.C 2 * q + 1), verify,
    polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [multipurposeParallelTwoMachinesUnitChainsTardinessDec, hx, verify]
  | some i =>
    simp only [multipurposeParallelTwoMachinesUnitChainsTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨S, T, hg, hc, hL, hT⟩ := complete hw hf
      let R := table i.1.1.2.1.length i.1.2
      refine ⟨bitEncode ((S, R), T), ?_, ?_⟩
      · have h := (short (rawMakespan_decodes hx) hg).trans (TM2Composition.eval_mono budget (hp x))
        change (pack (bitEncode (S, R)) (bitEncode T)).length ≤ _
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_X, q]
        exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1)
          (costs_length hx hL hT)
      · refine (verify_iff hx (bitDecode_bitEncode ((S, R), T))).mpr ⟨?_, hg, hc⟩
        change firstFrame (firstFrame (pack (pack (bitEncode S) (bitEncode R)) (bitEncode T))) = _
        rw [firstFrame_delimit, firstFrame_delimit]
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨⟨S, R⟩, T⟩ := c
        obtain ⟨_, hg, hc⟩ := (verify_iff hx hw).mp hv
        exact sound hg hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsTardiness
