/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Membership in NP for the two-machine unit robot flow shop

This module proves `robotFlowShopUnitWeightedTardiness_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)

section Helpers

open Finset

private def occupied {n : ℕ} (t : Fin n → ℕ) (σ : Fin 2 → Fin n → ℕ)
    (ρ : Fin n → ℕ) : Finset ℕ :=
  (univ.biUnion fun j => {σ 0 j, σ 1 j}) ∪
    (univ.biUnion fun j => Ico (ρ j) (ρ j + t j))

private def compress (U : Finset ℕ) (s : ℕ) : ℕ :=
  (U ∩ range s).card

private theorem compress_le_time (U : Finset ℕ) (s : ℕ) : compress U s ≤ s := by
  simpa [compress] using card_le_card (inter_subset_right : U ∩ range s ⊆ range s)

private theorem compress_le_card (U : Finset ℕ) (s : ℕ) : compress U s ≤ U.card :=
  card_le_card inter_subset_left

private theorem compress_add_le {U : Finset ℕ} {s d e : ℕ} (h : s + d ≤ e)
    (hU : Ico s (s + d) ⊆ U) : compress U s + d ≤ compress U e := by
  have hd : Disjoint (U ∩ range s) (Ico s (s + d)) := by
    rw [disjoint_left]
    intro k hk hl
    have hk' := mem_range.mp (mem_inter.mp hk).2
    have hl' := (mem_Ico.mp hl).1
    omega
  have hs : (U ∩ range s) ∪ Ico s (s + d) ⊆ U ∩ range e := by
    intro k hk
    rcases mem_union.mp hk with hk | hk
    · obtain ⟨hkU, hklt⟩ := mem_inter.mp hk
      exact mem_inter.mpr ⟨hkU, mem_range.mpr (by have := mem_range.mp hklt; omega)⟩
    · exact mem_inter.mpr ⟨hU hk, mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hk).2 h)⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd, Nat.card_Ico] at hc
  simpa [compress] using hc

private theorem occupied_card_le {n : ℕ} (t : Fin n → ℕ) (σ : Fin 2 → Fin n → ℕ)
    (ρ : Fin n → ℕ) : (occupied t σ ρ).card ≤ 2 * n + ∑ j, t j := by
  unfold occupied
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_biUnion_le.trans ?_
    calc
      (∑ j : Fin n, ({σ 0 j, σ 1 j} : Finset ℕ).card) ≤ ∑ _j : Fin n, 2 := by
        exact sum_le_sum fun j _ => (card_insert_le _ _).trans (by simp)
      _ = 2 * n := by simp [Nat.mul_comm]
  · exact card_biUnion_le.trans (by simp [Nat.card_Ico])

private theorem compress_schedule {n : ℕ} {t : Fin n → ℕ} {σ : Fin 2 → Fin n → ℕ}
    {ρ : Fin n → ℕ} (h : IsUnitRobotFlowShopSchedule t σ ρ) :
    IsUnitRobotFlowShopSchedule t (fun m j => compress (occupied t σ ρ) (σ m j))
      (fun j => compress (occupied t σ ρ) (ρ j)) := by
  let U := occupied t σ ρ
  have hm (m : Fin 2) (j : Fin n) : Ico (σ m j) (σ m j + 1) ⊆ U := by
    intro k hk
    have he : k = σ m j := by have := mem_Ico.mp hk; omega
    subst k
    apply mem_union_left
    refine mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl <;> simp
  have hr (j : Fin n) : Ico (ρ j) (ρ j + t j) ⊆ U := by
    intro k hk
    exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, hk⟩)
  have hp (j : Fin n) :
      compress U (σ 0 j) + 1 ≤ compress U (ρ j) ∧
        compress U (ρ j) + t j ≤ compress U (σ 1 j) :=
    ⟨compress_add_le (h.2.1 j).1 (hm 0 j), compress_add_le (h.2.1 j).2 (hr j)⟩
  refine ⟨⟨?_, ?_⟩, hp, ?_⟩
  · intro m
    have hsep (j k : Fin n) (hjk : σ m j < σ m k) :
        compress U (σ m j) + 1 ≤ compress U (σ m k) :=
      compress_add_le ((h.1.1 m).2 k j hjk) (hm m j)
    constructor
    · intro j k he
      apply (h.1.1 m).1
      rcases lt_trichotomy (σ m j) (σ m k) with hlt | heq | hgt
      · have := hsep j k hlt
        change compress U (σ m j) = compress U (σ m k) at he
        omega
      · exact heq
      · have := hsep k j hgt
        change compress U (σ m j) = compress U (σ m k) at he
        omega
    · intro j k hlt
      have hjk : σ m k < σ m j := by
        by_contra! hle
        change compress U (σ m k) < compress U (σ m j) at hlt
        have hmono : compress U (σ m j) ≤ compress U (σ m k) := by
          apply card_le_card
          intro x hx
          obtain ⟨hxU, hxj⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨hxU, range_mono hle hxj⟩
        omega
      exact hsep k j hjk
  · intro j
    have := hp j
    change compress U (σ 0 j) + 1 + t j ≤ compress U (σ 1 j)
    omega
  · intro j k hjk
    exact (h.2.2 j k hjk).imp (fun hl => compress_add_le hl (hr j))
      (fun hr' => compress_add_le hr' (hr k))

private theorem feasible_bounded (i : RobotFlowShopUnitWeightedTardinessInstance)
    (h : RobotFlowShopUnitWeightedTardinessFeasible i) :
    ∃ σ : Fin 2 → Job i → ℕ, ∃ ρ : Job i → ℕ,
      IsUnitRobotFlowShopSchedule (transportTime i) σ ρ ∧
      (∑ j, weight i j * (σ 1 j + 1 - dueDate i j)) ≤ i.2 ∧
      (∀ m j, σ m j ≤ 2 * i.1.length + ∑ k, transportTime i k) ∧
      (∀ j, ρ j ≤ 2 * i.1.length + ∑ k, transportTime i k) := by
  obtain ⟨σ, ρ, hs, ht⟩ := h
  let U := occupied (transportTime i) σ ρ
  have hc (s : ℕ) : compress U s ≤ 2 * i.1.length + ∑ k, transportTime i k :=
    (compress_le_card U s).trans (occupied_card_le _ _ _)
  refine ⟨fun m j => compress U (σ m j), fun j => compress U (ρ j),
    compress_schedule hs, ?_, fun m j => hc (σ m j), fun j => hc (ρ j)⟩
  exact (sum_le_sum fun j _ => Nat.mul_le_mul_left _
    (Nat.sub_le_sub_right (Nat.add_le_add_right (compress_le_time U (σ 1 j)) 1) _)).trans ht

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Partition (reduceToSubsetSum)

private abbrev Bits := List Bool

private def frames (xs : List Bits) : Bits := (xs.map delimit).flatten

private theorem frames_cons (x : Bits) (xs : List Bits) :
    frames (x :: xs) = delimit x ++ frames xs := rfl

private def sumBits (x : Bits) : Bits := firstFrame (reduceToSubsetSum x)

private theorem polySumBits : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem sumBits_frames (ps : List Bits) :
    sumBits (frames ps) = encodeNat (ps.map decodeNat).sum := by
  have h : bitDecode (α := List ℕ) (frames ps) = some (ps.map decodeNat) := by
    rw [decode_list_nat, frames, undelimitBlocks_flatten_delimit]
    rfl
  rw [sumBits, reduceToSubsetSum, h]
  simp [Cslib.Complexity.Karp.encodeSS]

private def addBits (a b : Bits) : Bits := sumBits (delimit a ++ delimit b)

private theorem polyAddBits {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => addBits (a x) (b x) :=
  (polyAppend (ha.comp polyDelimit) (hb.comp polyDelimit)).comp polySumBits

@[simp] private theorem addBits_value (a b : Bits) :
    decodeNat (addBits a b) = decodeNat a + decodeNat b := by
  have h : frames [a, b] = delimit a ++ delimit b := by simp [frames]
  rw [addBits, ← h, sumBits_frames, decode_encodeNat]
  simp

private theorem polyId : IsPolyTime (id : Bits → Bits) := by
  let step (_ : Unit) (b : Bool) : Unit × Bits := ((), [b])
  have h : scan step (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, step, ih]
  rw [← h]
  exact polyScan _ _ _

private def eqBits (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)
private def ltBits (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)
private def leBits (a b : Bits) : Bool := !ltBits b a

@[simp] private theorem eqBits_true (a b : Bits) :
    eqBits a b = true ↔ decodeNat a = decodeNat b := by simp [eqBits]

@[simp] private theorem leBits_true (a b : Bits) :
    leBits a b = true ↔ decodeNat a ≤ decodeNat b := by simp [leBits, ltBits]

private def mulStep (a x y : Bits) : Bool :=
  let w := firstFrame x
  let p := afterFrame x
  let w₂ := addBits (firstFrame y) (firstFrame y)
  let p₂ := addBits (afterFrame y) (afterFrame y)
  if eqBits w w₂ then eqBits p p₂
  else eqBits w (addBits w₂ [true]) && eqBits p (addBits p₂ a)

private def zeroPair : Bits := bitEncode ((0, 0) : ℕ × ℕ)

private def mulOK (a w trace : Bits) : Bool :=
  eqBits w (firstFrame (firstFrame trace)) &&
    all2 mulStep a trace (afterFrame trace ++ delimit zeroPair)

private theorem polyPairStep : IsPolyTime fun x =>
    mulStep (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  unfold mulStep eqBits
  dsimp only
  solve
    | repeat first
      | apply polyIteB
      | apply IsPolyTime.combine Bool.and
      | apply polyNatEq
      | apply polyAddBits
      | apply IsPolyTime.comp _ polyFirstFrame
      | apply IsPolyTime.comp _ polyAfterFrame
      | apply polyConst
      | exact polyId

private theorem polyMulOK {a w t : Bits → Bits} (ha : IsPolyTime a)
    (hw : IsPolyTime w) (ht : IsPolyTime t) :
    IsPolyTime fun x => mulOK (a x) (w x) (t x) := by
  unfold mulOK eqBits
  exact IsPolyTime.combine Bool.and (polyNatEq hw ((ht.comp polyFirstFrame).comp polyFirstFrame))
    (polyAll2 polyPairStep ha ht (polyAppend (ht.comp polyAfterFrame)
      (polyConst (delimit zeroPair))))

private theorem mulStep_spec (a x y : Bits) :
    mulStep a x y = true ↔
      (decodeNat (firstFrame x) = 2 * decodeNat (firstFrame y) ∧
        decodeNat (afterFrame x) = 2 * decodeNat (afterFrame y)) ∨
      (decodeNat (firstFrame x) = 2 * decodeNat (firstFrame y) + 1 ∧
        decodeNat (afterFrame x) = 2 * decodeNat (afterFrame y) + decodeNat a) := by
  unfold mulStep
  dsimp only
  have hOne : decodeNat [true] = 1 := rfl
  split
  · have he := (eqBits_true _ _).mp ‹_›
    simp only [addBits_value] at he
    simp only [eqBits_true, addBits_value]
    omega
  · have hn : decodeNat (firstFrame x) ≠ 2 * decodeNat (firstFrame y) := by
      intro he
      apply ‹¬ _›
      simp only [eqBits_true, addBits_value]
      omega
    simp only [Bool.and_eq_true, eqBits_true, addBits_value, hOne]
    omega

private theorem all2_chain (P : Bits → Bits → Bits → Bool) (c z : Bits)
    (x : Bits) (xs : List Bits) :
    all2 P c (frames (x :: xs)) (frames (xs ++ [z])) =
      ((List.zip (x :: xs) (xs ++ [z])).all fun p => P c p.1 p.2) := by
  rw [frames, frames, all2_frames]
  simp

private theorem mulChain_sound (a : Bits) (x : Bits) (xs : List Bits)
    (h : ((x :: xs).zip (xs ++ [zeroPair])).all (fun p => mulStep a p.1 p.2) = true) :
    decodeNat (afterFrame x) = decodeNat (firstFrame x) * decodeNat a := by
  induction xs generalizing x with
  | nil =>
    have hs : mulStep a x zeroPair = true := by simpa using h
    have h0 : decodeNat (firstFrame zeroPair) = 0 := rfl
    have h1 : decodeNat (afterFrame zeroPair) = 0 := rfl
    rcases (mulStep_spec _ _ _).mp hs with ⟨hw, hp⟩ | ⟨hw, hp⟩ <;>
      simp_all
  | cons y ys ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have hy := ih y h.2
    rcases (mulStep_spec _ _ _).mp h.1 with ⟨hw, hp⟩ | ⟨hw, hp⟩ <;>
      rw [hw, hp, hy] <;> simp [Nat.add_mul, Nat.mul_assoc]

private theorem mulOK_sound {a w trace : Bits} (h : mulOK a w trace = true) :
    decodeNat (afterFrame (firstFrame trace)) = decodeNat w * decodeNat a := by
  simp only [mulOK, Bool.and_eq_true] at h
  obtain ⟨hw, ht⟩ := h
  have hs : (undelimitBlocks trace).isSome = true := by
    cases hd : undelimitBlocks trace <;> simp_all [all2]
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp hs
  have he := blocks_decode_sound hxs
  change trace = frames xs at he
  subst trace
  cases xs with
  | nil =>
    have hn : all2 mulStep a (frames []) (afterFrame (frames []) ++ delimit zeroPair) =
        false := rfl
    rw [hn] at ht
    contradiction
  | cons x xs =>
    rw [frames_cons, firstFrame_delimit, eqBits_true] at hw
    rw [show afterFrame (frames (x :: xs)) = frames xs by simp [frames_cons]] at ht
    rw [show frames xs ++ delimit zeroPair = frames (xs ++ [zeroPair]) by
      simp [frames]] at ht
    rw [all2_chain] at ht
    simpa [frames_cons, ← hw] using mulChain_sound a x xs ht

private def rowIndex (x : Bits) : Bits := firstFrame x
private def firstStart (x : Bits) : Bits := firstFrame (afterFrame x)
private def robotStart (x : Bits) : Bits := firstFrame (afterFrame (afterFrame x))
private def lastStart (x : Bits) : Bits :=
  firstFrame (afterFrame (afterFrame (afterFrame x)))
private def rowLate (x : Bits) : Bits :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))
private def rowTotal (x : Bits) : Bits :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x)))))
private def rowTransport (x : Bits) : Bits :=
  firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))))
private def rowTrace (x : Bits) : Bits :=
  afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame x))))))
private def rowCost (x : Bits) : Bits := afterFrame (firstFrame (rowTrace x))

private def one : Bits := [true]

private def lateOK (c d l : Bits) : Bool :=
  if leBits c d then eqBits l [] else eqBits (addBits d l) c

private theorem lateOK_spec (c d l : Bits) :
    lateOK c d l = true ↔ decodeNat l = decodeNat c - decodeNat d := by
  unfold lateOK
  have hz : decodeNat [] = 0 := rfl
  split
  · have hc := (leBits_true c d).mp ‹_›
    simp [hz, Nat.sub_eq_zero_of_le hc]
  · have hc : ¬ decodeNat c ≤ decodeNat d := fun h => ‹¬ leBits c d = true›
      ((leBits_true c d).mpr h)
    simp only [eqBits_true, addBits_value]
    omega

private def withinJob (_ : Bits) (job row : Bits) : Bool :=
  let t := firstFrame job
  let d := firstFrame (afterFrame job)
  let w := afterFrame (afterFrame job)
  let c := addBits (lastStart row) one
  eqBits (rowTransport row) t &&
    leBits (addBits (firstStart row) one) (robotStart row) &&
    leBits (addBits (robotStart row) t) (lastStart row) &&
    lateOK c d (rowLate row) &&
    mulOK (rowLate row) w (rowTrace row)

private theorem polyWithinJob : IsPolyTime fun x =>
    withinJob (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  unfold withinJob lateOK one leBits ltBits eqBits firstStart robotStart lastStart rowLate rowTrace
    rowTransport
  dsimp only
  solve
    | repeat first
      | apply polyMulOK
      | apply polyIteB
      | apply IsPolyTime.combine Bool.and
      | apply polyNotB
      | apply polyNatLt
      | apply polyNatEq
      | apply polyAddBits
      | apply IsPolyTime.comp _ polyFirstFrame
      | apply IsPolyTime.comp _ polyAfterFrame
      | apply polyConst
      | exact polyId

private def consecutive (_ : Bits) (x y : Bits) : Bool :=
  eqBits (rowIndex x) (addBits (rowIndex y) one) &&
    eqBits (rowTotal x) (addBits (rowCost x) (rowTotal y))

private theorem polyConsecutive : IsPolyTime fun x =>
    consecutive (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  unfold consecutive one eqBits rowIndex rowTotal rowCost rowTrace
  solve
    | repeat first
      | apply IsPolyTime.combine Bool.and
      | apply polyNatEq
      | apply polyAddBits
      | apply IsPolyTime.comp _ polyFirstFrame
      | apply IsPolyTime.comp _ polyAfterFrame
      | apply polyConst
      | exact polyId

private def rowChain (rows : Bits) : Bool :=
  rows.isEmpty || all2 consecutive [] rows (afterFrame rows ++ delimit [])

private theorem polyRowChain : IsPolyTime rowChain := by
  exact IsPolyTime.combine Bool.or polyIsEmpty
    (polyAll2 polyConsecutive (polyConst []) polyId
      (polyAppend polyAfterFrame (polyConst (delimit []))))

private def noConflict (y x : Bits) : Bool :=
  let tₓ := rowTransport x
  let tᵧ := rowTransport y
  eqBits (rowIndex x) (rowIndex y) ||
    ((ltBits (firstStart x) (firstStart y) || ltBits (firstStart y) (firstStart x)) &&
    (ltBits (lastStart x) (lastStart y) || ltBits (lastStart y) (lastStart x)) &&
    (leBits (addBits (robotStart x) tₓ) (robotStart y) ||
      leBits (addBits (robotStart y) tᵧ) (robotStart x)))

private theorem polyNoConflict : IsPolyTime fun s =>
    noConflict (firstFrame s) (afterFrame s) := by
  unfold noConflict rowIndex firstStart lastStart robotStart rowTransport leBits ltBits eqBits
  dsimp only
  solve
    | repeat first
      | apply IsPolyTime.combine Bool.and
      | apply IsPolyTime.combine Bool.or
      | apply polyNotB
      | apply polyNatLt
      | apply polyNatEq
      | apply polyAddBits
      | apply IsPolyTime.comp _ polyFirstFrame
      | apply IsPolyTime.comp _ polyAfterFrame
      | exact polyId

private def allConflicts (rows : Bits) : Bool :=
  allF (fun ctx row => allF noConflict row ctx) rows rows

private theorem polyAllConflicts {rows : Bits → Bits} (hr : IsPolyTime rows) :
    IsPolyTime fun x => allConflicts (rows x) :=
  by
    have h : IsPolyTime fun s => allF noConflict (afterFrame s) (firstFrame s) :=
      polyAllF (P := noConflict) polyNoConflict polyAfterFrame polyFirstFrame
    exact polyAllF (P := fun ctx row => allF noConflict row ctx) h hr hr

private def verifyRaw (x w : Bits) : Bool :=
  let jobs := firstFrame x
  (bitDecode (α := RobotFlowShopUnitWeightedTardinessInstance) x).isSome &&
    all2 withinJob [] jobs w && rowChain w &&
    leBits (rowTotal (firstFrame w)) (afterFrame x) && allConflicts w

private theorem polyVerifyRaw :
    IsPolyTime fun s => verifyRaw (firstFrame s) (afterFrame s) := by
  unfold verifyRaw leBits ltBits rowTotal
  dsimp only
  solve
    | repeat first
      | apply IsPolyTime.combine Bool.and
      | apply polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat
      | apply polyAll2 polyWithinJob
      | apply polyAllConflicts
      | apply polyNotB
      | apply polyNatLt
      | apply IsPolyTime.comp _ polyRowChain
      | apply IsPolyTime.comp _ polyFirstFrame
      | apply IsPolyTime.comp _ polyAfterFrame
      | apply polyConst
      | exact polyId

private theorem frame_value {b : Bits} {v : ℕ} (h : bitDecode b = some v) :
    decodeNat b = v := Option.some.inj h

private theorem withinJob_sound {job row : Bits} {j : ℕ × ℕ × ℕ}
    (hj : bitDecode job = some j) (h : withinJob [] job row = true) :
    decodeNat (rowTransport row) = j.1 ∧
    decodeNat (firstStart row) + 1 ≤ decodeNat (robotStart row) ∧
    decodeNat (robotStart row) + j.1 ≤ decodeNat (lastStart row) ∧
    decodeNat (rowCost row) =
      j.2.2 * (decodeNat (lastStart row) + 1 - j.2.1) := by
  obtain ⟨ht, hr⟩ := decode_pair_fields hj
  obtain ⟨hd, hw⟩ := decode_pair_fields hr
  have hOne : decodeNat one = 1 := rfl
  simp only [withinJob, Bool.and_eq_true, eqBits_true, leBits_true, addBits_value, lateOK_spec,
    frame_value ht, frame_value hd, hOne] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  exact ⟨h₁, h₂, h₃, by simpa [rowCost, frame_value hw, h₄] using mulOK_sound h₅⟩

private theorem consecutive_spec (x y : Bits) :
    consecutive [] x y = true ↔
    decodeNat (rowIndex x) = decodeNat (rowIndex y) + 1 ∧
    decodeNat (rowTotal x) = decodeNat (rowCost x) + decodeNat (rowTotal y) := by
  have hOne : decodeNat one = 1 := rfl
  simp [consecutive, hOne]

private theorem frames_append (xs ys : List Bits) :
    frames (xs ++ ys) = frames xs ++ frames ys := by simp [frames]

private theorem rowChain_cons (x : Bits) (xs : List Bits) :
    rowChain (frames (x :: xs)) =
      ((List.zip (x :: xs) (xs ++ [[]])).all fun p => consecutive [] p.1 p.2) := by
  have h : (delimit x ++ frames xs).isEmpty = false := by cases x <;> rfl
  simp only [rowChain, frames_cons, h, Bool.false_or, afterFrame_delimit]
  rw [show frames xs ++ delimit [] = frames (xs ++ [[]]) by simp [frames]]
  exact all2_chain _ _ _ _ _

private theorem rowChain_sound (xs : List Bits) (h : rowChain (frames xs) = true) :
    decodeNat (rowTotal (firstFrame (frames xs))) = (xs.map fun x => decodeNat (rowCost x)).sum ∧
    ∀ j : Fin xs.length, decodeNat (rowIndex (xs.get j)) = xs.length - j.val := by
  induction xs with
  | nil =>
    constructor
    · rfl
    · intro j
      exact Fin.elim0 j
  | cons x xs ih =>
    rw [rowChain_cons] at h
    cases xs with
    | nil =>
      have hs := (consecutive_spec x []).mp (by simpa using h)
      have h₀ : decodeNat (rowIndex []) = 0 := rfl
      have h₁ : decodeNat (rowTotal []) = 0 := rfl
      constructor
      · simpa [frames_cons, h₁] using hs.2
      · intro j
        have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
          apply Fin.ext
          have hk := j.isLt
          change j.val < 1 at hk
          exact Nat.lt_one_iff.mp hk
        subst j
        simpa [h₀] using hs.1
    | cons y ys =>
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      have hs := (consecutive_spec x y).mp h.1
      have hh := ih ((rowChain_cons y ys).trans h.2)
      constructor
      · have htotal : decodeNat (rowTotal y) =
            ((y :: ys).map fun x => decodeNat (rowCost x)).sum := by
          simpa only [frames_cons, firstFrame_delimit] using hh.1
        simpa only [frames_cons, firstFrame_delimit, List.map_cons, List.sum_cons, hs.2]
          using congrArg (decodeNat (rowCost x) + ·) htotal
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · change decodeNat (rowIndex x) = (x :: y :: ys).length - 0
          have hy : decodeNat (rowIndex y) = (y :: ys).length := by
            simpa using hh.2 ⟨0, by simp⟩
          rw [hs.1, hy]
          simp
        · change decodeNat (rowIndex ((y :: ys).get k)) =
            (x :: y :: ys).length - (k.val + 1)
          simpa using hh.2 k

private theorem parseRows {x w : Bits} {i : RobotFlowShopUnitWeightedTardinessInstance}
    (hd : bitDecode x = some i) (h : verifyRaw x w = true) :
    ∃ rs : List Bits, w = frames rs ∧ ∃ hl : rs.length = i.1.length,
      (∀ j : Job i, let r := rs.get (Fin.cast hl.symm j)
        decodeNat (rowTransport r) = transportTime i j ∧
        decodeNat (firstStart r) + 1 ≤ decodeNat (robotStart r) ∧
        decodeNat (robotStart r) + transportTime i j ≤ decodeNat (lastStart r) ∧
        decodeNat (rowCost r) = weight i j * (decodeNat (lastStart r) + 1 - dueDate i j)) ∧
      rowChain w = true ∧ decodeNat (rowTotal (firstFrame w)) ≤ i.2 ∧
      ∀ r ∈ rs, ∀ s ∈ rs, noConflict r s = true := by
  obtain ⟨hjobs, hb⟩ := decode_pair_fields hd
  simp only [verifyRaw, Bool.and_eq_true, hd, Option.isSome_some, true_and, leBits_true,
    frame_value hb] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = some i.1 at hjobs
  obtain ⟨js, hjs, hj⟩ := Option.bind_eq_some_iff.mp hjobs
  have hj' := List.mapM_eq_some_iff_forall₂.mp hj
  cases hws : undelimitBlocks w with
  | none => simp [all2, hjs, hws] at h₁
  | some rs =>
    have hw := blocks_decode_sound hws
    change w = frames rs at hw
    simp only [all2, hjs, hws, Bool.and_eq_true, decide_eq_true_eq] at h₁
    obtain ⟨hlen, hzip⟩ := h₁
    have hl : rs.length = i.1.length := hlen.symm.trans hj'.length_eq
    refine ⟨rs, hw, hl, ?_, h₂, h₃, ?_⟩
    · intro j
      have hjl : j.val < js.length := hj'.length_eq.symm ▸ j.isLt
      have hdj : bitDecode (js.get ⟨j.val, hjl⟩) = some (i.1.get j) :=
        (List.forall₂_iff_get.mp hj').2 j.val hjl j.isLt
      have hp := List.all_eq_true.mp hzip
        ((js.get ⟨j.val, hjl⟩), rs.get (Fin.cast hl.symm j)) (by
          apply List.mem_iff_getElem.mpr
          refine ⟨j.val, ?_, ?_⟩
          · simpa [List.length_zip, hlen] using (Fin.cast hl.symm j).isLt
          · simp [List.getElem_zip])
      exact withinJob_sound hdj hp
    · intro r hr s hs
      rw [allConflicts, allF, hws] at h₄
      have hh := List.all_eq_true.mp h₄ r hr
      rw [allF, hws] at hh
      exact List.all_eq_true.mp hh s hs

private theorem verifyRaw_sound {x w : Bits} (h : verifyRaw x w = true) :
    robotFlowShopUnitWeightedTardinessDec x = true := by
  cases hd : bitDecode (α := RobotFlowShopUnitWeightedTardinessInstance) x with
  | none => simp [verifyRaw, hd] at h
  | some i =>
    obtain ⟨rs, rfl, hl, hj, hchain, hcost, hsep⟩ := parseRows hd h
    obtain ⟨hsum, hindex⟩ := rowChain_sound rs hchain
    let row (j : Job i) := rs.get (Fin.cast hl.symm j)
    let a (j : Job i) := decodeNat (firstStart (row j))
    let b (j : Job i) := decodeNat (lastStart (row j))
    let r (j : Job i) := decodeNat (robotStart (row j))
    let σ (m : Fin 2) := if m = 0 then a else b
    have hs (j k : Job i) (hne : j ≠ k) :
        a j ≠ a k ∧ b j ≠ b k ∧
          (r j + transportTime i j ≤ r k ∨ r k + transportTime i k ≤ r j) := by
      have hne' : decodeNat (rowIndex (row j)) ≠ decodeNat (rowIndex (row k)) := by
        rw [hindex, hindex]
        have hj' := j.isLt
        have hk' := k.isLt
        intro he
        apply hne
        apply Fin.ext
        change rs.length - j.val = rs.length - k.val at he
        omega
      have hh := hsep (row k) (List.get_mem rs _) (row j) (List.get_mem rs _)
      simp only [noConflict, eqBits, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
        ltBits, leBits_true, addBits_value] at hh
      rcases hh with he | ⟨⟨ha, hb⟩, hr⟩
      · exact (hne' he).elim
      · refine ⟨?_, ?_, ?_⟩
        · dsimp [a]
          omega
        · dsimp [b]
          omega
        · have htj : decodeNat (rowTransport (row j)) = transportTime i j := (hj j).1
          have htk : decodeNat (rowTransport (row k)) = transportTime i k := (hj k).1
          simpa only [r, htj, htk] using hr
    have hpre (j : Job i) : a j + 1 ≤ r j ∧ r j + transportTime i j ≤ b j :=
      ⟨(hj j).2.1, (hj j).2.2.1⟩
    have hfeasible : RobotFlowShopUnitWeightedTardinessFeasible i := by
      refine ⟨σ, r, ⟨⟨?_, ?_⟩, ?_, fun j k hne => (hs j k hne).2.2⟩, ?_⟩
      · intro m
        constructor
        · intro j k he
          by_contra hne
          obtain ⟨ha, hb, -⟩ := hs j k hne
          by_cases hm : m = 0
          · exact ha (by simpa [σ, hm] using he)
          · exact hb (by simpa [σ, hm] using he)
        · intro j k hk
          exact Nat.succ_le_of_lt hk
      · intro j
        have := hpre j
        change a j + 1 + transportTime i j ≤ b j
        omega
      · intro j
        exact hpre j
      · change (∑ j, weight i j * (b j + 1 - dueDate i j)) ≤ i.2
        rw [hsum] at hcost
        refine le_trans (le_of_eq ?_) hcost
        calc
          (∑ j, weight i j * (b j + 1 - dueDate i j)) =
              ∑ j : Fin rs.length, decodeNat (rowCost (rs.get j)) := by
            apply Fintype.sum_equiv (Fin.castOrderIso hl.symm).toEquiv
            intro j
            exact (hj j).2.2.2.symm
          _ = (rs.map fun x => decodeNat (rowCost x)).sum := by
            rw [← List.sum_ofFn]
            change (List.ofFn ((fun x => decodeNat (rowCost x)) ∘ rs.get)).sum = _
            rw [← List.map_ofFn, List.ofFn_get]
    rw [robotFlowShopUnitWeightedTardinessDec, hd]
    simp only [decide_eq_true_eq]
    exact ⟨trivial, hfeasible⟩

private def productTrace (a w : ℕ) : ℕ → List Bits
  | 0 => [bitEncode (w, w * a)]
  | fuel + 1 => bitEncode (w, w * a) :: productTrace a (w / 2) fuel

private theorem trace_head (a w fuel : ℕ) :
    firstFrame (frames (productTrace a w fuel)) = bitEncode (w, w * a) := by
  cases fuel <;> simp [productTrace, frames_cons]

private theorem mulStep_encode {a w v : ℕ} (hv : v = w / 2) :
    mulStep (encodeNat a) (bitEncode (w, w * a)) (bitEncode (v, v * a)) = true := by
  rw [mulStep_spec]
  change
    (decodeNat (firstFrame (delimit (encodeNat w) ++ encodeNat (w * a))) = 2 *
      decodeNat (firstFrame (delimit (encodeNat v) ++ encodeNat (v * a))) ∧
      decodeNat (afterFrame (delimit (encodeNat w) ++ encodeNat (w * a))) = 2 *
      decodeNat (afterFrame (delimit (encodeNat v) ++ encodeNat (v * a)))) ∨
    (decodeNat (firstFrame (delimit (encodeNat w) ++ encodeNat (w * a))) = 2 *
      decodeNat (firstFrame (delimit (encodeNat v) ++ encodeNat (v * a))) + 1 ∧
      decodeNat (afterFrame (delimit (encodeNat w) ++ encodeNat (w * a))) = 2 *
      decodeNat (afterFrame (delimit (encodeNat v) ++ encodeNat (v * a))) +
        decodeNat (encodeNat a))
  simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  have h : w = 2 * v ∨ w = 2 * v + 1 := by omega
  rcases h with h | h
  · exact Or.inl ⟨h, by rw [h, Nat.mul_assoc]⟩
  · exact Or.inr ⟨h, by rw [h, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]⟩

private theorem productTrace_chain (a w fuel : ℕ) (hw : w < 2 ^ fuel) :
    all2 mulStep (encodeNat a) (frames (productTrace a w fuel))
      (afterFrame (frames (productTrace a w fuel)) ++ delimit zeroPair) = true := by
  have hs (ps : List Bits) : frames ps ++ delimit zeroPair = frames (ps ++ [zeroPair]) := by
    simp [frames]
  have he (p : Bits) (ps : List Bits) : afterFrame (frames (p :: ps)) = frames ps := by
    simp only [frames_cons, afterFrame_delimit]
  induction fuel generalizing w with
  | zero =>
    have hw' : w = 0 := by simp at hw; omega
    subst w
    rw [productTrace, he, hs, all2_chain]
    simpa [zeroPair] using mulStep_encode (a := a) (w := 0) (v := 0) rfl
  | succ fuel ih =>
    have hv : w / 2 < 2 ^ fuel := by rw [pow_succ] at hw; omega
    have hi := ih (w / 2) hv
    have hstep := mulStep_encode (a := a) (w := w) (v := w / 2) rfl
    cases h : productTrace a (w / 2) fuel with
    | nil =>
      cases fuel <;> simp [productTrace] at h
    | cons y ys =>
      have hy := trace_head a (w / 2) fuel
      rw [h, frames_cons, firstFrame_delimit] at hy
      subst y
      rw [h, he, hs, all2_chain] at hi
      rw [productTrace, h, he, hs, all2_chain]
      simpa [hstep] using hi

private def encodeRow (index a r b late total t : ℕ) (trace : List Bits) : Bits :=
  delimit (encodeNat index) ++ (delimit (encodeNat a) ++ (delimit (encodeNat r) ++
    (delimit (encodeNat b) ++ (delimit (encodeNat late) ++ (delimit (encodeNat total) ++
      (delimit (encodeNat t) ++ frames trace))))))

private structure ScheduledJob where
  transport : ℕ
  due : ℕ
  weight : ℕ
  first : ℕ
  robot : ℕ
  last : ℕ

private def ScheduledJob.late (j : ScheduledJob) := j.last + 1 - j.due

private def ScheduledJob.cost (j : ScheduledJob) := j.weight * j.late

private def makeRows (fuel : ℕ) : List ScheduledJob → List Bits
  | [] => []
  | j :: js =>
    encodeRow (js.length + 1) j.first j.robot j.last j.late
      ((j :: js).map ScheduledJob.cost).sum j.transport (productTrace j.late j.weight fuel) ::
      makeRows fuel js

private theorem makeRows_length (fuel : ℕ) (js : List ScheduledJob) :
    (makeRows fuel js).length = js.length := by
  induction js <;> simp_all [makeRows]

private theorem rowIndex_encode (n a r b l c t : ℕ) (tr : List Bits) :
    decodeNat (rowIndex (encodeRow n a r b l c t tr)) = n := by
  simp [encodeRow, rowIndex, decode_encodeNat]

private theorem rowTotal_encode (n a r b l c t : ℕ) (tr : List Bits) :
    decodeNat (rowTotal (encodeRow n a r b l c t tr)) = c := by
  simp [encodeRow, rowTotal, decode_encodeNat]

private theorem rowCost_encode (n a r b l c t w fuel : ℕ) :
    decodeNat (rowCost (encodeRow n a r b l c t (productTrace l w fuel))) = w * l := by
  simp [encodeRow, rowCost, rowTrace, trace_head, show ∀ p q : ℕ,
    bitEncode (p, q) = delimit (encodeNat p) ++ encodeNat q from fun _ _ => rfl,
    decode_encodeNat]

private theorem headTotal_makeRows (fuel : ℕ) (js : List ScheduledJob) :
    decodeNat (rowTotal (firstFrame (frames (makeRows fuel js)))) =
      (js.map ScheduledJob.cost).sum := by
  cases js with
  | nil => rfl
  | cons j js => simp [makeRows, frames_cons, rowTotal_encode]

private theorem chain_makeRows (fuel : ℕ) (js : List ScheduledJob) :
    rowChain (frames (makeRows fuel js)) = true := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases js with
    | nil =>
      rw [makeRows, rowChain_cons]
      change consecutive [] _ [] && true = true
      simp [consecutive_spec, rowIndex_encode, rowTotal_encode, rowCost_encode,
        show decodeNat (rowIndex []) = 0 from rfl, show decodeNat (rowTotal []) = 0 from rfl,
        ScheduledJob.cost]
    | cons k ks =>
      simp only [makeRows, rowChain_cons] at ih ⊢
      simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨(consecutive_spec _ _).mpr (by simp [rowIndex_encode, rowTotal_encode,
        rowCost_encode, ScheduledJob.cost]), ih⟩

private theorem row_at (fuel : ℕ) (js : List ScheduledJob) (j : Fin js.length) :
    ∃ c : ℕ, (makeRows fuel js).get (Fin.cast (makeRows_length fuel js).symm j) =
      encodeRow (js.length - j.val) (js.get j).first (js.get j).robot (js.get j).last
        (js.get j).late c (js.get j).transport (productTrace (js.get j).late (js.get j).weight
          fuel) := by
  induction js with
  | nil => exact Fin.elim0 j
  | cons a as ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · refine ⟨((a :: as).map ScheduledJob.cost).sum, ?_⟩
      rfl
    · obtain ⟨c, hc⟩ := ih k
      refine ⟨c, ?_⟩
      have hi : (a :: as).length - k.succ.val = as.length - k.val := by
        simp
      rw [hi]
      exact hc

private theorem withinJob_encode {job : Bits} {j : ScheduledJob} {n c fuel : ℕ}
    (hj : bitDecode (α := ℕ × ℕ × ℕ) job = some (j.transport, j.due, j.weight))
    (ha : j.first + 1 ≤ j.robot) (hb : j.robot + j.transport ≤ j.last)
    (hw : j.weight < 2 ^ fuel) :
    withinJob [] job (encodeRow n j.first j.robot j.last j.late c j.transport
      (productTrace j.late j.weight fuel)) = true := by
  obtain ⟨ht, hrest⟩ := decode_pair_fields hj
  obtain ⟨hd, hw'⟩ := decode_pair_fields hrest
  have hOne : decodeNat one = 1 := rfl
  simp only [withinJob, encodeRow, rowTransport, firstStart, robotStart, lastStart, rowLate,
    rowTrace, afterFrame_delimit, firstFrame_delimit, Bool.and_eq_true, eqBits_true, leBits_true,
    lateOK_spec, addBits_value, decode_encodeNat, frame_value ht, frame_value hd, hOne]
  refine ⟨⟨⟨⟨trivial, ha⟩, hb⟩, rfl⟩, ?_⟩
  simp only [mulOK, Bool.and_eq_true]
  refine ⟨?_, productTrace_chain _ _ _ hw⟩
  rw [trace_head]
  change eqBits (afterFrame (afterFrame job))
    (firstFrame (delimit (encodeNat j.weight) ++ encodeNat (j.weight * j.late))) = true
  simp [frame_value hw', decode_encodeNat]

private theorem noConflict_encode {x y : ScheduledJob} {i j a b fuel : ℕ}
    (h : i = j ∨
      (x.first ≠ y.first ∧ x.last ≠ y.last ∧
        (x.robot + x.transport ≤ y.robot ∨ y.robot + y.transport ≤ x.robot))) :
    noConflict (encodeRow j y.first y.robot y.last y.late b y.transport
      (productTrace y.late y.weight fuel))
      (encodeRow i x.first x.robot x.last x.late a x.transport
        (productTrace x.late x.weight fuel)) = true := by
  simp only [noConflict, eqBits_true, ltBits, leBits_true, addBits_value, decide_eq_true_eq,
    Bool.or_eq_true, Bool.and_eq_true, encodeRow, rowIndex, firstStart, robotStart, lastStart,
    rowTransport, firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
  rcases h with h | ⟨ha, hb, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨by omega, by omega⟩, hr⟩

private def scheduledJobs (i : RobotFlowShopUnitWeightedTardinessInstance)
    (σ : Fin 2 → Job i → ℕ) (ρ : Job i → ℕ) : List ScheduledJob :=
  List.ofFn fun j => ⟨transportTime i j, dueDate i j, weight i j, σ 0 j, ρ j, σ 1 j⟩

private theorem verifyRaw_complete {x : Bits} {i : RobotFlowShopUnitWeightedTardinessInstance}
    (hd : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hs : IsUnitRobotFlowShopSchedule (transportTime i) σ ρ)
    (hc : (∑ j, weight i j * (σ 1 j + 1 - dueDate i j)) ≤ i.2)
    {fuel : ℕ} (hfuel : ∀ j, weight i j < 2 ^ fuel) :
    verifyRaw x (frames (makeRows fuel (scheduledJobs i σ ρ))) = true := by
  obtain ⟨hjobs, hb⟩ := decode_pair_fields hd
  change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = some i.1 at hjobs
  obtain ⟨js, hjs, hj⟩ := Option.bind_eq_some_iff.mp hjobs
  have hj' := List.mapM_eq_some_iff_forall₂.mp hj
  let ds := scheduledJobs i σ ρ
  let rs := makeRows fuel ds
  change verifyRaw x (frames rs) = true
  have hds : ds.length = i.1.length := List.length_ofFn
  have hlen : rs.length = js.length :=
    (makeRows_length fuel ds).trans (hds.trans hj'.length_eq.symm)
  have hdget (j : Fin ds.length) : ds.get j =
      ⟨transportTime i (Fin.cast hds j), dueDate i (Fin.cast hds j),
        weight i (Fin.cast hds j), σ 0 (Fin.cast hds j), ρ (Fin.cast hds j),
        σ 1 (Fin.cast hds j)⟩ :=
    List.get_ofFn ..
  simp only [verifyRaw, hd, Option.isSome_some, true_and, Bool.and_eq_true, leBits_true,
    frame_value hb]
  refine ⟨⟨⟨?_, chain_makeRows fuel ds⟩, ?_⟩, ?_⟩
  · simp only [all2, hjs, frames, undelimitBlocks_flatten_delimit, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨hlen.symm, List.all_eq_true.mpr ?_⟩
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < rs.length := by simpa [hlen, List.length_zip] using hk
    let j : Fin ds.length := ⟨k, by simpa [rs, makeRows_length] using hk'⟩
    obtain ⟨_, hrow⟩ := row_at fuel ds j
    have hjlen := hj'.length_eq
    have hjob := (List.forall₂_iff_get.mp hj').2 k (by omega) (by omega)
    rw [List.getElem_zip]
    change withinJob [] _ (rs.get (Fin.cast (makeRows_length fuel ds).symm j)) = true
    rw [hrow, hdget]
    exact withinJob_encode hjob (hs.2.1 _).1 (hs.2.1 _).2 (hfuel _)
  · rw [headTotal_makeRows]
    simpa [ds, scheduledJobs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      ScheduledJob.cost, ScheduledJob.late] using hc
  · simp only [allConflicts, allF, frames, undelimitBlocks_flatten_delimit]
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hss
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hss
    let j : Fin ds.length := ⟨k, by simpa [rs, makeRows_length] using hk⟩
    let j' : Fin ds.length := ⟨l, by simpa [rs, makeRows_length] using hl⟩
    obtain ⟨_, hrow⟩ := row_at fuel ds j
    obtain ⟨_, hrow'⟩ := row_at fuel ds j'
    change noConflict (rs.get (Fin.cast (makeRows_length fuel ds).symm j))
      (rs.get (Fin.cast (makeRows_length fuel ds).symm j')) = true
    rw [hrow, hrow', hdget, hdget]
    apply noConflict_encode
    by_cases h : j' = j
    · exact Or.inl (by rw [h])
    · have hne : Fin.cast hds j' ≠ Fin.cast hds j :=
        fun he => h (Fin.ext (congrArg (fun z : Job i => z.val) he))
      exact Or.inr ⟨fun he => hne ((hs.1.1 0).1 he), fun he => hne ((hs.1.1 1).1 he),
        hs.2.2 _ _ hne⟩

private theorem size_of_decoded_nat {b : Bits} {v : ℕ} (h : bitDecode b = some v) :
    v.size ≤ b.length + 1 := by
  rw [← frame_value h, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b

private theorem frame_length_le (b : Bits) : (firstFrame b).length ≤ b.length := by
  have := length_frames b
  omega

private theorem decoded_bounds {x : Bits} {i : RobotFlowShopUnitWeightedTardinessInstance}
    (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.size ≤ x.length + 1 ∧
      ∀ j : Job i, (transportTime i j).size ≤ x.length + 1 ∧
        (weight i j).size ≤ x.length + 1 := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  refine ⟨decoded_fst_list_length_le hx,
    (size_of_decoded_nat hk).trans (Nat.add_le_add_right (length_afterFrame_le x) 1), ?_⟩
  change (undelimitBlocks (firstFrame x)).bind (List.mapM bitDecode) = some i.1 at hj
  obtain ⟨raw, hr, hj⟩ := Option.bind_eq_some_iff.mp hj
  have hrel := List.mapM_eq_some_iff_forall₂.mp hj
  intro j
  let k : Fin raw.length := Fin.cast hrel.length_eq.symm j
  have hd : bitDecode (raw.get k) = some (i.1.get j) :=
    (List.forall₂_iff_get.mp hrel).2 j.val k.isLt j.isLt
  have hp (bs : List Bits) (b : Bits) (hb : b ∈ bs) : b.length ≤ (frames bs).length := by
    induction bs with
    | nil => simp at hb
    | cons y ys ih =>
      rw [frames_cons, List.length_append, length_delimit]
      rcases List.mem_cons.mp hb with rfl | ht
      · omega
      · have := ih ht
        omega
  have hraw := hp raw _ (List.get_mem raw k)
  have he : firstFrame x = frames raw := blocks_decode_sound hr
  rw [← he] at hraw
  have hxlen := frame_length_le x
  obtain ⟨ht, hrem⟩ := decode_pair_fields hd
  obtain ⟨_, hw⟩ := decode_pair_fields hrem
  exact ⟨(size_of_decoded_nat ht).trans (by have := frame_length_le (raw.get k); omega),
    (size_of_decoded_nat hw).trans (by
      have h₁ := length_afterFrame_le (raw.get k)
      have h₂ := length_afterFrame_le (afterFrame (raw.get k))
      omega)⟩

private theorem length_frames_bound (xs : List Bits) (m : ℕ)
    (h : ∀ b ∈ xs, b.length ≤ m) : (frames xs).length ≤ xs.length * (2 * m + 1) := by
  induction xs with
  | nil => simp [frames]
  | cons b bs ih =>
    have hb := h b List.mem_cons_self
    have hbs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [frames_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_productTrace (a w fuel m : ℕ) (hw : w.size ≤ m)
    (hp : (w * a).size ≤ m) :
    (frames (productTrace a w fuel)).length ≤ (fuel + 1) * (6 * m + 3) := by
  have hbounded : ∀ p ∈ productTrace a w fuel, p.length ≤ 3 * m + 1 := by
    induction fuel generalizing w with
    | zero =>
      intro p h
      simp only [productTrace, List.mem_singleton] at h
      rw [h, BinaryNatEncoding.bitEncode_pair_nat_length]
      dsimp only
      omega
    | succ fuel ih =>
      intro p h
      rw [productTrace, List.mem_cons] at h
      rcases h with rfl | h
      · rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        dsimp only
        omega
      · exact ih (w / 2) ((Nat.size_le_size (Nat.div_le_self _ _)).trans hw)
          ((Nat.size_le_size (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))).trans hp) p h
  have hlen (f v : ℕ) : (productTrace a v f).length = f + 1 := by
    induction f generalizing v with
    | zero => rfl
    | succ f ih => simp [productTrace, ih]
  simpa only [hlen, show 2 * (3 * m + 1) + 1 = 6 * m + 3 by omega] using
    length_frames_bound _ _ hbounded

private theorem sum_cost_bound_of_mem {js : List ScheduledJob} {a : ScheduledJob}
    (ha : a ∈ js) : a.cost ≤ (js.map ScheduledJob.cost).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem ha)

private theorem length_makeRows (js : List ScheduledJob) (fuel m : ℕ)
    (hl : js.length.size ≤ m) (hc : ((js.map ScheduledJob.cost).sum).size ≤ m)
    (hj : ∀ j ∈ js, j.first.size ≤ m ∧ j.robot.size ≤ m ∧ j.last.size ≤ m ∧
      j.transport.size ≤ m ∧ j.late.size ≤ m ∧ j.weight.size ≤ m) :
    (frames (makeRows fuel js)).length ≤
      js.length * (2 * (7 * (2 * m + 1) + (fuel + 1) * (6 * m + 3)) + 1) := by
  rw [← makeRows_length fuel js]
  refine length_frames_bound _ _ ?_
  induction js with
  | nil => simp [makeRows]
  | cons j js ih =>
    intro b hb
    obtain ⟨ha, hr, hlast, ht, hlate, hw⟩ := hj j List.mem_cons_self
    have hcost := (Nat.size_le_size (sum_cost_bound_of_mem
      (js := j :: js) List.mem_cons_self)).trans hc
    have htr := length_productTrace j.late j.weight fuel m hw hcost
    simp only [makeRows, List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp only [encodeRow, List.length_append, length_delimit,
        BinaryNatEncoding.length_encodeNat]
      simp only [List.length_cons] at hl
      omega
    · apply ih (Nat.le_trans (Nat.size_le_size (by simp)) hl) ?_
        (fun k hk => hj k (List.mem_cons_of_mem _ hk)) b hb
      apply (Nat.size_le_size ?_).trans hc
      simp

private theorem certificate_length {x : Bits} {i : RobotFlowShopUnitWeightedTardinessInstance}
    (hx : bitDecode x = some i) {σ : Fin 2 → Job i → ℕ} {ρ : Job i → ℕ}
    (hσ : ∀ m j, σ m j ≤ 2 * i.1.length + ∑ k, transportTime i k)
    (hρ : ∀ j, ρ j ≤ 2 * i.1.length + ∑ k, transportTime i k)
    (hc : (∑ j, weight i j * (σ 1 j + 1 - dueDate i j)) ≤ i.2) :
    (frames (makeRows (x.length + 1) (scheduledJobs i σ ρ))).length ≤
      x.length * (2 * (7 * (2 * (2 * (x.length + 1) + 2) + 1) +
        (x.length + 1 + 1) * (6 * (2 * (x.length + 1) + 2) + 3)) + 1) := by
  obtain ⟨hn, hk, hj⟩ := decoded_bounds hx
  let l := x.length + 1
  let m := 2 * l + 2
  have hnat : ∀ n : ℕ, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hnp : i.1.length ≤ 2 ^ l := (hn.trans (Nat.le_succ _)).trans (hnat l).le
  have hsum : 2 * i.1.length + (∑ j, transportTime i j) ≤ 2 ^ (2 * l + 1) := by
    calc
      _ = ∑ j : Job i, (transportTime i j + 2) := by
        simp [Finset.sum_add_distrib, Nat.mul_comm, Nat.add_comm]
      _ ≤ ∑ _j : Job i, 2 ^ (l + 1) := by
        apply sum_le_sum
        intro j _
        have h : transportTime i j < 2 ^ l := Nat.size_le.mp (hj j).1
        have hpos : 0 < 2 ^ l := Nat.two_pow_pos _
        rw [pow_succ]
        omega
      _ = i.1.length * 2 ^ (l + 1) := by simp
      _ ≤ 2 ^ l * 2 ^ (l + 1) := Nat.mul_le_mul_right _ hnp
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hb : 2 * i.1.length + (∑ j, transportTime i j) + 1 < 2 ^ m := by
    have hp := Nat.two_pow_pos (2 * l + 1)
    have hp' : 1 < 2 ^ (2 * l + 1) := by rw [pow_succ]; have := Nat.two_pow_pos (2 * l); omega
    change _ < 2 ^ ((2 * l + 1) + 1)
    rw [pow_succ]
    omega
  have hlm : l ≤ m := by dsimp [m]; omega
  let js := scheduledJobs i σ ρ
  have hlen : js.length = i.1.length := List.length_ofFn
  have hlength : js.length.size ≤ m := by
    rw [hlen]
    exact (Nat.size_le.mpr ((hn.trans (Nat.le_succ _)).trans_lt (hnat l))).trans hlm
  have hcost : ((js.map ScheduledJob.cost).sum).size ≤ m := by
    have hh : (js.map ScheduledJob.cost).sum ≤ i.2 := by
      simpa [js, scheduledJobs, List.map_ofFn, List.sum_ofFn, Function.comp_def,
        ScheduledJob.cost, ScheduledJob.late] using hc
    exact ((Nat.size_le_size hh).trans hk).trans hlm
  refine (length_makeRows js l m hlength hcost ?_).trans ?_
  · intro j hmem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
    have hs (b : ℕ) (h : b ≤ 2 * i.1.length + (∑ j, transportTime i j) + 1) :
        b.size ≤ m := Nat.size_le.mpr (h.trans_lt hb)
    refine ⟨hs _ ((hσ 0 k).trans (Nat.le_succ _)), hs _ ((hρ k).trans (Nat.le_succ _)),
      hs _ ((hσ 1 k).trans (Nat.le_succ _)), (hj k).1.trans hlm, ?_, (hj k).2.trans hlm⟩
    exact hs _ ((Nat.sub_le ..).trans (Nat.add_le_add_right (hσ 1 k) 1))
  · rw [hlen]
    exact Nat.mul_le_mul_right _ hn

private noncomputable def certBound : Polynomial ℕ :=
  let l := Polynomial.X + 1
  let m := 2 * l + 2
  Polynomial.X * (2 * (7 * (2 * m + 1) + (l + 1) * (6 * m + 3)) + 1)

private def verify (p : Bits × Bits) : Bool := verifyRaw p.1 p.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have hcore : IsPolyTime fun s => [verifyRaw (firstFrame s) (afterFrame s)] :=
    polyVerifyRaw.comp isPolyTime_singleton
  apply polyEncoded (h.comp hcore)
  rintro ⟨x, w⟩
  change bitEncode (verifyRaw (firstFrame (delimit
    (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))))
    (afterFrame (delimit
    (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
      unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))))) = _
  simp [unframeBits_encode, verify]

private theorem proves_membership :
    robotFlowShopUnitWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  refine ⟨certBound, verify, polyVerify, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    cases hd : bitDecode (α := RobotFlowShopUnitWeightedTardinessInstance) x with
    | none => simp [robotFlowShopUnitWeightedTardinessDec, hd] at hx
    | some i =>
      have hf : RobotFlowShopUnitWeightedTardinessFeasible i := by
        rw [robotFlowShopUnitWeightedTardinessDec, hd] at hx
        simp only [decide_eq_true_eq] at hx
        exact hx.2
      obtain ⟨σ, ρ, hs, hc, hσ, hρ⟩ := feasible_bounded i hf
      let fuel := x.length + 1
      refine ⟨frames (makeRows fuel (scheduledJobs i σ ρ)), ?_, ?_⟩
      · simpa [certBound, fuel] using certificate_length hd hσ hρ hc
      · exact verifyRaw_complete hd hs hc (fun j => Nat.size_le.mp ((decoded_bounds hd).2.2 j).2)
  · rintro ⟨w, -, hw⟩
    exact verifyRaw_sound hw

end Helpers

/-- **F2;R1|p_ij=1;t_i|Σw_iT_i belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopUnitWeightedTardiness_mem_NP :
    robotFlowShopUnitWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  exact proves_membership

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitWeightedTardiness
