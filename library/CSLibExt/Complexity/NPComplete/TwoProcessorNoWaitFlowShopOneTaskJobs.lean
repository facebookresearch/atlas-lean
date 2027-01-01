/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Hardness of two-processor no-wait flow shops with one-task jobs

SAT reduces in polynomial time to the two-processor no-wait flow shop with one-task jobs.
`partitionToShop` maps binary PARTITION instances to shop instances and preserves the
answer on every bit string.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs

private def item (a : ℕ) : Bool × ℕ × ℕ := (false, 0, 2 * a)

private def shop (as : List ℕ) (b : ℕ) : TwoProcessorNoWaitFlowShopOneTaskJobsInstance :=
  let bar : Bool × ℕ × ℕ := (true, 2 * b + 1, 1)
  (bar :: bar :: as.map item, 4 * b + 3)

private theorem shop_wellFormed (as : List ℕ) (b : ℕ) : WellFormed (shop as b) := by
  simp [WellFormed, shop, item]

private theorem item_at (as : List ℕ) (b j : ℕ) (hj : j < as.length) :
    (shop as b).1.get ⟨j + 2, by simp [shop, hj]⟩ = item (as.getD j 0) := by
  rw [List.getD_eq_getElem _ _ hj]
  simp [shop]

private theorem shop_forward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (hpos : ∀ a ∈ as, 0 < a) (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    TwoProcessorNoWaitFlowShopOneTaskJobsFeasible (shop as b) := by
  obtain ⟨s, hs, he⟩ := h
  -- Work at half scale, with the separating tick between the two windows. Doubling the
  -- starts leaves the second processor free for the two unit tasks at 2*b+1 and 4*b+2.
  obtain ⟨t, -, hwin, hpair⟩ := FlowShop.placeSublist hs (l := 0) (b := b) (r := b + 1)
    (d := 2 * b + 1) (by omega) (by omega) (by omega)
  let J := Fin (shop as b).1.length
  let u (j : J) := if j.val = 0 then 0 else 2 * b + 1
  let v (j : J) := match j.val with
    | 0 => 2 * b + 1
    | 1 => 4 * b + 2
    | k + 2 => 2 * t.getD k 0
  let w := length₂ (shop as b)
  have n : (shop as b).1.length = as.length + 2 := by simp [shop]
  have first (j : J) (hj : HasFirstTask (shop as b) j) :
      (j.val = 0 ∧ u j = 0 ∧ v j = 2 * b + 1 ∨
        j.val = 1 ∧ u j = 2 * b + 1 ∧ v j = 4 * b + 2) ∧ length₁ (shop as b) j = 2 * b + 1 := by
    rcases j with ⟨_ | _ | k, hk⟩
    · exact ⟨.inl ⟨rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨.inr ⟨rfl, rfl, rfl⟩, rfl⟩
    · unfold HasFirstTask at hj
      rw [item_at as b k (by omega)] at hj
      contradiction
  have spec (j : J) : 0 < w j ∧ v j + w j ≤ 4 * b + 3 ∧
      (j.val = 0 ∧ v j = 2 * b + 1 ∧ w j = 1 ∨
       j.val = 1 ∧ v j = 4 * b + 2 ∧ w j = 1 ∨
       ∃ k < as.length, j.val = k + 2 ∧ v j = 2 * t.getD k 0 ∧ w j = 2 * as.getD k 0 ∧
         (v j + w j ≤ 2 * b ∨ 2 * b + 2 ≤ v j ∧ v j + w j ≤ 4 * b + 2)) := by
    rcases j with ⟨_ | _ | k, hk⟩
    · exact ⟨Nat.zero_lt_one, show 2 * b + 1 + 1 ≤ 4 * b + 3 by omega, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨Nat.zero_lt_one, le_rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · have hk' : k < as.length := by omega
      have hw : w ⟨k + 1 + 1, hk⟩ = 2 * as.getD k 0 := by
        unfold w length₂
        rw [item_at as b k hk']
        rfl
      have hp : 0 < as.getD k 0 := by
        rw [List.getD_eq_getElem _ _ hk']
        exact hpos _ (List.getElem_mem hk')
      have hv : v ⟨k + 1 + 1, hk⟩ = 2 * t.getD k 0 := rfl
      have := hwin k hk'
      refine ⟨by omega, by omega, .inr (.inr ⟨k, hk', rfl, hv, hw, ?_⟩)⟩
      omega
  have sep (j k : J) (hne : j ≠ k) : v j + w j ≤ v k ∨ v k + w k ≤ v j := by
    have hne' : j.val ≠ k.val := fun h => hne (Fin.ext h)
    rcases (spec j).2.2 with h | h | ⟨p, hp, hj, hv, hw, hs⟩ <;>
      rcases (spec k).2.2 with h' | h' | ⟨q, hq, hk, hv', hw', hs'⟩ <;> try omega
    rcases lt_or_gt_of_ne (show p ≠ q by omega) with h | h
    · have := hpair p hp q hq h
      omega
    · have := hpair q hq p hp h
      omega
  refine ⟨u, v, ?_, ?_, ?_, ?_, fun j => (spec j).2.1, ?_⟩
  · intro j k hj hk heq
    have := first j hj
    have := first k hk
    apply Fin.ext
    omega
  · intro j k hj hk hlt
    have := first j hj
    have := first k hk
    omega
  · intro j k heq
    by_contra hne
    have := sep j k hne
    have := (spec j).1
    have := (spec k).1
    omega
  · intro j k hlt
    have := sep k j (ne_of_apply_ne v hlt.ne)
    change v k + w k ≤ v j
    omega
  · intro j hj
    have := first j hj
    omega

private theorem shop_backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : TwoProcessorNoWaitFlowShopOneTaskJobsFeasible (shop as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  obtain ⟨u, v, hu, h₁, hv, h₂, hd, hn⟩ := h
  let J := Fin (shop as b).1.length
  let x : J := ⟨0, by simp [shop]⟩
  let y : J := ⟨1, by simp [shop]⟩
  have hx : HasFirstTask (shop as b) x := rfl
  have hy : HasFirstTask (shop as b) y := rfl
  have hnx : v x = u x + (2 * b + 1) := hn x hx
  have hny : v y = u y + (2 * b + 1) := hn y hy
  have hdx : v x + 1 ≤ 4 * b + 3 := hd x
  have hdy : v y + 1 ≤ 4 * b + 3 := hd y
  -- Either ordering on processor one forces the earlier job's second task to start here.
  have hbar : ∃ z : J, v z = 2 * b + 1 ∧ length₂ (shop as b) z = 1 := by
    have hne : u x ≠ u y := fun he => absurd (hu x y hx hy he) (by simp [x, y])
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : u x + (2 * b + 1) ≤ u y := h₁ y x hy hx hlt
      exact ⟨x, by omega, rfl⟩
    · have : u y + (2 * b + 1) ≤ u x := h₁ x y hx hy hlt
      exact ⟨y, by omega, rfl⟩
  obtain ⟨z, hz, hwz⟩ := hbar
  let idx (j : ℕ) (hj : j < as.length) : J := ⟨j + 2, by simp [shop, hj]⟩
  let t (j : ℕ) := if hj : j < as.length then v (idx j hj) / 2 else 0
  have hw (j : ℕ) (hj : j < as.length) : length₂ (shop as b) (idx j hj) = 2 * as.getD j 0 := by
    unfold length₂ idx
    rw [item_at as b j hj]
    rfl
  apply FlowShop.sublist_of_two_windows (r := b + 1) hsum t
  · intro j hj
    simp only [t, dite_eq_left hj]
    have hne : v (idx j hj) ≠ v z := by
      intro he
      have := hw j hj
      rw [hv he] at this
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h₂ z _ hlt
      rw [hw j hj] at this
      omega
    · omega
  · intro j hj
    simp only [t, dite_eq_left hj]
    have hbound : v (idx j hj) + length₂ (shop as b) (idx j hj) ≤ 4 * b + 3 := hd _
    rw [hw j hj] at hbound
    omega
  · intro j hj k hk hjk
    simp only [t, dite_eq_left hj, dite_eq_left hk]
    have hne : v (idx j hj) ≠ v (idx k hk) := by
      intro he
      have := congrArg Fin.val (hv he)
      simp only [idx, Nat.add_right_cancel_iff] at this
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h₂ _ _ hlt
      rw [hw j hj] at this
      omega
    · have := h₂ _ _ hlt
      rw [hw k hk] at this
      omega

/-! ### Removing zeros and transforming the binary encoding -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem sum_positive_weights (as : List ℕ) :
    (as.filter (0 < ·)).sum = as.sum := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [ih]

private theorem shop_iff (as : List ℕ) (b : ℕ) (hsum : as.sum = 2 * b) :
    TwoProcessorNoWaitFlowShopOneTaskJobsFeasible (shop (as.filter (0 < ·)) b) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  have htotal := (sum_positive_weights as).trans hsum
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := shop_backward htotal h
    exact ⟨s, hs.trans List.filter_sublist, he⟩
  · rintro ⟨s, hs, he⟩
    apply shop_forward htotal
    · intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    · exact ⟨_, hs.filter _, (sum_positive_weights s).trans he⟩

-- The scan skips an empty frame (weight zero). On a nonempty one it writes the framed
-- Boolean `false`, the framed zero, and a low zero bit before the weight, all within the
-- outer job frame. State `none` starts a frame; `some true` expects a payload bit.
private def itemStep : Option Bool → Bool → Option Bool × List Bool
  | none, false => (none, [])
  | none, true => (some true, (delimit [false] ++ delimit [] ++ [false]).flatMap fun c => [true, c])
  | some true, c => (some false, [true, c])
  | some false, true => (some true, [])
  | some false, false => (none, [false])

private def items := scan itemStep (fun _ => []) none

private theorem items_frame (a : ℕ) (r : List Bool) :
    items (delimit (encodeNat a) ++ r) =
      if 0 < a then delimit (bitEncode (item a)) ++ items r else items r := by
  have copy (p : List Bool) : scan itemStep (fun _ => []) (some false) (delimit p ++ r) =
      delimit p ++ items r := by
    induction p with
    | nil => rfl
    | cons c p ih => simp only [delimit, List.cons_append, scan, itemStep, List.nil_append, ih]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rfl
  rw [ite_eq_left ha]
  change _ = delimit (delimit [false] ++ (delimit [] ++ encodeNat (2 * a))) ++ items r
  rw [Emit3.encodeNat_bit0 a ha]
  cases h : encodeNat a with
  | nil =>
    have he := (decode_encodeNat a).symm
    rw [h] at he
    exact (ha.ne' he).elim
  | cons c p =>
    unfold items
    simp only [delimit, List.cons_append, scan, itemStep, copy]
    rfl

private theorem items_encode_positive_weights (as : List ℕ) :
    items (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode ((as.filter (0 < ·)).map item) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, items_frame, ih]
    by_cases ha : 0 < a <;> simp only [List.filter_cons, decide_eq_true_eq, ha, ↓reduceIte]
    rfl

private def assembleNoWaitShop (x : List Bool) : List Bool :=
  let p := firstFrame x
  let bar := delimit (delimit [true] ++ (delimit ([true] ++ p) ++ bitEncode (1 : ℕ)))
  delimit (bar ++ (bar ++ items (afterFrame x))) ++ ([true, true] ++ p)

private theorem assembleNoWaitShop_encode (as : List ℕ) (b : ℕ) :
    assembleNoWaitShop (encodeSS as b) = bitEncode (shop (as.filter (0 < ·)) b) := by
  simp only [assembleNoWaitShop, encodeSS, firstFrame_delimit, afterFrame_delimit,
    items_encode_positive_weights]
  have hbar : [true] ++ encodeNat b = encodeNat (2 * b + 1) := (Emit3.encodeNat_bit1 b).symm
  have hdeadline : [true, true] ++ encodeNat b = encodeNat (4 * b + 3) := by
    rw [show 4 * b + 3 = 2 * (2 * b + 1) + 1 by omega, Emit3.encodeNat_bit1,
      Emit3.encodeNat_bit1]
    rfl
  rw [hbar, hdeadline]
  rfl

private theorem poly_assembleNoWaitShop : IsPolyTime assembleNoWaitShop := by
  have bar := (polyPack (polyConst [true]) (polyPack (polyAppend (polyConst [true])
    polyFirstFrame) (polyConst (bitEncode (1 : ℕ))))).comp polyDelimit
  exact polyPack (polyAppend bar (polyAppend bar (polyAfterFrame.comp (polyScan itemStep
    (fun _ => []) none)))) (polyAppend (polyConst [true, true]) polyFirstFrame)

/-- Map a binary PARTITION instance of sum `b` to a shop with two jobs of lengths
`(2 * b + 1, 1)`, a second-processor task of length `4 * a` for each positive entry `a`,
and deadline `4 * b + 3`. Malformed lists map to the empty bit string. -/
@[expose] public def partitionToShop (x : List Bool) : List Bool :=
  match bitDecode (α := List ℕ) x with
  | none => []
  | some as =>
    let bar : Bool × ℕ × ℕ := (true, 2 * as.sum + 1, 1)
    let jobs := ((as.map (· * 2)).filter (0 < ·)).map fun a => (false, 0, 2 * a)
    bitEncode (bar :: bar :: jobs, 4 * as.sum + 3)

private theorem poly_partitionToShop : IsPolyTime partitionToShop := by
  have hid : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hp := polyIte (polyDecodable_list polyDecodable_nat _ hid)
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_assembleNoWaitShop)
    (polyConst [])
  convert hp using 2 with x
  cases h : bitDecode (α := List ℕ) x with
  | none => simp [partitionToShop, h]
  | some as =>
    simp only [partitionToShop, Function.comp_apply, Partition.reduceToSubsetSum, h,
      Option.isSome_some, ↓reduceIte, assembleNoWaitShop_encode]
    rfl

/-- On every bit string, the shop constructed by `partitionToShop` has the same decision
as binary PARTITION, including for malformed inputs. -/
public theorem partitionToShop_correct (x : List Bool) :
    Partition.partitionDec x = twoProcessorNoWaitFlowShopOneTaskJobsDec (partitionToShop x) := by
  classical
  cases h : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, partitionToShop, h]
    rfl
  | some as =>
    have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
      simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
    rw [Partition.partitionDec, partitionToShop, h]
    change decide (Partition.PartitionFeasible as) = twoProcessorNoWaitFlowShopOneTaskJobsDec
      (bitEncode (shop ((as.map (· * 2)).filter (0 < ·)) as.sum))
    rw [Bool.eq_iff_iff, twoProcessorNoWaitFlowShopOneTaskJobsDec, bitDecode_bitEncode]
    simp only [decide_eq_true_eq, shop_wellFormed, true_and, shop_iff _ _ hsum,
      Partition.feasible_iff_doubled_sublist]

/-- **SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP SCHEDULING with one-task jobs.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16]; Sahni and Cho (1979). -/
public theorem satDec_polyManyOneRed_twoProcessorNoWaitFlowShopOneTaskJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorNoWaitFlowShopOneTaskJobsDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨partitionToShop, poly_partitionToShop, partitionToShop_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopOneTaskJobs
