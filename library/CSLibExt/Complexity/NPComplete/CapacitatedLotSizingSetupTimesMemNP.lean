/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import MathlibExt.Combinatorics.Hall.Multiplicity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Capacitated lot sizing with setup times belongs to NP

For binary input data and nonnegative real production quantities, feasibility has a
polynomial-time verifier with certificate length bounded by a cubic in the input bit length.
The verifier rejects undecodable inputs and instances with inconsistent list lengths.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimes

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Assigning integral units to periods -/

-- Assign each unit of work due at (j,t) to one slot in a period u ≤ t with z j u > 0.
-- The matching can be large; only its counts by item and period go in the certificate.
private theorem lotRoundWork {J T : Type} [Fintype J] [Fintype T] [LinearOrder T]
    (d : J → T → ℕ) (c : T → ℕ) (z : J → T → ℝ) (hz : ∀ j t, 0 ≤ z j t)
    (hd : ∀ j t, ((∑ u ∈ univ.filter (· ≤ t), d j u : ℕ) : ℝ) ≤
      ∑ u ∈ univ.filter (· ≤ t), z j u)
    (hc : ∀ t, ∑ j, z j t ≤ (c t : ℝ)) :
    ∃ w : J → T → ℕ, (∀ j t, 0 < w j t → 0 < z j t) ∧
      (∀ j t, ∑ u ∈ univ.filter (· ≤ t), d j u ≤ ∑ u ∈ univ.filter (· ≤ t), w j u) ∧
      ∀ t, ∑ j, w j t ≤ c t := by
  classical
  let slots (u : T) := ({u} : Finset T) ×ˢ range (c u)
  let S (p : J × T) := (univ.filter fun u => u ≤ p.2 ∧ 0 < z p.1 u).biUnion slots
  let a (p : J × T) := d p.1 p.2
  have hall (D : Finset (J × T)) : ∑ p ∈ D, a p ≤ (D.biUnion S).card := by
    let U := univ.filter fun u => ∃ p ∈ D, u ≤ p.2 ∧ 0 < z p.1 u
    -- For each item only its last selected deadline is needed in the cut bound.
    have row (j : J) : ((∑ t ∈ univ.filter (fun t => (j, t) ∈ D), d j t : ℕ) : ℝ) ≤
        ∑ u ∈ U, z j u := by
      let A := univ.filter fun t => (j, t) ∈ D
      by_cases hA : A.Nonempty
      · let t := A.max' hA
        have ht : (j, t) ∈ D := (mem_filter.mp (A.max'_mem hA)).2
        have hsub : A ⊆ univ.filter (· ≤ t) := fun u hu =>
          mem_filter.mpr ⟨mem_univ _, le_max' _ _ hu⟩
        refine le_trans (Nat.cast_le.mpr (sum_le_sum_of_subset hsub)) ((hd j t).trans ?_)
        rw [← sum_filter_of_ne (p := fun u => 0 < z j u)
          (fun u _ hu => lt_of_le_of_ne (hz j u) (Ne.symm hu))]
        refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hz j u)
        obtain ⟨hu, hpos⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_univ _, (j, t), ht, (mem_filter.mp hu).2, hpos⟩
      · change ((∑ t ∈ A, d j t : ℕ) : ℝ) ≤ _
        rw [not_nonempty_iff_eq_empty.mp hA, sum_empty, Nat.cast_zero]
        exact sum_nonneg fun u _ => hz j u
    have htotal : ∑ p ∈ D, a p ≤ ∑ u ∈ U, c u := by
      apply Nat.cast_le (α := ℝ) |>.mp
      have hsum : ∑ p ∈ D, a p = ∑ j, ∑ t ∈ univ.filter (fun t => (j, t) ∈ D), d j t := by
        have h := Fintype.sum_prod_type (fun p : J × T => if p ∈ D then a p else 0)
        simpa only [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_univ D)] using h
      rw [hsum, Nat.cast_sum, Nat.cast_sum]
      refine (sum_le_sum fun j _ => row j).trans ?_
      rw [sum_comm]
      exact sum_le_sum fun u _ => hc u
    have hdis : (U : Set T).PairwiseDisjoint slots := by
      intro u _ v _ huv
      exact disjoint_left.mpr fun x hx hy => huv (by
        have h₁ := mem_singleton.mp (mem_product.mp hx).1
        have h₂ := mem_singleton.mp (mem_product.mp hy).1
        exact h₁.symm.trans h₂)
    have hcard : (U.biUnion slots).card = ∑ u ∈ U, c u := by
      rw [card_biUnion hdis]
      simp [slots]
    refine htotal.trans (hcard ▸ ?_)
    apply card_le_card
    intro x hx
    obtain ⟨u, hu, hs⟩ := mem_biUnion.mp hx
    obtain ⟨p, hp, h⟩ := (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩, hs⟩⟩
  obtain ⟨f, hf, hinj⟩ := exists_injective_sigma_of_sum_le_card_biUnion S a hall
  let Q := Σ p : J × T, Fin (a p)
  let r (q : Q) := f q.1 q.2
  have hr (q : Q) : (r q).1 ≤ q.1.2 ∧ 0 < z q.1.1 (r q).1 ∧ (r q).2 < c (r q).1 := by
    obtain ⟨u, hu, h⟩ := mem_biUnion.mp (hf q.1 q.2)
    obtain ⟨ht, hp⟩ := (mem_filter.mp hu).2
    have he : (r q).1 = u := mem_singleton.mp (mem_product.mp h).1
    rw [he]
    exact ⟨ht, hp, mem_range.mp (mem_product.mp h).2⟩
  let B (j : J) := univ.filter fun q : Q => q.1.1 = j
  let W (j : J) (t : T) := (B j).filter fun q => (r q).1 = t
  refine ⟨fun j t => (W j t).card, ?_, ?_, ?_⟩
  · intro j t h
    obtain ⟨q, hq⟩ := card_pos.mp h
    obtain ⟨hb, ht⟩ := mem_filter.mp hq
    rw [← ht, ← (mem_filter.mp hb).2]
    exact (hr q).2.1
  · intro j t
    let A := univ.filter (· ≤ t)
    have hcard : ((B j).filter fun q => q.1.2 ≤ t).card = ∑ u ∈ A, d j u := by
      rw [card_eq_sum_ones, sum_filter, sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
      simp [A, sum_filter, a, apply_ite Finset.card]
    rw [← hcard, sum_card_fiberwise_eq_card_filter (B j) A (fun q => (r q).1)]
    exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,
      mem_filter.mpr ⟨mem_univ _, (hr q).1.trans (mem_filter.mp hq).2⟩⟩
  · intro t
    let E := univ.filter fun q : Q => (r q).1 = t
    have he : ∑ j, (W j t).card = E.card := by
      rw [card_eq_sum_card_fiberwise (f := fun q : Q => q.1.1) (t := univ)
        (s := E) (fun _ _ => mem_univ _)]
      exact sum_congr rfl fun j _ => by simp [W, B, E, filter_filter, and_comm]
    rw [he, ← card_image_of_injective E (show Function.Injective r from hinj)]
    have hs : E.image r ⊆ slots t := by
      rintro _ h
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      rw [← (mem_filter.mp hq).2]
      exact mem_product.mpr ⟨mem_singleton_self _, mem_range.mpr (hr q).2.2⟩
    simpa [slots] using card_le_card hs

/-! ### The workload certificate -/

private abbrev Lot := CapacitatedLotSizingSetupTimesInstance
private abbrev LotPlan (i : Lot) := Fin i.2.1.length → Fin i.1 → ℕ

private def lotDemand (i : Lot) (j : Fin i.2.1.length) (t : Fin i.1) :=
  (i.2.1.get j).2.2.getD t.val 0

private def lotCap (i : Lot) (t : Fin i.1) := i.2.2.getD t.val 0

-- A positive entry pays a setup. When processing is free it need only mark that setup:
-- the whole demand can be produced there. Otherwise the entry is the processing time.
private def lotCharge (a s w : ℕ) := (if a = 0 then 0 else w) + (if w = 0 then 0 else s)

private def lotValid (i : Lot) (w : LotPlan i) : Prop :=
  (∀ j t, let D := ∑ u ∈ univ.filter (· ≤ t), lotDemand i j u
          let W := ∑ u ∈ univ.filter (· ≤ t), w j u
          (i.2.1.get j).1 * D ≤ W ∧ (D = 0 ∨ 0 < W)) ∧
  ∀ t, ∑ j, lotCharge (i.2.1.get j).1 (i.2.1.get j).2.1 (w j t) ≤ lotCap i t

private theorem lotValid.sound {i : Lot} {w : LotPlan i} (h : lotValid i w) :
    CapacitatedLotSizingSetupTimesFeasible i := by
  let a (j : Fin i.2.1.length) := (i.2.1.get j).1
  let total j := ∑ u, lotDemand i j u
  let x j t : ℝ := if a j = 0 then ↑(w j t * total j) else (w j t : ℝ) / a j
  refine ⟨x, fun j t => decide (w j t ≠ 0), ?_, ?_, ?_, ?_⟩
  · intro j t
    unfold x
    split <;> positivity
  · intro j t hx
    apply decide_eq_true
    intro he
    simp [x, he] at hx
  · intro j t
    let A := univ.filter (· ≤ t)
    let D := ∑ u ∈ A, lotDemand i j u
    let W := ∑ u ∈ A, w j u
    obtain ⟨h₁, h₂⟩ := h.1 j t
    change ∑ u ∈ A, (lotDemand i j u : ℝ) ≤ ∑ u ∈ A, x j u
    by_cases ha : a j = 0
    · have hD : D ≤ W * total j := by
        rcases h₂ with hD | hw
        · exact hD.le.trans (Nat.zero_le _)
        · exact (sum_le_sum_of_subset (subset_univ A)).trans (Nat.le_mul_of_pos_left _ hw)
      simp only [x, ha, ite_true, ← Nat.cast_sum, ← sum_mul]
      exact Nat.cast_le.mpr hD
    · simp only [x, ha, ite_false, ← sum_div, ← Nat.cast_sum]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < a j)).mpr
      rw [mul_comm, ← Nat.cast_mul]
      exact Nat.cast_le.mpr h₁
  · intro t
    refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr (h.2 t))
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro j _
    change (a j : ℝ) * x j t + _ ≤ ↑(lotCharge (a j) _ _)
    by_cases ha : a j = 0
    · simp [x, lotCharge, ha, apply_ite Nat.cast, ite_not]
    · have hp : (a j : ℝ) ≠ 0 := by exact_mod_cast ha
      simp [x, lotCharge, ha, mul_div_cancel₀ _ hp, apply_ite Nat.cast, ite_not]

private theorem lotValid.complete {i : Lot} (h : CapacitatedLotSizingSetupTimesFeasible i) :
    ∃ w : LotPlan i, lotValid i w ∧ ∀ j t, w j t ≤ lotCap i t + 1 := by
  obtain ⟨x, y, hx, hy, hd, hc⟩ := h
  let a (j : Fin i.2.1.length) := (i.2.1.get j).1
  let s j t := if y j t then (i.2.1.get j).2.1 else 0
  let c t := lotCap i t - ∑ j, s j t
  let z j t : ℝ := a j * x j t
  have hz (j t) : 0 ≤ z j t := mul_nonneg (Nat.cast_nonneg _) (hx j t)
  have htime (t) : ∑ j, z j t + (↑(∑ j, s j t : ℕ) : ℝ) ≤ lotCap i t := by
    simpa only [z, a, s, lotCap, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_add_distrib]
      using hc t
  have hs (t) : ∑ j, s j t ≤ lotCap i t := Nat.cast_le (α := ℝ) |>.mp
    ((le_add_of_nonneg_left (sum_nonneg fun j _ => hz j t)).trans (htime t))
  have hcap (t) : ∑ j, z j t ≤ (c t : ℝ) := by
    rw [show c t = _ from rfl, Nat.cast_sub (hs t), le_sub_iff_add_le]
    exact htime t
  have hwork (j t) : ((∑ u ∈ univ.filter (· ≤ t), a j * lotDemand i j u : ℕ) : ℝ) ≤
      ∑ u ∈ univ.filter (· ≤ t), z j u := by
    simp only [z, ← mul_sum, Nat.cast_mul, Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (hd j t) (Nat.cast_nonneg _)
  obtain ⟨b, hb, hD, hC⟩ := lotRoundWork (fun j t => a j * lotDemand i j t) c z hz hwork hcap
  let w j t := if a j = 0 then (if y j t then 1 else 0) else b j t
  have hsetup (j t) (hw : w j t ≠ 0) : y j t = true := by
    by_contra hn
    have hzero : x j t = 0 := le_antisymm (not_lt.mp (mt (hy j t) hn)) (hx j t)
    have hb0 : b j t = 0 := Nat.eq_zero_of_not_pos fun hp => by
      have := hb j t hp
      simp [z, hzero] at this
    simp [w, hn, hb0] at hw
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro j t
    dsimp only
    by_cases ha : a j = 0
    · refine ⟨by change a j * _ ≤ _; simp [ha], or_iff_not_imp_right.mpr ?_⟩
      intro hn
      have hx0 : ∑ u ∈ univ.filter (· ≤ t), x j u = 0 := by
        refine sum_eq_zero fun u hu => le_antisymm (not_lt.mp fun hp => hn ?_) (hx j u)
        exact lt_of_lt_of_le (by simp [w, ha, hy j u hp] : 0 < w j u)
          (single_le_sum (fun _ _ => Nat.zero_le _) hu)
      have hle : ((∑ u ∈ univ.filter (· ≤ t), lotDemand i j u : ℕ) : ℝ) ≤ 0 := by
        rw [Nat.cast_sum]
        exact (hd j t).trans_eq hx0
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    · have hle := hD j t
      rw [← mul_sum] at hle
      simp only [w, ha, ite_false]
      exact ⟨hle, or_iff_not_imp_left.mpr fun hd' =>
        lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hd')) hle⟩
  · intro t
    refine le_trans (b := ∑ j, (b j t + s j t)) (sum_le_sum fun j _ => ?_) ?_
    · apply Nat.add_le_add
      · change (if a j = 0 then 0 else w j t) ≤ b j t
        by_cases ha : a j = 0 <;> simp [w, ha]
      · by_cases hw : w j t = 0
        · simp [hw]
        · simp [s, hw, hsetup j t hw]
    · rw [sum_add_distrib]
      exact (Nat.add_le_add_right (hC t) _).trans (Nat.sub_add_cancel (hs t)).le
  · intro j t
    have hb' : b j t ≤ lotCap i t := (single_le_sum (f := fun k => b k t)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ((hC t).trans (Nat.sub_le _ _))
    unfold w
    split_ifs <;> omega

/-! ### Indexed checks on the raw frames -/

-- Loop bounds come from actual frames, never from a binary number. The sum of a tabulated
-- list is the target field of the PARTITION reduction, also for noncanonical payloads.

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)

private def lotSpan (b : Bits) := (FrameMap.frameMarks b).length

private theorem lotSpan_eq {α : Type} [BitstringEncoding α] {b : Bits} {l : List α}
    (h : bitDecode b = some l) : lotSpan b = l.length := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [lotSpan, blocks_decode_sound hb, FrameMap.frameMarks_frames, List.length_replicate]
  exact (length_eq_of_mapM_eq_some bitDecode hm).symm

private def lotAll (b : Bits) (p : ℕ → Bool) := (List.range (lotSpan b)).all p

private theorem lotAll_eq {b : Bits} {n : ℕ} (h : lotSpan b = n) (p : ℕ → Bool) :
    lotAll b p = true ↔ ∀ k : Fin n, p k.val = true := by
  simp [lotAll, h, Fin.forall_iff]

private def lotSum (b : Bits) (f : ℕ → Bits) :=
  encodeNat (∑ k : Fin (lotSpan b), decodeNat (f k.val))

private theorem lotSum_eq {b : Bits} {n : ℕ} (h : lotSpan b = n) (f : ℕ → Bits) :
    decodeNat (lotSum b f) = ∑ k : Fin n, decodeNat (f k.val) := by
  subst n
  exact decode_encodeNat _

private theorem lotIndexPoly : IsPolyTime (fun s => encodeNat (firstFrame s).length) := by
  have h := (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  convert h using 2 with s
  simpa using (firstFrame_delimit (encodeNat (firstFrame s).length) []).symm

private theorem lotAllPoly {b : Bits → Bits} (hb : IsPolyTime b)
    {p : Bits → ℕ → Bool} (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => lotAll (b s) (p s) := by
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := polyTabulate (hb.comp (polyScan FrameMap.marksStep (fun _ => []) false)) hi
    (f := fun k s => if p s k.length then [] else [false])
    (polyIte hp (polyConst []) (polyConst [false]))
  convert h.comp polyIsEmpty using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [lotAll, lotSpan, FrameMap.frameMarks, List.flatMap_eq_nil_iff]

private theorem lotSumPoly {b : Bits → Bits} (hb : IsPolyTime b)
    {f : Bits → ℕ → Bits} (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => lotSum (b s) (f s) := by
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have h := polyTabulate (hb.comp (polyScan FrameMap.marksStep (fun _ => []) false)) hi
    (f := fun k s => delimit (f s k.length)) (hf.comp polyDelimit)
  convert (h.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
    using 2 with s
  let l := (List.range (lotSpan (b s))).map (f s)
  have he : (List.range (lotSpan (b s))).flatMap
      (fun i => delimit (f (id s) (List.replicate i false).length)) = (l.map delimit).flatten := by
    simp [l, List.flatMap_def, Function.comp_def]
  simp only [Function.comp_apply]
  unfold lotSpan FrameMap.frameMarks at he
  rw [he, Partition.reduceToSubsetSum, decode_list_nat, undelimitBlocks_flatten_delimit]
  simp only [Option.map_some, Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, lotSum]
  rw [Fin.sum_univ_def]
  have hl : (List.finRange (lotSpan (b s))).map Fin.val = List.range (lotSpan (b s)) := by
    simp
  simp only [l, ← hl, List.map_map, Function.comp_def]

private def lotPrefix (periods t row : Bits) :=
  lotSum periods fun u => if decide (decodeNat t < decodeNat (encodeNat u)) then []
    else frameAt (encodeNat u) row

private def lotRow (periods item row t : Bits) :=
  let D := lotPrefix periods t (afterFrame (afterFrame item))
  let W := lotPrefix periods t row
  let required := encodeNat (decodeNat (firstFrame item) * decodeNat D)
  !decide (decodeNat W < decodeNat required) &&
    (decide (decodeNat D = 0) || decide (0 < decodeNat W))

private def lotCost (item work : Bits) :=
  let time := if decide (decodeNat (firstFrame item) = 0) then [] else work
  let setup := if decide (decodeNat work = 0) then [] else firstFrame (afterFrame item)
  encodeNat (decodeNat time + decodeNat setup)

private def lotColumn (items periods w t : Bits) :=
  let used := lotSum items fun j => lotCost (frameAt (encodeNat j) items)
    (frameAt t (frameAt (encodeNat j) w))
  !decide (decodeNat (frameAt t periods) < decodeNat used)

-- All words are allowed as certificates: frame lookup and natural decoding are total.
private def lotCheck (x w : Bits) :=
  let items := firstFrame (afterFrame x)
  let periods := afterFrame (afterFrame x)
  (bitDecode (α := Lot) x).isSome && frameCountEq (firstFrame x) periods &&
    (lotAll items fun j =>
      let item := frameAt (encodeNat j) items
      frameCountEq (firstFrame x) (afterFrame (afterFrame item)) &&
        lotAll periods fun t => lotRow periods item (frameAt (encodeNat j) w) (encodeNat t)) &&
    lotAll periods fun t => lotColumn items periods w (encodeNat t)

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private theorem lotPrefixPoly {p t r : Bits → Bits} (hp : IsPolyTime p)
    (ht : IsPolyTime t) (hr : IsPolyTime r) : IsPolyTime fun s => lotPrefix (p s) (t s) (r s) := by
  unfold lotPrefix
  apply lotSumPoly hp
  exact polyIte (polyNatLt (polyAfterFrame.comp ht) lotIndexPoly) (polyConst [])
    (polyFrameAt lotIndexPoly (polyAfterFrame.comp hr))

private theorem lotRowPoly {p i r t : Bits → Bits} (hp : IsPolyTime p)
    (hi : IsPolyTime i) (hr : IsPolyTime r) (ht : IsPolyTime t) :
    IsPolyTime fun s => lotRow (p s) (i s) (r s) (t s) := by
  have hD := lotPrefixPoly hp ht ((hi.comp polyAfterFrame).comp polyAfterFrame)
  have hW := lotPrefixPoly hp ht hr
  exact combine Bool.and (polyNotB (polyNatLt hW (polyEncodeMul (hi.comp polyFirstFrame) hD)))
    (combine Bool.or (polyNatEq hD (polyConst [])) (polyNatLt (polyConst []) hW))

private theorem lotColumnPoly {i p w t : Bits → Bits} (hi : IsPolyTime i)
    (hp : IsPolyTime p) (hw : IsPolyTime w) (ht : IsPolyTime t) :
    IsPolyTime fun s => lotColumn (i s) (p s) (w s) (t s) := by
  unfold lotColumn
  refine polyNotB (polyNatLt (polyFrameAt ht hp) (lotSumPoly hi ?_))
  have hitem := polyFrameAt lotIndexPoly (polyAfterFrame.comp hi)
  have hwork := polyFrameAt (polyAfterFrame.comp ht)
    (polyFrameAt lotIndexPoly (polyAfterFrame.comp hw))
  exact polyEncodeAdd
    (polyIte (polyNatEq (hitem.comp polyFirstFrame) (polyConst [])) (polyConst []) hwork)
    (polyIte (polyNatEq hwork (polyConst [])) (polyConst [])
      ((hitem.comp polyAfterFrame).comp polyFirstFrame))

private theorem lotCheckPoly : IsPolyTime (fun q : Bits × Bits => lotCheck q.1 q.2) := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hd : PolyDecodable Lot := polyDecodable_prod hn (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hl))) hl)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hp := (hx.comp polyAfterFrame).comp polyAfterFrame
  have ht := hx.comp polyFirstFrame
  have check : IsPolyTime fun s => lotCheck (unframeBits (firstFrame s))
      (unframeBits (afterFrame s)) := by
    unfold lotCheck
    refine combine Bool.and (combine Bool.and (combine Bool.and (hd _ hx)
      (polyFrameCountEq ht hp)) (lotAllPoly hi ?_)) (lotAllPoly hp ?_)
    · have hitem := polyFrameAt lotIndexPoly (polyAfterFrame.comp hi)
      have hrow := polyFrameAt lotIndexPoly (polyAfterFrame.comp hw)
      have hper := polyAfterFrame.comp hp
      exact combine Bool.and (polyFrameCountEq (polyAfterFrame.comp ht)
        ((hitem.comp polyAfterFrame).comp polyAfterFrame))
        (lotAllPoly hper (lotRowPoly (polyAfterFrame.comp hper) (polyAfterFrame.comp hitem)
          (polyAfterFrame.comp hrow) lotIndexPoly))
    · exact lotColumnPoly (polyAfterFrame.comp hi) (polyAfterFrame.comp hp)
        (polyAfterFrame.comp hw) lotIndexPoly
  refine polyFromRaw check ?_
  rintro ⟨x, w⟩
  change lotCheck (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w))) = lotCheck x w
  simp [unframeBits_encode]

/-! ### Agreement with the integer inequalities -/

private def lotPlan (i : Lot) (w : Bits) : LotPlan i := fun j t =>
  decodeNat (frameAt (encodeNat t.val) (frameAt (encodeNat j.val) w))

private theorem lotEntry {α : Type} [BitstringEncoding α] {b : Bits} {l : List α}
    (h : bitDecode b = some l) {k : ℕ} (hk : k < l.length) :
    bitDecode (frameAt (encodeNat k) b) = some l[k] := by
  simpa only [decode_encodeNat] using frameAt_decode h (j := encodeNat k)
    (by simpa only [decode_encodeNat] using hk)

private theorem lotRead {b : Bits} {l : List ℕ} (h : bitDecode b = some l)
    {k : ℕ} (hk : k < l.length) : decodeNat (frameAt (encodeNat k) b) = l.getD k 0 := by
  rw [List.getD_eq_getElem _ _ hk]
  exact Option.some.inj (lotEntry h hk)

private theorem lotPrefix_eq {p : Bits} {n : ℕ} (hp : lotSpan p = n) (t : Fin n)
    (r : Bits) : decodeNat (lotPrefix p (encodeNat t.val) r) =
      ∑ u ∈ univ.filter (· ≤ t), decodeNat (frameAt (encodeNat u.val) r) := by
  simp only [lotPrefix, lotSum_eq hp, decode_encodeNat, sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases h : u ≤ t
  · simp [h, not_lt.mpr (show u.val ≤ t.val from h)]
  · simp only [h, ite_false, show t.val < u.val from lt_of_not_ge h, decide_true, ite_true]
    rfl

private theorem lotRow_eq {i : Lot} {p item : Bits} (hp : lotSpan p = i.1)
    (j : Fin i.2.1.length) (t : Fin i.1) (w : Bits) (hi : bitDecode item = some (i.2.1.get j))
    (hl : (i.2.1.get j).2.2.length = i.1) :
    lotRow p item (frameAt (encodeNat j.val) w) (encodeNat t.val) = true ↔
      let D := ∑ u ∈ univ.filter (· ≤ t), lotDemand i j u
      let W := ∑ u ∈ univ.filter (· ≤ t), lotPlan i w j u
      (i.2.1.get j).1 * D ≤ W ∧ (D = 0 ∨ 0 < W) := by
  have ha : decodeNat (firstFrame item) = (i.2.1.get j).1 :=
    Option.some.inj (decode_pair_fields hi).1
  have hd := (decode_pair_fields (decode_pair_fields hi).2).2
  have he : decodeNat (lotPrefix p (encodeNat t.val) (afterFrame (afterFrame item))) =
      ∑ u ∈ univ.filter (· ≤ t), lotDemand i j u := by
    rw [lotPrefix_eq hp t]
    exact sum_congr rfl fun u _ => lotRead hd (hl.symm ▸ u.isLt)
  simp only [lotRow, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, decode_encodeNat, ha, he, lotPrefix_eq hp t, not_lt, lotPlan]

private theorem lotCost_eq {b : Bits} {it : ℕ × ℕ × List ℕ} (h : bitDecode b = some it)
    (v : Bits) : decodeNat (lotCost b v) = lotCharge it.1 it.2.1 (decodeNat v) := by
  have ha : decodeNat (firstFrame b) = it.1 := Option.some.inj (decode_pair_fields h).1
  have hs : decodeNat (firstFrame (afterFrame b)) = it.2.1 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields h).2).1
  simp only [lotCost, decode_encodeNat, ha, apply_ite decodeNat, hs, decide_eq_true_eq, lotCharge]
  rfl

private theorem lotColumn_eq {i : Lot} {b p : Bits} (hi : bitDecode b = some i.2.1)
    (hp : bitDecode p = some i.2.2) (hl : i.2.2.length = i.1) (w : Bits) (t : Fin i.1) :
    lotColumn b p w (encodeNat t.val) = true ↔
      ∑ j, lotCharge (i.2.1.get j).1 (i.2.1.get j).2.1 (lotPlan i w j t) ≤ lotCap i t := by
  have ht : t.val < i.2.2.length := hl.symm ▸ t.isLt
  simp only [lotColumn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    lotSum_eq (lotSpan_eq hi), lotRead hp ht]
  refine iff_of_eq (congrArg (· ≤ lotCap i t) (sum_congr rfl ?_))
  exact fun j _ => lotCost_eq (lotEntry hi j.isLt) _

private theorem lotCheck_eq {i : Lot} {x : Bits} (hx : bitDecode x = some i) (w : Bits) :
    lotCheck x w = true ↔ WellFormed i ∧ lotValid i (lotPlan i w) := by
  have ht : decodeNat (firstFrame x) = i.1 := Option.some.inj (decode_pair_fields hx).1
  obtain ⟨hi, hp⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hit (j : Fin i.2.1.length) :
      bitDecode (frameAt (encodeNat j.val) (firstFrame (afterFrame x))) = some (i.2.1.get j) :=
    lotEntry hi j.isLt
  have hlen (j : Fin i.2.1.length) := frameCountEq_decode
    (decode_pair_fields (decode_pair_fields (hit j)).2).2 (firstFrame x)
  simp only [lotCheck, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    frameCountEq_decode hp, ht, decide_eq_true_eq, lotAll_eq (lotSpan_eq hi), hlen]
  by_cases hl : i.2.2.length = i.1
  · have hn := (lotSpan_eq hp).trans hl
    simp only [lotAll_eq hn, lotColumn_eq hi hp hl]
    constructor
    · rintro ⟨⟨-, h⟩, hc⟩
      refine ⟨⟨hl, ?_⟩, fun j t => (lotRow_eq hn j t w (hit j) (h j).1).mp ((h j).2 t), hc⟩
      intro it hm
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
      exact (h j).1
    · rintro ⟨hw, h, hc⟩
      refine ⟨⟨hl, fun j => ?_⟩, hc⟩
      have hj := hw.2 _ (List.get_mem _ j)
      exact ⟨hj, fun t => (lotRow_eq hn j t w (hit j) hj).mpr (h j t)⟩
  · simp [hl, WellFormed]

/-! ### Size and membership -/

private def lotWitness {i : Lot} (w : LotPlan i) := bitEncode (List.ofFn fun j => List.ofFn (w j))

private theorem lotWitness_eq {i : Lot} (w : LotPlan i) : lotPlan i (lotWitness w) = w := by
  funext j t
  have hrow := lotEntry (bitDecode_bitEncode (List.ofFn fun k => List.ofFn (w k)))
    (k := j.val) (by simp)
  rw [List.getElem_ofFn] at hrow
  have he := lotEntry hrow (k := t.val) (by simp)
  rw [List.getElem_ofFn] at he
  exact Option.some.inj he

private theorem lotWitness_bound {x : Bits} {i : Lot} (hx : bitDecode x = some i)
    (hw : WellFormed i) {w : LotPlan i} (hb : ∀ j t, w j t ≤ lotCap i t + 1) :
    (lotWitness w).length ≤ x.length * (2 * (x.length * (2 * (x.length + 2) + 1)) + 1) := by
  have hj : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hp := (decode_pair_fields (decode_pair_fields hx).2).2
  have hl : (afterFrame (afterFrame x)).length ≤ x.length :=
    (length_afterFrame_le _).trans (length_afterFrame_le _)
  have ht : i.1 ≤ x.length := hw.1 ▸ (decoded_list_length_le hp).trans hl
  have hs := sum_le_of_decode (fun n : ℕ => n.size - 1) (by
    intro b n hn
    have h := MaximumWeightConnectedSubgraph.size_decodeNat_le b
    rw [Option.some.inj hn] at h
    omega) hp
  have hcap (t : Fin i.1) : (lotCap i t).size ≤ x.length + 1 := by
    have hlt : t.val < i.2.2.length := hw.1.symm ▸ t.isLt
    have h := (List.le_sum_of_mem (List.mem_map_of_mem (f := fun n : ℕ => n.size - 1)
      (List.getElem_mem hlt))).trans (hs.trans hl)
    rw [lotCap, List.getD_eq_getElem _ _ hlt]
    omega
  let m := x.length * (2 * (x.length + 2) + 1)
  refine (MaximumWeightConnectedSubgraph.length_encode_list_le m
    (List.ofFn fun j => List.ofFn (w j)) ?_).trans (Nat.mul_le_mul_right _ (by simpa using hj))
  intro row hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  refine (list_nat_encode_length_le _ (x.length + 2) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using ht))
  intro n hn
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hn
  have h₁ := Nat.size_le.mp (hcap t)
  have h₂ := hb j t
  rw [Nat.size_le, pow_succ]
  omega

/-- **MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem capacitatedLotSizingSetupTimes_mem_NP :
    capacitatedLotSizingSetupTimesDec ∈ Cslib.Complexity.NP := by
  classical
  let X := Polynomial.X (R := ℕ)
  refine ⟨X * (2 * (X * (2 * (X + 2) + 1)) + 1), _, lotCheckPoly, fun x => ?_⟩
  cases hx : bitDecode (α := Lot) x with
  | none => simp [capacitatedLotSizingSetupTimesDec, lotCheck, hx]
  | some i =>
    simp only [capacitatedLotSizingSetupTimesDec, hx, decide_eq_true_eq, lotCheck_eq hx]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hv, hb⟩ := lotValid.complete hf
      exact ⟨lotWitness w, by simpa [X] using lotWitness_bound hx hw hb,
        hw, by rwa [lotWitness_eq]⟩
    · rintro ⟨w, -, hw, hv⟩
      exact ⟨hw, hv.sound⟩

end MetaMathlibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimes
