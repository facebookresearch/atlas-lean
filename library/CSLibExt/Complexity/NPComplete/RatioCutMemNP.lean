/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RatioCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.List.Forall2

/-!
# RATIO-CUT belongs to NP

The certificate is a list of binary vertex labels for one side of the cut. Repeated labels
are allowed. The demand across the cut must be positive and the capacity must be at most
`K` times that demand.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RatioCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private abbrev Row := ℕ × ℕ × ℕ

private def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := RatioCutInstance) q.1, bitDecode (α := List ℕ) q.2 with
  | some i, some L =>
    have : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
    decide (WellFormed i ∧ (∀ v ∈ L, v < i.1) ∧ 0 < demand i L.toFinset ∧
      capacity i L.toFinset ≤ i.2.2.2 * demand i L.toFinset)
  | _, _ => false

/-! ### Reading the edge and commodity lists -/

-- Emit one frame per row. Its payload can depend on the certificate `w`.
private def mapRows (f : Bits → Bits → Bits) (w xs : Bits) : Bits :=
  (List.range (frameMarks xs).length).flatMap fun j => delimit (f w (frameAt (encodeNat j) xs))

private theorem polyMapRows {f : Bits → Bits → Bits}
    (hf : ∀ {w b : Bits → Bits}, IsPolyTime w → IsPolyTime b → IsPolyTime fun s => f (w s) (b s))
    {w xs : Bits → Bits} (hw : IsPolyTime w) (hx : IsPolyTime xs) :
    IsPolyTime fun s => mapRows f (w s) (xs s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hi : IsPolyTime fun s => encodeNat (firstFrame s).length := by
    have framed := polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength
    simpa only [Function.comp_def, firstFrame_delimit] using
      (polyAppend framed (polyConst [])).comp polyFirstFrame
  have ht := polyTabulate (hx.comp hm) (polyPack hw hx)
    (f := fun i c => delimit (f (firstFrame c) (frameAt (encodeNat i.length) (afterFrame c))))
    ((hf (polyAfterFrame.comp polyFirstFrame)
      (polyFrameAt hi (polyAfterFrame.comp polyAfterFrame))).comp polyDelimit)
  simpa only [mapRows, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    Function.comp_apply] using ht

private theorem mapRows_decode {α : Type} [BitstringEncoding α] {f : Bits → Bits → Bits}
    {F : Row → α} {w xs : Bits} {rs : List Row} (hx : bitDecode xs = some rs)
    (hf : ∀ b r, bitDecode b = some r → bitDecode (f w b) = some (F r)) :
    bitDecode (mapRows f w xs) = some (rs.map F) := by
  obtain ⟨ps, rfl, hp⟩ := MinimumEquivalentDigraph.list_frames hx
  have hread : (List.range ps.length).map
      (fun j => frameAt (encodeNat j) (ps.map delimit).flatten) = ps := by
    apply List.ext_getElem
    · simp
    · intro j _ hj
      simp [frameAt, undelimitBlocks_flatten_delimit, List.getD, hj]
  have hmap : mapRows f w (ps.map delimit).flatten = ((ps.map (f w)).map delimit).flatten := by
    rw [mapRows, frameMarks_frames, List.length_replicate, List.flatMap_def]
    conv => rhs; rw [← hread]
    simp only [List.map_map, Function.comp_def]
  rw [hmap]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂,
    List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hp.imp hf

private def valid (n b : Bits) : Bool :=
  let u := decodeNat (firstFrame b)
  let v := decodeNat (firstFrame (afterFrame b))
  decide (u < decodeNat n) && decide (v < decodeNat n) && !decide (u = v)

private theorem valid_iff {n xs : Bits} {rs : List Row} (hx : bitDecode xs = some rs) :
    allF valid n xs = true ↔
      ∀ r ∈ rs, r.1 < decodeNat n ∧ r.2.1 < decodeNat n ∧ r.1 ≠ r.2.1 := by
  rw [allF_decode (Q := fun r => decide (r.1 < decodeNat n) && decide (r.2.1 < decodeNat n) &&
    !decide (r.1 = r.2.1)) hx]
  · simp [and_assoc]
  · intro b r hb
    obtain ⟨hu, ht⟩ := decode_pair_fields hb
    simp only [valid, Option.some.inj hu, Option.some.inj (decode_pair_fields ht).1]

/-! ### Unordered edge keys -/

private def key (r : Row) : ℕ × ℕ :=
  if r.1 < r.2.1 then (r.1, r.2.1) else (r.2.1, r.1)

private def keyBits (_ b : Bits) :=
  let u := firstFrame b
  let v := firstFrame (afterFrame b)
  if decide (decodeNat u < decodeNat v) then delimit u ++ v else delimit v ++ u

private theorem keys_decode {xs : Bits} {rs : List Row} (hx : bitDecode xs = some rs) :
    bitDecode (mapRows keyBits [] xs) = some (rs.map key) := by
  refine mapRows_decode hx fun b r hb => ?_
  obtain ⟨hu, ht⟩ := decode_pair_fields hb
  have hv := (decode_pair_fields ht).1
  simp only [keyBits, Option.some.inj hu, Option.some.inj hv, decide_eq_true_eq, key]
  split <;> simp [bitDecode_prod_eq, hu, hv]

private theorem keys_iff (rs : List Row) :
    (rs.map key).Nodup ↔ rs.Nodup ∧ ∀ r ∈ rs, ∀ t ∈ rs,
      (r.1 = t.1 ∧ r.2.1 = t.2.1 ∨ r.1 = t.2.1 ∧ r.2.1 = t.1) → r = t := by
  have hkey (r t : Row) : key r = key t ↔
      r.1 = t.1 ∧ r.2.1 = t.2.1 ∨ r.1 = t.2.1 ∧ r.2.1 = t.1 := by
    unfold key
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  simp only [← hkey]
  exact ⟨fun h => ⟨h.of_map key, List.inj_on_of_nodup_map h⟩, fun ⟨h, hi⟩ => h.map_on hi⟩

/-! ### Capacity and demand -/

private def listed (w u : Bits) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) u w

private theorem listed_eq {w : Bits} {L : List ℕ} (hw : bitDecode w = some L) (u : Bits) :
    listed w u = decide (decodeNat u ∈ L.toFinset) := by
  rw [listed, anyF_decode (Q := fun v => decide (decodeNat u = v)) hw
    (fun _ _ h => by rw [Option.some.inj h])]
  rw [Bool.eq_iff_iff]
  simp

private def contribution (w b : Bits) : Bits :=
  if listed w (firstFrame b) ≠ listed w (firstFrame (afterFrame b)) then
    afterFrame (afterFrame b) else []

private def total (w xs : Bits) :=
  firstFrame (Partition.reduceToSubsetSum (mapRows contribution w xs))

private theorem total_eq {w xs : Bits} {L : List ℕ} {rs : List Row}
    (hw : bitDecode w = some L) (hx : bitDecode xs = some rs) :
    decodeNat (total w xs) = ((rs.filter fun r =>
      decide (r.1 ∈ L.toFinset) ≠ decide (r.2.1 ∈ L.toFinset)).map fun r => r.2.2).sum := by
  let crosses (r : Row) := decide (decide (r.1 ∈ L.toFinset) ≠ decide (r.2.1 ∈ L.toFinset))
  let weight (r : Row) := if crosses r then r.2.2 else 0
  have hm : bitDecode (mapRows contribution w xs) = some (rs.map weight) := by
    refine mapRows_decode hx fun b r hb => ?_
    obtain ⟨hu, ht⟩ := decode_pair_fields hb
    obtain ⟨hv, hc⟩ := decode_pair_fields ht
    simp only [contribution, listed_eq hw, Option.some.inj hu, Option.some.inj hv, weight, crosses,
      decide_eq_true_eq]
    split
    · exact hc
    · rfl
  simp only [total, Partition.reduceToSubsetSum, hm, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, decode_encodeNat]
  clear hm hx
  change (rs.map weight).sum = ((rs.filter crosses).map fun r => r.2.2).sum
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases h : crosses r <;> simp [weight, h]

private theorem polyTotal {w xs : Bits → Bits} (hw : IsPolyTime w) (hx : IsPolyTime xs) :
    IsPolyTime fun s => total (w s) (xs s) := by
  have mem {u L : Bits → Bits} (hu : IsPolyTime u) (hL : IsPolyTime L) :
      IsPolyTime fun s => listed (L s) (u s) :=
    polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b))
      (polyNatEq polyFirstFrame polyAfterFrame) hu hL
  have row {L b : Bits → Bits} (hL : IsPolyTime L) (hb : IsPolyTime b) :
      IsPolyTime fun s => contribution (L s) (b s) := by
    have h := combine (fun a b => decide (a ≠ b)) (mem (hb.comp polyFirstFrame) hL)
      (mem ((hb.comp polyAfterFrame).comp polyFirstFrame) hL)
    simpa only [contribution, decide_eq_true_eq, Function.comp_apply] using
      polyIte h ((hb.comp polyAfterFrame).comp polyAfterFrame) (polyConst [])
  exact ((polyMapRows (f := contribution) row hw hx).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame

/-! ### The polynomial-time check -/

private def check (unique : Bits → Bool) (n es qs k w : Bits) : Bool :=
  unique (mapRows keyBits [] es) && allF valid n es && allF valid n qs &&
    decide (0 < decodeNat k) && allF (fun a v => decide (decodeNat v < decodeNat a)) n w &&
    decide (0 < decodeNat (total w qs)) &&
    decide (decodeNat (total w es) * 1 ≤ decodeNat k * decodeNat (total w qs))

private theorem check_iff {unique : Bits → Bool}
    (hu : ∀ x (E : List (ℕ × ℕ)), bitDecode x = some E → (unique x = true ↔ E.Nodup))
    {x w : Bits} {i : RatioCutInstance} {L : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some L) :
    check unique (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame x))) w = true ↔
    WellFormed i ∧ (∀ v ∈ L, v < i.1) ∧ 0 < demand i L.toFinset ∧
      capacity i L.toFinset ≤ i.2.2.2 * demand i L.toFinset := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, ht'⟩ := decode_pair_fields ht
  obtain ⟨hq, hk⟩ := decode_pair_fields ht'
  have hl := allF_decode (P := fun a v => decide (decodeNat v < decodeNat a))
    (Q := fun v => decide (v < i.1)) (c := firstFrame x) hw
    (fun _ _ h => by rw [Option.some.inj h, Option.some.inj hn])
  simp only [check, Bool.and_eq_true, hu _ _ (keys_decode he), keys_iff, valid_iff he,
    valid_iff hq, hl, List.all_eq_true, total_eq hw he, total_eq hw hq, mul_one,
    Option.some.inj hn, Option.some.inj hk, decide_eq_true_eq, WellFormed, capacity, demand,
    and_assoc]
  exact and_congr_right fun _ => and_left_comm

private theorem polyCheck {unique : Bits → Bool} (hu : IsPolyTime unique)
    {n es qs k w : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime es)
    (hq : IsPolyTime qs) (hk : IsPolyTime k) (hw : IsPolyTime w) :
    IsPolyTime fun s => check unique (n s) (es s) (qs s) (k s) (w s) := by
  have keys {c b : Bits → Bits} (_ : IsPolyTime c) (hb : IsPolyTime b) :
      IsPolyTime fun s => keyBits (c s) (b s) := by
    have u := hb.comp polyFirstFrame
    have v := (hb.comp polyAfterFrame).comp polyFirstFrame
    exact polyIte (polyNatLt u v) (polyPack u v) (polyPack v u)
  have hd := (polyMapRows (f := keyBits) keys (polyConst []) he).comp hu
  have u := polyAfterFrame.comp polyFirstFrame
  have v := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ends : IsPolyTime fun s => valid (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt u polyFirstFrame) (polyNatLt v polyFirstFrame))
      (polyNotB (polyNatEq u v))
  have hg := combine Bool.and (combine Bool.and hd (polyAllF (P := valid) ends hn he))
    (polyAllF (P := valid) ends hn hq)
  have hl := polyAllF (P := fun a b => decide (decodeNat b < decodeNat a))
    (polyNatLt polyAfterFrame polyFirstFrame) hn hw
  have hD := polyTotal hw hq
  have hC := polyTotal hw he
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hg
    (polyNatLt (polyConst []) hk)) hl) (polyNatLt (polyConst []) hD))
    (polyNatMulLe hC (polyConst [true]) hk hD)

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨unique, hu, spec⟩ := MinimumEquivalentDigraph.exists_polyNodupPairs
  have hread : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hread
  have hw := polyAfterFrame.comp hread
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod rows (polyDecodable_prod rows polyDecodable_nat))
  have dec := combine Bool.and (input _ hx) (polyDecodable_list polyDecodable_nat _ hw)
  have ht := hx.comp polyAfterFrame
  have ht' := ht.comp polyAfterFrame
  have hc := polyCheck hu (hx.comp polyFirstFrame) (ht.comp polyFirstFrame)
    (ht'.comp polyFirstFrame) (ht'.comp polyAfterFrame) hw
  refine polyFromRaw (combine Bool.and dec hc) ?_
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  cases hi : bitDecode (α := RatioCutInstance) x with
  | none => simp [verify, hi]
  | some i =>
    cases hL : bitDecode (α := List ℕ) w with
    | none => simp [verify, hL]
    | some L =>
      rw [Bool.eq_iff_iff]
      simp only [verify, hi, hL, Option.isSome_some, Bool.and_eq_true, true_and,
        check_iff spec hi hL, decide_eq_true_eq]

/-! ### A sparse cut certificate -/

-- Only labels occurring in an edge or commodity can affect the two sums.
private theorem small_side {x : Bits} {i : RatioCutInstance} (hx : bitDecode x = some i)
    (V : Finset ℕ) (hv : ∀ v ∈ V, v < i.1) :
    ∃ L : List ℕ, (bitEncode L).length ≤ 4 * x.length * (2 * (x.length + 1) + 1) ∧
      (∀ v ∈ L, v < i.1) ∧ demand i L.toFinset = demand i V ∧
      capacity i L.toFinset = capacity i V := by
  let rs := i.2.1 ++ i.2.2.1
  let labels := rs.map Prod.fst ++ rs.map (fun r => r.2.1)
  let L := labels.filter fun v => v ∈ V
  have hL (v : ℕ) (h : v ∈ L) : v < i.1 := hv v (of_decide_eq_true (List.mem_filter.mp h).2)
  have agree (xs : List Row) (h : xs ⊆ rs) :
      (xs.filter fun r => decide (r.1 ∈ L.toFinset) ≠ decide (r.2.1 ∈ L.toFinset)) =
      (xs.filter fun r => decide (r.1 ∈ V) ≠ decide (r.2.1 ∈ V)) := by
    apply List.filter_congr
    intro r hr
    have hu : r.1 ∈ labels := List.mem_append_left _ (List.mem_map.mpr ⟨r, h hr, rfl⟩)
    have ht : r.2.1 ∈ labels := List.mem_append_right _ (List.mem_map.mpr ⟨r, h hr, rfl⟩)
    simp [L, hu, ht]
  refine ⟨L, ?_, hL, ?_, ?_⟩
  · obtain ⟨hn, ht⟩ := decode_pair_fields hx
    have hsize : i.1.size ≤ x.length + 1 := by
      rw [← Option.some.inj hn]
      have := length_frames x
      exact (MinimumEquivalentDigraph.size_decodeNat_le _).trans (by omega)
    have hlen : L.length ≤ 4 * x.length := by
      have he := decoded_middle_list_length_le hx
      have hq := decoded_middle_list_length_le ht
      have hr : rs.length ≤ x.length + x.length := by
        rw [List.length_append]
        exact Nat.add_le_add he (hq.trans (length_afterFrame_le x))
      apply (List.length_filter_le _ _).trans
      simp only [labels, List.length_append, List.length_map]
      exact (Nat.add_le_add hr hr).trans (by omega)
    exact (list_nat_encode_length_le L (x.length + 1) fun v h =>
      (Nat.size_le_size (hL v h).le).trans hsize).trans (Nat.mul_le_mul_right _ hlen)
  · unfold demand
    rw [agree _ (List.subset_append_right _ _)]
  · unfold capacity
    rw [agree _ (List.subset_append_left _ _)]

/-- **RATIO-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem ratioCut_mem_NP :
    ratioCutDec ∈ Cslib.Complexity.NP := by
  refine ⟨4 * Polynomial.X * (2 * (Polynomial.X + 1) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := RatioCutInstance) x with
  | none => simp [ratioCutDec, verify, hx]
  | some i =>
    simp only [ratioCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hf, V, hv, hd, hc⟩
      obtain ⟨L, hl, hb, hD, hC⟩ := small_side hx V hv
      refine ⟨bitEncode L, by simpa using hl, ?_⟩
      simpa [verify, hx, bitDecode_bitEncode, hf, hD, hC, hd, hc] using hb
    · rintro ⟨w, _, hw⟩
      cases hL : bitDecode (α := List ℕ) w with
      | none => simp [verify, hL] at hw
      | some L =>
        simp only [verify, hx, hL, decide_eq_true_eq] at hw
        exact ⟨hw.1, L.toFinset, fun v h => hw.2.1 v (List.mem_toFinset.mp h), hw.2.2⟩

end MetaMathlibExt.Complexity.NPComplete.RatioCut
