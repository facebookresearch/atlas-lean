/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Subperm

/-!
# GEOMETRIC TRAVELING SALESMAN belongs to NP

A certificate consists of two lists of natural numbers: the point indices in tour order
and the rounded-up lengths of the corresponding outgoing edges, including the return edge.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Site := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Certificate := List ℕ × List ℕ

/-! ### Checking one edge -/

-- The two terms of a squared coordinate difference, with the cross term kept separate.
private def axis (a b : Bits) : ℕ × ℕ :=
  let u := decodeNat (firstFrame a) + decodeNat (afterFrame b)
  let v := decodeNat (afterFrame a) + decodeNat (firstFrame b)
  (u * u + v * v, u * v + u * v)

private theorem axis_eq {a b : Bits} {p q : ℕ × ℕ} (ha : bitDecode a = some p)
    (hb : bitDecode b = some q) :
    (toInt p - toInt q) ^ 2 = ((axis a b).1 : ℤ) - (axis a b).2 := by
  obtain ⟨hp, hp'⟩ := decode_pair_fields ha
  obtain ⟨hq, hq'⟩ := decode_pair_fields hb
  simp only [axis, toInt, Option.some.inj hp, Option.some.inj hp', Option.some.inj hq,
    Option.some.inj hq']
  push_cast
  ring

-- For squared distance L - R, require L ≤ R + c² and, unless c = 0, R + c² + 1 < L + 2c.
private def edge (a b d : Bits) : Bool :=
  let x := axis (firstFrame a) (firstFrame b)
  let y := axis (afterFrame a) (afterFrame b)
  let c := decodeNat d
  let l := x.1 + y.1
  let r := x.2 + y.2 + c * c
  !decide (r < l) && (decide (c = 0) || decide (r + 1 < l + (c + c)))

private theorem dist_le (p q : ℤ × ℤ) (c : ℕ) :
    discreteDist p q ≤ c ↔ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ (c : ℤ) ^ 2 := by
  rw [discreteDist, Nat.ceil_le, Real.sqrt_le_left (Nat.cast_nonneg _)]
  norm_cast

private theorem dist_zero (p q : ℤ × ℤ) : discreteDist p q = 0 ↔ p = q := by
  have hz := add_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2))
  rw [← Nat.le_zero, dist_le, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    show (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 0 ↔ _ = (0 : ℤ) from
      ⟨fun h => le_antisymm h hz, fun h => h.le⟩,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero, Prod.ext_iff]

private theorem rounded {m l r : ℕ} (hm : ∀ n : ℕ, m ≤ n ↔ (l : ℤ) - r ≤ (n : ℤ) ^ 2)
    (c : ℕ) : l ≤ r + c * c ∧ (c = 0 ∨ r + c * c + 1 < l + (c + c)) ↔ m = c := by
  cases c with
  | zero => simpa using (hm 0).symm
  | succ n =>
    rw [show m = n + 1 ↔ m ≤ n + 1 ∧ ¬m ≤ n by omega, hm, hm]
    simp only [Nat.succ_ne_zero, false_or, Nat.cast_add, Nat.cast_one, pow_two]
    rw [show (n + 1) * (n + 1) = n * n + (n + n) + 1 by ring,
      show ((n : ℤ) + 1) * (n + 1) = ↑(n * n) + (n + n) + 1 by push_cast; ring,
      ← Nat.cast_mul]
    omega

private theorem edge_iff {a b : Bits} {p q : Site} (ha : bitDecode a = some p)
    (hb : bitDecode b = some q) (d : Bits) :
    edge a b d = true ↔ discreteDist (point p) (point q) = decodeNat d := by
  obtain ⟨hp, hp'⟩ := decode_pair_fields ha
  obtain ⟨hq, hq'⟩ := decode_pair_fields hb
  simp only [edge, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    Bool.or_eq_true, decide_eq_true_eq]
  apply rounded
  intro n
  rw [dist_le]
  simp only [point, axis_eq hp hq, axis_eq hp' hq', Nat.cast_add]
  omega

private theorem polyAxis {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    (IsPolyTime fun s => encodeNat (axis (a s) (b s)).1) ∧
    (IsPolyTime fun s => encodeNat (axis (a s) (b s)).2) := by
  have hu := polyEncodeAdd (ha.comp polyFirstFrame) (hb.comp polyAfterFrame)
  have hv := polyEncodeAdd (ha.comp polyAfterFrame) (hb.comp polyFirstFrame)
  have huv := polyEncodeMul hu hv
  simpa only [axis, decode_encodeNat, Function.comp_apply] using And.intro
    (polyEncodeAdd (polyEncodeMul hu hu) (polyEncodeMul hv hv)) (polyEncodeAdd huv huv)

private theorem polyEdge {a b d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hd : IsPolyTime d) : IsPolyTime fun s => edge (a s) (b s) (d s) := by
  obtain ⟨hx, hx'⟩ := polyAxis (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)
  obtain ⟨hy, hy'⟩ := polyAxis (ha.comp polyAfterFrame) (hb.comp polyAfterFrame)
  have hl := polyEncodeAdd hx hy
  have hr := polyEncodeAdd (polyEncodeAdd hx' hy') (polyEncodeMul hd hd)
  simpa only [edge, decode_encodeNat, Function.comp_apply] using
    combine Bool.and (polyNotB (polyNatLt hr hl))
      (combine Bool.or (polyNatEq hd (polyConst (encodeNat 0)))
        (polyNatLt (polyEncodeAdd hr (polyConst (encodeNat 1)))
          (polyEncodeAdd hl (polyEncodeAdd hd hd))))

/-! ### Iterating over positions of a list -/

private def count (xs : Bits) := (frameMarks xs).length

private theorem count_eq {α : Type} [BitstringEncoding α] {xs : Bits} {L : List α}
    (h : bitDecode xs = some L) : count xs = L.length := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some L at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [count, blocks_decode_sound hb, frameMarks_frames, List.length_replicate]
  exact (List.mapM_eq_some_iff_forall₂.mp hm).length_eq

private def allPos (xs : Bits) (p : Bits → Bool) :=
  (List.range (count xs)).all fun j => p (encodeNat j)

private theorem polyCount {xs : Bits → Bits} (h : IsPolyTime xs) :
    IsPolyTime fun s => encodeNat (count (xs s)) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have ht := ((h.comp hm).comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  convert ht using 2 with s
  symm
  simpa [Function.comp_apply, count] using firstFrame_delimit (encodeNat (count (xs s))) []

private theorem polyAllPos {xs : Bits → Bits} {p : Bits → Bits → Bool} (h : IsPolyTime xs)
    (hp : IsPolyTime fun s => p (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => allPos (xs s) (p s) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hs := polyTabulate (h.comp hm) (polyConst [])
    (f := fun i _ => delimit (encodeNat i.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  convert polyAllF (P := p) hp hi hs using 2 with s
  have he := undelimitBlocks_flatten_delimit ((List.range (count (xs s))).map encodeNat)
  rw [List.map_map, ← List.flatMap_def] at he
  simp only [Function.comp_def, count] at he
  simp only [allF, List.length_replicate, Function.comp_def, count, he, List.all_map, id_eq,
    allPos]

/-! ### Bit-string verifier -/

private def visit (ps ts j : Bits) := frameAt (frameAt j ts) ps

private def successor (ts j : Bits) :=
  let k := encodeNat (decodeNat j + 1)
  if frameLt k ts then k else []

private def distinct (xs : Bits) (eq : Bits → Bits → Bool) :=
  allPos xs fun j => allPos xs fun k =>
    decide (decodeNat j = decodeNat k) || !eq (frameAt j xs) (frameAt k xs)

private theorem polyDistinct {xs : Bits → Bits} (hx : IsPolyTime xs)
    {eq : Bits → Bits → Bool}
    (he : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b →
      IsPolyTime fun s => eq (a s) (b s)) : IsPolyTime fun s => distinct (xs s) eq := by
  unfold distinct
  apply polyAllPos hx
  apply polyAllPos (polyFirstFrame.comp hx)
  have hl := polyFirstFrame.comp (polyFirstFrame.comp hx)
  have hj := polyFirstFrame.comp polyAfterFrame
  exact combine Bool.or (polyNatEq hj polyAfterFrame)
    (polyNotB (he (polyFrameAt hj hl) (polyFrameAt polyAfterFrame hl)))

private def charges (ps ts cs : Bits) :=
  allPos ts fun j => edge (visit ps ts j) (visit ps ts (successor ts j)) (frameAt j cs)

-- The target field of the PARTITION reduction is the sum, also for noncanonical payloads.
private def check (ps b ts cs : Bits) :=
  frameLt [] ps && decide (0 < decodeNat b) &&
  frameCountEq (encodeNat (count ts)) ps && frameCountEq (encodeNat (count ts)) cs &&
  !decide (decodeNat b < decodeNat (firstFrame (Partition.reduceToSubsetSum cs))) &&
  allPos ts (fun j => frameLt (frameAt j ts) ps) &&
  distinct ps (fun a b => edge a b []) &&
  distinct ts (fun a b => decide (decodeNat a = decodeNat b)) && charges ps ts cs

private def verify (q : Bits × Bits) :=
  (bitDecode (α := GeometricTravelingSalesmanInstance) q.1).isSome &&
  (bitDecode (α := Certificate) q.2).isSome &&
  check (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (afterFrame q.2)

private theorem polyVisit {ps ts j : Bits → Bits} (hp : IsPolyTime ps) (ht : IsPolyTime ts)
    (hj : IsPolyTime j) : IsPolyTime fun s => visit (ps s) (ts s) (j s) :=
  polyFrameAt (polyFrameAt hj ht) hp

private theorem polyCheck {ps b ts cs : Bits → Bits} (hp : IsPolyTime ps) (hb : IsPolyTime b)
    (ht : IsPolyTime ts) (hc : IsPolyTime cs) :
    IsPolyTime fun s => check (ps s) (b s) (ts s) (cs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hi := hF.comp ht
  have hx := hF.comp hp
  have hv : IsPolyTime fun s => allPos (ts s) (fun j => frameLt (frameAt j (ts s)) (ps s)) := by
    apply polyAllPos ht
    exact polyFrameLt (polyFrameAt hA hi) hx
  have hd := polyDistinct hp (eq := fun a b => edge a b [])
    (fun ha hb => polyEdge ha hb (polyConst []))
  have hu := polyDistinct ht (eq := fun a b => decide (decodeNat a = decodeNat b)) polyNatEq
  have he : IsPolyTime fun s => charges (ps s) (ts s) (cs s) := by
    unfold charges
    apply polyAllPos ht
    have hs : IsPolyTime fun s => encodeNat (decodeNat (afterFrame s) + 1) := by
      simpa only [decode_encodeNat] using polyEncodeAdd hA (polyConst (encodeNat 1))
    have hn := polyIte (polyFrameLt hs hi) hs (polyConst [])
    exact polyEdge (polyVisit hx hi hA) (polyVisit hx hi hn) (polyFrameAt hA (hF.comp hc))
  have hb' : IsPolyTime fun s => decide (0 < decodeNat (b s)) := polyNatLt (polyConst []) hb
  have hn := polyCount ht
  have hsum := (hc.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hF
  have hpos := combine Bool.and (polyFrameLt (polyConst []) hp) hb'
  have hlen := combine Bool.and (combine Bool.and hpos (polyFrameCountEq hn hp))
    (polyFrameCountEq hn hc)
  have hcost := combine Bool.and hlen (polyNotB (polyNatLt hb hsum))
  have hvalid := combine Bool.and (combine Bool.and hcost hv) hd
  exact combine Bool.and (combine Bool.and hvalid hu) he

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable GeometricTravelingSalesmanInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hpair hpair)) polyDecodable_nat
  have hl := polyDecodable_list polyDecodable_nat
  have hcert : PolyDecodable Certificate := polyDecodable_prod hl hl
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hcert _ hw))
    (polyCheck (hx.comp polyFirstFrame) (hx.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-! ### Correctness on decoded instances -/

private theorem index_decode {α : Type} [BitstringEncoding α] {xs : Bits} {l : List α}
    (h : bitDecode xs = some l) {j : ℕ} (hj : j < l.length) :
    bitDecode (frameAt (encodeNat j) xs) = some l[j] := by
  simpa only [decode_encodeNat] using frameAt_decode h (j := encodeNat j) (by simpa)

private theorem distinct_iff {α β : Type} [BitstringEncoding α] {xs : Bits} {l : List α}
    (h : bitDecode xs = some l) (f : α → β) {eq : Bits → Bits → Bool}
    (he : ∀ {a b : Bits} {p q : α}, bitDecode a = some p → bitDecode b = some q →
      (eq a b = true ↔ f p = f q)) : distinct xs eq = true ↔ (l.map f).Nodup := by
  simp only [distinct, allPos, count_eq h, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, decode_encodeNat, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hd
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_map] at hi hj
    simp only [List.getElem_map]
    exact fun hh => (hd i hi j hj).resolve_left hij.ne
      ((he (index_decode h hi) (index_decode h hj)).mpr hh)
  · intro hd i hi j hj
    apply or_iff_not_imp_right.mpr
    intro hh
    apply (hd.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).mp
    simpa only [List.getElem_map] using
      (he (index_decode h hi) (index_decode h hj)).mp (not_not.mp hh)

private theorem successor_eq {ts : Bits} {t : List ℕ} (ht : bitDecode ts = some t)
    {j : ℕ} (hj : j < t.length) :
    successor ts (encodeNat j) = encodeNat ((j + 1) % t.length) := by
  simp only [successor, frameLt_decode ht, decode_encodeNat, decide_eq_true_eq]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h]
  · rw [show j + 1 = t.length by omega, Nat.mod_self]
    rfl

private noncomputable def costs (P : List Site) (t : List ℕ) :=
  (List.range t.length).map fun j =>
    discreteDist ((P.map point).getD (t.getD j 0) (0, 0))
      ((P.map point).getD (t.getD ((j + 1) % t.length) 0) (0, 0))

private theorem charges_iff {ps ts cs : Bits} {P : List Site} {t c : List ℕ}
    (hp : bitDecode ps = some P) (ht : bitDecode ts = some t) (hc : bitDecode cs = some c)
    (hl : c.length = t.length) (hv : ∀ j, ∀ hj : j < t.length, t[j] < P.length) :
    charges ps ts cs = true ↔ costs P t = c := by
  have loc (j : ℕ) (hj : j < t.length) :
      bitDecode (visit ps ts (encodeNat j)) = some (P[t[j]]'(hv j hj)) := by
    have he : decodeNat (frameAt (encodeNat j) ts) = t[j] := Option.some.inj (index_decode ht hj)
    simpa only [visit, he] using frameAt_decode hp (j := frameAt (encodeNat j) ts)
      (by rw [he]; exact hv j hj)
  have len : (costs P t).length = t.length := by simp [costs]
  have step (j : ℕ) (hj : j < t.length) :
      edge (visit ps ts (encodeNat j)) (visit ps ts (successor ts (encodeNat j)))
        (frameAt (encodeNat j) cs) = true ↔
          (costs P t)[j]'(by omega) = c[j]'(by omega) := by
    have hk := Nat.mod_lt (j + 1) (Nat.zero_lt_of_lt hj)
    rw [successor_eq ht hj, edge_iff (loc j hj) (loc _ hk),
      show decodeNat (frameAt (encodeNat j) cs) = c[j]'(by omega) from
        Option.some.inj (index_decode hc (by omega))]
    simp only [costs, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (show t[j] < (P.map point).length
        by simpa using hv j hj), List.getD_eq_getElem _ _ (show t[(j + 1) % t.length] <
        (P.map point).length by simpa using hv _ hk)]
  simp only [charges, allPos, count_eq ht, List.all_eq_true, List.mem_range]
  exact ⟨fun h => List.ext_getElem (len.trans hl.symm) fun j hj _ =>
    (step j (by omega)).mp (h j (by omega)), fun h j hj => (step j hj).mpr (by simp [h])⟩

private theorem verify_iff {x w : Bits} {P : List Site} {B : ℕ} {t c : List ℕ}
    (hx : bitDecode x = some (P, B)) (hw : bitDecode w = some (t, c)) :
    verify (x, w) = true ↔ WellFormed (P, B) ∧ t.Perm (List.range P.length) ∧
      costs P t = c ∧ c.sum ≤ B := by
  obtain ⟨hp, hb⟩ := decode_pair_fields hx
  obtain ⟨ht, hc⟩ := decode_pair_fields hw
  have hd := distinct_iff hp point (eq := fun a b => edge a b []) (by
    intro a b p q ha hb
    rw [edge_iff ha hb, show decodeNat [] = 0 by rfl, dist_zero])
  have hu := distinct_iff ht id (eq := fun a b => decide (decodeNat a = decodeNat b)) (by
    intro a b p q ha hb
    simp only [decide_eq_true_eq, Option.some.inj ha, Option.some.inj hb, id_eq])
  have hv : allPos (firstFrame w) (fun j => frameLt (frameAt j (firstFrame w)) (firstFrame x)) =
      true ↔ ∀ j, ∀ hj : j < t.length, t[j] < P.length := by
    simp only [allPos, count_eq ht, List.all_eq_true, List.mem_range, frameLt_decode hp,
      decide_eq_true_eq]
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [show decodeNat (frameAt (encodeNat j) (firstFrame w)) = t[j] from
        Option.some.inj (index_decode ht hj)]
  simp only [verify, check, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    frameLt_decode hp [], frameCountEq_decode hp, frameCountEq_decode hc, count_eq ht,
    Partition.reduceToSubsetSum, hc, Cslib.Complexity.Karp.encodeSS, firstFrame_delimit,
    decode_encodeNat, show decodeNat [] = 0 by rfl, Option.some.inj hb, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, hd, hu, List.map_id_fun, hv, and_assoc]
  constructor
  · rintro ⟨hP, hB, hlen, hl, hsum, hbound, hpoints, hn, he⟩
    refine ⟨⟨hP, hpoints, hB⟩, ?_, (charges_iff hp ht hc hl hbound).mp he, hsum⟩
    apply (hn.subperm _).perm_of_length_le (by simp [hlen])
    intro v hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact List.mem_range.mpr (hbound j hj)
  · rintro ⟨⟨hP, hpoints, hB⟩, hperm, rfl, hsum⟩
    have hl : (costs P t).length = t.length := by simp [costs]
    have hbound (j : ℕ) (hj : j < t.length) : t[j] < P.length :=
      List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hj))
    have hlen := hperm.length_eq.trans List.length_range
    exact ⟨hP, hB, hlen.symm, hl, hsum, hbound, hpoints, hperm.nodup_iff.mpr List.nodup_range,
      (charges_iff hp ht hc hl hbound).mpr rfl⟩

/-! ### Certificate length and NP membership -/

private theorem short {x : Bits} {P : List Site} {B : ℕ} {t : List ℕ}
    (hx : bitDecode x = some (P, B)) (ht : t.Perm (List.range P.length))
    (hs : (costs P t).sum ≤ B) :
    (bitEncode (t, costs P t)).length ≤ 6 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  have hl := (ht.length_eq.trans List.length_range).le.trans hn
  have hi := bounded_nat_list_encode_length_le t x.length hl fun _ hv =>
    (List.mem_range.mp (ht.mem_iff.mp hv)).trans_le hn
  have hb : B.size ≤ x.length + 1 := by
    have he : decodeNat (afterFrame x) = B := Option.some.inj (decode_pair_fields hx).2
    rw [← he]
    exact (MinimumEquivalentDigraph.size_decodeNat_le _).trans
      (Nat.succ_le_succ (length_afterFrame_le x))
  have hc := list_nat_encode_length_le (costs P t) (x.length + 1) fun _ hm =>
    (Nat.size_le_size ((List.le_sum_of_mem hm).trans hs)).trans hb
  rw [show (costs P t).length = t.length by simp [costs]] at hc
  have hd := hc.trans (Nat.mul_le_mul_right _ hl)
  change (delimit (bitEncode t) ++ bitEncode (costs P t)).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

/-- **GEOMETRIC TRAVELING SALESMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem geometricTravelingSalesman_mem_NP :
    geometricTravelingSalesmanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 6 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GeometricTravelingSalesmanInstance) x with
  | none => simp [geometricTravelingSalesmanDec, hx, verify]
  | some i =>
    obtain ⟨P, B⟩ := i
    simp only [geometricTravelingSalesmanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, t, ht, hs⟩
      refine ⟨bitEncode (t, costs P t), by simpa using short hx ht hs, ?_⟩
      exact (verify_iff hx (bitDecode_bitEncode (t, costs P t))).mpr ⟨hw, ht, rfl, hs⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some tc =>
        obtain ⟨t, c⟩ := tc
        obtain ⟨hi, ht, rfl, hs⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, t, ht, hs⟩

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman
