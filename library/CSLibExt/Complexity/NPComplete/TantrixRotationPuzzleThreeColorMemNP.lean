/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate

/-!
# The three-color Tantrix rotation puzzle belongs to NP

A certificate is a list of rotation amounts, one in `0, …, 5` for each placed tile in
instance order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open TantrixRotationPuzzle
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Tile := (ℕ × ℕ) × List ℕ

/-! ### Checking one tile -/

private def colorWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [0, 1, 2].flatMap fun c => (colorWords n).map (c :: ·)

private theorem mem_colorWords (s : List ℕ) (n : ℕ) :
    s ∈ colorWords n ↔ s.length = n ∧ ∀ c ∈ s, c < 3 := by
  induction n generalizing s with
  | zero => cases s <;> simp [colorWords]
  | succ n ih =>
    cases s with
    | nil => simp [colorWords]
    | cons a s =>
      simp only [colorWords, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨c, hc, t, ht, h⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        obtain ⟨hl, hs⟩ := (ih _).mp ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        exact ⟨congrArg Nat.succ hl, fun d hd => (List.mem_cons.mp hd).elim
          (fun e => by subst d; omega) (hs d)⟩
      · rintro ⟨hl, h⟩
        have ha := h a (by simp)
        refine ⟨a, by simp; omega, s, (ih s).mpr ⟨Nat.succ.inj hl, ?_⟩, rfl⟩
        exact fun d hd => h d (List.mem_cons_of_mem _ hd)

private def allowedColors : List (List ℕ) :=
  (colorWords 6).filter fun s => by
    letI : Decidable (IsTantrixTile s) := by unfold IsTantrixTile; infer_instance
    exact decide (IsTantrixTile s)

private theorem mem_allowedColors (s : List ℕ) :
    s ∈ allowedColors ↔ IsTantrixTile s ∧ ∀ c ∈ s, c < 3 := by
  simp only [allowedColors, List.mem_filter, decide_eq_true_eq, mem_colorWords]
  exact ⟨fun ⟨⟨_, hc⟩, ht⟩ => ⟨ht, hc⟩,
    fun ⟨ht, hc⟩ => ⟨⟨ht.1, hc⟩, ht⟩⟩

private def colorsEq (s t : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] s t

private theorem colorsEq_decode {s t : Bits} {u v : List ℕ}
    (hs : bitDecode s = some u) (ht : bitDecode t = some v) :
    colorsEq s t = decide (u = v) := by
  rw [colorsEq, all2_decode hs ht (Q := fun a b => decide (a = b))
    (fun a b _ _ ha hb => by rw [Option.some.inj ha, Option.some.inj hb])]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, hp⟩
    apply List.ext_getElem hl
    intro j hj hk
    have hp' := hp _ (List.getElem_mem (l := u.zip v) (n := j) (by simp; omega))
    rw [List.getElem_zip] at hp'
    exact hp'
  · rintro rfl
    exact ⟨rfl, fun p hp => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp; simp⟩

private def tileOk (s : Bits) : Bool :=
  allowedColors.any fun u => colorsEq s (bitEncode u)

private theorem tileOk_iff {s : Bits} {u : List ℕ} (hs : bitDecode s = some u) :
    tileOk s = true ↔ IsTantrixTile u ∧ ∀ c ∈ u, c < 3 := by
  simp only [tileOk, List.any_eq_true, colorsEq_decode hs (bitDecode_bitEncode _),
    decide_eq_true_eq]
  exact ⟨fun ⟨v, hv, h⟩ => (mem_allowedColors u).mp (h.symm ▸ hv),
    fun h => ⟨u, (mem_allowedColors u).mpr h, rfl⟩⟩

private def entryOk (_ t r : Bits) : Bool :=
  tileOk (afterFrame t) && decide (decodeNat r < 6)

private theorem polyEntryOk : IsPolyTime fun s =>
    entryOk (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have tests (ts : List (List ℕ)) : IsPolyTime fun s =>
      ts.any fun u => colorsEq (afterFrame (firstFrame (afterFrame s))) (bitEncode u) := by
    induction ts with
    | nil => exact combine (fun _ _ => false) polyIsEmpty polyIsEmpty
    | cons t ts ih =>
      exact combine Bool.or
        (polyAll2 (polyNatEq (a.comp f) (a.comp a)) (polyConst []) ((a.comp f).comp a)
          (polyConst (bitEncode t))) ih
  exact combine Bool.and (tests allowedColors) (polyNatLt (a.comp a) (polyConst (encodeNat 6)))

private theorem entries_iff {x w : Bits} {i : TantrixRotationPuzzleInstance} {rs : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    all2 entryOk [] x w = true ↔ rs.length = i.length ∧
      (∀ t ∈ i, IsTantrixTile t.2 ∧ ∀ c ∈ t.2, c < 3) ∧ ∀ r ∈ rs, r < 6 := by
  classical
  let ok (t : Tile) (r : ℕ) := decide ((IsTantrixTile t.2 ∧ ∀ c ∈ t.2, c < 3) ∧ r < 6)
  rw [all2_decode hx hw (Q := ok) (fun t r a b ht hr => by
    obtain ⟨p, u⟩ := a
    have hb : decodeNat r = b := Option.some.inj hr
    rw [Bool.eq_iff_iff]
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, ok, hb,
      tileOk_iff (decode_pair_fields ht).2])]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ok]
  refine ⟨fun ⟨hl, h⟩ => ⟨hl.symm, ?_, ?_⟩, fun ⟨hl, ht, hr⟩ => ⟨hl.symm, ?_⟩⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have h' := h _ (List.getElem_mem (l := i.zip rs) (n := j) (by simp; omega))
    simpa only [List.getElem_zip] using h'.1
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have h' := h _ (List.getElem_mem (l := i.zip rs) (n := j) (by simp; omega))
    simpa only [List.getElem_zip] using h'.2
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip]
    exact ⟨ht _ (List.getElem_mem _), hr _ (List.getElem_mem _)⟩

/-! ### Checking neighboring tiles -/

private def colIndex (e : ℕ) (turns : List ℕ) (r : Bits) : Bits :=
  turns.foldr (fun d rest => if decodeNat r = d then encodeNat ((e + d) % 6) else rest) []

private theorem colIndex_eq (e : ℕ) {turns : List ℕ} {r : Bits} (hr : decodeNat r ∈ turns) :
    colIndex e turns r = encodeNat ((e + decodeNat r) % 6) := by
  induction turns with
  | nil => simp at hr
  | cons d ds ih =>
    by_cases hd : decodeNat r = d
    · simp [colIndex, hd]
    · simpa [colIndex, hd] using ih (by simpa [hd] using hr)

private theorem polyColIndex (e : ℕ) (turns : List ℕ) {r : Bits → Bits} (hr : IsPolyTime r) :
    IsPolyTime fun s => colIndex e turns (r s) := by
  induction turns with
  | nil => exact polyConst []
  | cons d ds ih =>
    simpa only [colIndex, List.foldr_cons, decode_encodeNat, decide_eq_true_eq] using
      polyIte (polyNatEq hr (polyConst (encodeNat d))) (polyConst (encodeNat ((e + d) % 6))) ih

private def edgeColor (e : ℕ) (t r : Bits) : Bits :=
  frameAt (colIndex e (List.range 6) r) (afterFrame t)

private theorem edgeColor_decode (e : ℕ) {t r : Bits} {a : Tile}
    (ht : bitDecode t = some a) (hl : a.2.length = 6) (hr : decodeNat r < 6) :
    decodeNat (edgeColor e t r) = colorAt a.2 (decodeNat r) e := by
  obtain ⟨p, u⟩ := a
  have hc : decodeNat (encodeNat ((e + decodeNat r) % 6)) < u.length := by
    rw [decode_encodeNat, hl]
    exact Nat.mod_lt _ (by decide)
  rw [edgeColor, colIndex_eq e (List.mem_range.mpr hr), colorAt]
  have he := Option.some.inj (frameAt_decode (decode_pair_fields ht).2 hc)
  simpa only [decode_encodeNat,
    List.getD_eq_getElem _ _ (by simpa only [decode_encodeNat] using hc)] using he

private def coordX (t : Bits) : Bits := firstFrame (firstFrame t)
private def coordY (t : Bits) : Bits := afterFrame (firstFrame t)

private theorem coords_decode {t : Bits} {a : Tile} (h : bitDecode t = some a) :
    decodeNat (coordX t) = a.1.1 ∧ decodeNat (coordY t) = a.1.2 := by
  obtain ⟨⟨u, v⟩, cs⟩ := a
  obtain ⟨hu, hv⟩ := decode_pair_fields (decode_pair_fields h).1
  exact ⟨Option.some.inj hu, Option.some.inj hv⟩

private def offsetEq (d : ℤ) (a b : Bits) : Bool :=
  decide ((decodeNat b : ℤ) = (decodeNat a : ℤ) + d)

private theorem polyOffset {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    {d : ℤ} (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    IsPolyTime fun s => offsetEq d (a s) (b s) := by
  rcases hd with rfl | rfl | rfl
  · convert polyNatEq (polyEncodeAdd hb (polyConst (encodeNat 1))) ha using 2 with s
    rw [Bool.eq_iff_iff]
    simp only [offsetEq, decode_encodeNat, decide_eq_true_eq]
    omega
  · simpa only [offsetEq, add_zero, Int.natCast_inj] using polyNatEq hb ha
  · convert polyNatEq (polyEncodeAdd ha (polyConst (encodeNat 1))) hb using 2 with s
    rw [Bool.eq_iff_iff]
    simp only [offsetEq, decode_encodeNat, decide_eq_true_eq]
    omega

private def edgeOk (e : ℕ) (a b r s : Bits) : Bool :=
  !(offsetEq (edgeDir e).1 (coordX a) (coordX b) &&
    offsetEq (edgeDir e).2 (coordY a) (coordY b)) ||
    decide (decodeNat (edgeColor e a r) = decodeNat (edgeColor ((e + 3) % 6) b s))

private theorem polyEdges {a b r s : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hr : IsPolyTime r) (hs : IsPolyTime s) (es : List ℕ) (he : ∀ e ∈ es, e < 6) :
    IsPolyTime fun x => es.all fun e => edgeOk e (a x) (b x) (r x) (s x) := by
  induction es with
  | nil => exact combine (fun _ _ => true) polyIsEmpty polyIsEmpty
  | cons e es ih =>
    have hlt := he e (by simp)
    have dx : (edgeDir e).1 = -1 ∨ (edgeDir e).1 = 0 ∨ (edgeDir e).1 = 1 := by
      interval_cases e <;> decide
    have dy : (edgeDir e).2 = -1 ∨ (edgeDir e).2 = 0 ∨ (edgeDir e).2 = 1 := by
      interval_cases e <;> decide
    have px := polyFirstFrame.comp polyFirstFrame
    have py := polyFirstFrame.comp polyAfterFrame
    have hcol (e : ℕ) {t r : Bits → Bits} (ht : IsPolyTime t) (hr : IsPolyTime r) :
        IsPolyTime fun x => edgeColor e (t x) (r x) :=
      polyFrameAt (polyColIndex e (List.range 6) hr) (ht.comp polyAfterFrame)
    exact combine Bool.and (combine Bool.or
      (polyNotB (combine Bool.and (polyOffset (ha.comp px) (hb.comp px) dx)
        (polyOffset (ha.comp py) (hb.comp py) dy)))
      (polyNatEq (hcol e ha hr) (hcol ((e + 3) % 6) hb hs)))
      (ih fun e he' => he e (by simp [he']))

private def pairOk (j k a b r s : Bits) : Bool :=
  (decide (decodeNat j = decodeNat k) ||
    !(offsetEq 0 (coordX a) (coordX b) && offsetEq 0 (coordY a) (coordY b))) &&
    (List.range 6).all fun e => edgeOk e a b r s

private theorem polyPairOk {j k a b r s : Bits → Bits} (hj : IsPolyTime j) (hk : IsPolyTime k)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hr : IsPolyTime r) (hs : IsPolyTime s) :
    IsPolyTime fun x => pairOk (j x) (k x) (a x) (b x) (r x) (s x) := by
  have px := polyFirstFrame.comp polyFirstFrame
  have py := polyFirstFrame.comp polyAfterFrame
  exact combine Bool.and (combine Bool.or (polyNatEq hj hk)
    (polyNotB (combine Bool.and (polyOffset (ha.comp px) (hb.comp px) (Or.inr (Or.inl rfl)))
      (polyOffset (ha.comp py) (hb.comp py) (Or.inr (Or.inl rfl))))))
    (polyEdges ha hb hr hs _ fun _ he => List.mem_range.mp he)

private def EdgeMatch (e : ℕ) (a b : Tile) (r s : ℕ) : Prop :=
  (b.1.1 : ℤ) = a.1.1 + (edgeDir e).1 → (b.1.2 : ℤ) = a.1.2 + (edgeDir e).2 →
    colorAt a.2 r e = colorAt b.2 s ((e + 3) % 6)

private theorem pairOk_iff {j k a b r s : Bits} {A B : Tile}
    (ha : bitDecode a = some A) (hb : bitDecode b = some B)
    (hA : A.2.length = 6) (hB : B.2.length = 6) (hr : decodeNat r < 6) (hs : decodeNat s < 6) :
    pairOk j k a b r s = true ↔
      (decodeNat j ≠ decodeNat k → A.1 ≠ B.1) ∧
        ∀ e < 6, EdgeMatch e A B (decodeNat r) (decodeNat s) := by
  obtain ⟨hax, hay⟩ := coords_decode ha
  obtain ⟨hbx, hby⟩ := coords_decode hb
  have pos : A.1 = B.1 ↔ B.1.1 = A.1.1 ∧ B.1.2 = A.1.2 := by
    rw [eq_comm (a := A.1), Prod.ext_iff]
  simp only [pairOk, edgeOk, offsetEq, hax, hay, hbx, hby, add_zero, Int.natCast_inj,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range,
    edgeColor_decode _ ha hA hr, edgeColor_decode _ hb hB hs, EdgeMatch, ne_eq, pos]
  constructor
  · rintro ⟨hp, he⟩
    refine ⟨by tauto, fun e hlt => ?_⟩
    specialize he e hlt
    tauto
  · rintro ⟨hp, he⟩
    refine ⟨by tauto, fun e hlt => ?_⟩
    specialize he e hlt
    tauto

/-! ### The verifier on encoded lists -/

private def indices (x : Bits) : Bits := bitEncode (List.range (frameMarks x).length)

private theorem polyIndices : IsPolyTime indices := by
  have h := polyTabulate (show IsPolyTime frameMarks from polyScan _ _ _) (polyConst [])
    (f := fun u _ => delimit (encodeNat u.length))
    (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength)
  convert h using 2 with x
  simp only [indices, List.length_replicate,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  rfl

private theorem decode_indices {x : Bits} {i : TantrixRotationPuzzleInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := List ℕ) (indices x) = some (List.range i.length) := by
  obtain ⟨ps, rfl, hp⟩ := MaximumWeightConnectedSubgraph.frames_of_decode hx
  simp [indices, frameMarks_frames, hp.length_eq, bitDecode_bitEncode]

private def pairAt (ctx k : Bits) : Bool :=
  let x := firstFrame ctx
  let w := firstFrame (afterFrame ctx)
  let j := afterFrame (afterFrame ctx)
  pairOk j k (frameAt j x) (frameAt k x) (frameAt j w) (frameAt k w)

private theorem polyPairAt : IsPolyTime fun s => pairAt (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have j := (f.comp a).comp a
  have x := f.comp f
  have w := (f.comp a).comp f
  exact polyPairOk j a (polyFrameAt j x) (polyFrameAt a x) (polyFrameAt j w) (polyFrameAt a w)

private def rowOk (ctx j : Bits) : Bool :=
  let x := firstFrame ctx
  let w := afterFrame ctx
  allF pairAt (delimit x ++ (delimit w ++ j)) (indices x)

private theorem polyRowOk : IsPolyTime fun s => rowOk (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact polyAllF polyPairAt (polyPack (f.comp f) (polyPack (f.comp a) a))
    ((f.comp f).comp polyIndices)

private def checkRaw (x w : Bits) : Bool :=
  all2 entryOk [] x w && allF rowOk (delimit x ++ w) (indices x)

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := TantrixRotationPuzzleInstance) p.1).isSome &&
    (bitDecode (α := List ℕ) p.2).isSome && checkRaw p.1 p.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi := polyDecodable_list (polyDecodable_prod (polyDecodable_prod hn hn) hl)
  have hcheck := combine Bool.and (polyAll2 polyEntryOk (polyConst []) hx hw)
    (polyAllF polyRowOk (polyPack hx hw) (hx.comp polyIndices))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hl _ hw)) hcheck
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, henc, checkRaw, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

private def Compatible (i : TantrixRotationPuzzleInstance) (r : ℕ → ℕ) : Prop :=
  ∀ j < i.length, ∀ k < i.length, ∀ e < 6,
    EdgeMatch e (i.getD j ((0, 0), [])) (i.getD k ((0, 0), [])) (r j) (r k)

private theorem rows_iff {x w : Bits} {i : TantrixRotationPuzzleInstance} {rs : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) (hlen : rs.length = i.length)
    (ht : ∀ t ∈ i, IsTantrixTile t.2 ∧ ∀ c ∈ t.2, c < 3) (hr : ∀ r ∈ rs, r < 6) :
    allF rowOk (delimit x ++ w) (indices x) = true ↔
      (i.map Prod.fst).Nodup ∧ Compatible i (rs.getD · 0) := by
  let tile (j : ℕ) := i.getD j ((0, 0), [])
  let rot (j : ℕ) := rs.getD j 0
  let ok (j k : ℕ) := (j ≠ k → (tile j).1 ≠ (tile k).1) ∧
    ∀ e < 6, EdgeMatch e (tile j) (tile k) (rot j) (rot k)
  have hd := decode_indices hx
  have pair (j k : Bits) (hj : decodeNat j < i.length) (hk : decodeNat k < i.length) :
      pairAt (delimit x ++ (delimit w ++ j)) k = true ↔ ok (decodeNat j) (decodeNat k) := by
    have rj : decodeNat j < rs.length := hlen ▸ hj
    have rk : decodeNat k < rs.length := hlen ▸ hk
    have ha := frameAt_decode hx hj
    have hb := frameAt_decode hx hk
    have hjr : decodeNat (frameAt j w) = rs[decodeNat j] :=
      Option.some.inj (frameAt_decode hw rj)
    have hkr : decodeNat (frameAt k w) = rs[decodeNat k] :=
      Option.some.inj (frameAt_decode hw rk)
    simp only [pairAt, firstFrame_delimit, afterFrame_delimit]
    rw [pairOk_iff ha hb (ht _ (List.getElem_mem hj)).1.1
      (ht _ (List.getElem_mem hk)).1.1 (hjr ▸ hr _ (List.getElem_mem rj))
      (hkr ▸ hr _ (List.getElem_mem rk))]
    simp only [ok, tile, rot, hjr, hkr, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ rj, List.getD_eq_getElem _ _ rk]
  have indices_congr {j j' k k' : Bits} (hj : decodeNat j = decodeNat j')
      (hk : decodeNat k = decodeNat k') :
      pairAt (delimit x ++ (delimit w ++ j)) k =
        pairAt (delimit x ++ (delimit w ++ j')) k' := by
    simp only [pairAt, firstFrame_delimit, afterFrame_delimit, pairOk, frameAt, hj, hk]
  have rows : allF rowOk (delimit x ++ w) (indices x) =
      (List.range i.length).all (fun j => rowOk (delimit x ++ w) (encodeNat j)) :=
    allF_decode hd fun b j hb => by
      have he : decodeNat b = decodeNat (encodeNat j) := by
        rw [decode_encodeNat]; exact Option.some.inj hb
      simp only [rowOk, firstFrame_delimit, afterFrame_delimit, allF]
      split
      · exact List.all_congr rfl (fun k => indices_congr he (rfl : decodeNat k = decodeNat k))
      · rfl
  have row (j : ℕ) (hj : j < i.length) : rowOk (delimit x ++ w) (encodeNat j) = true ↔
      ∀ k < i.length, ok j k := by
    simp only [rowOk, firstFrame_delimit, afterFrame_delimit]
    let ctx := delimit x ++ (delimit w ++ encodeNat j)
    change allF pairAt ctx (indices x) = true ↔ _
    rw [allF_decode hd (Q := fun k => pairAt ctx (encodeNat k))
      (fun b k hb => indices_congr rfl (by rw [decode_encodeNat]; exact Option.some.inj hb))]
    simp only [List.all_eq_true, List.mem_range]
    exact forall_congr' fun k => forall_congr' fun hk => by
      simpa only [decode_encodeNat] using pair (encodeNat j) (encodeNat k)
        (by simpa only [decode_encodeNat] using hj) (by simpa only [decode_encodeNat] using hk)
  rw [rows]
  simp only [List.all_eq_true, List.mem_range, Compatible]
  rw [show (∀ j < i.length, rowOk (delimit x ++ w) (encodeNat j) = true) ↔
    ∀ j < i.length, ∀ k < i.length, ok j k from
      forall_congr' fun j => forall_congr' fun hj => row j hj]
  have hn : (i.map Prod.fst).Nodup ↔ ∀ j < i.length, ∀ k < i.length,
      j ≠ k → (tile j).1 ≠ (tile k).1 := by
    rw [List.nodup_iff_injective_getElem]
    simp only [Function.Injective, Fin.forall_iff, Fin.ext_iff, List.length_map, List.getElem_map]
    constructor
    · intro h j hj k hk hjk
      simpa only [tile, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] using
        mt (h j hj k hk) hjk
    · intro h j hj k hk
      simpa only [tile, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk,
        not_imp_not] using h j hj k hk
  rw [hn]
  exact ⟨fun h => ⟨fun j hj k hk => (h j hj k hk).1, fun j hj k hk => (h j hj k hk).2⟩,
    fun ⟨h, h'⟩ j hj k hk => ⟨h j hj k hk, h' j hj k hk⟩⟩

private theorem colorAt_reduce (s : List ℕ) (r e : ℕ) :
    colorAt s (r % 6) e = colorAt s r e := by
  unfold colorAt
  rw [Nat.add_mod e (r % 6), Nat.mod_mod, ← Nat.add_mod]

/-- **The three-color Tantrix rotation puzzle (3-TRP) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColor_mem_NP : threeColorDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TantrixRotationPuzzleInstance) x with
  | none => simp [threeColorDec, verify, hx]
  | some i =>
    simp only [threeColorDec, verify, hx, Option.isSome_some, Bool.true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hnd, hi⟩, hc⟩, r, hsol⟩
      let rs := List.ofFn fun j : Fin i.length => r j % 6
      have hlen : rs.length = i.length := List.length_ofFn
      have hr : ∀ r ∈ rs, r < 6 := by
        intro d hd
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
        exact Nat.mod_lt _ (by decide)
      have ht : ∀ t ∈ i, IsTantrixTile t.2 ∧ ∀ c ∈ t.2, c < 3 := fun t hm => ⟨hi t hm, hc t hm⟩
      have hrot (j : ℕ) (hj : j < i.length) : rs.getD j 0 = r j % 6 := by
        rw [List.getD_eq_getElem _ _ (by simpa only [hlen] using hj)]
        exact List.getElem_ofFn ..
      refine ⟨bitEncode rs, ?_, ?_⟩
      · have hs := list_nat_encode_length_le rs 3 (fun d hm => Nat.size_le.mpr
          ((hr d hm).trans_le (by decide : 6 ≤ 2 ^ 3)))
        simpa [Nat.mul_comm] using
          hs.trans (Nat.mul_le_mul_right 7 (hlen ▸ decoded_list_length_le hx))
      · rw [bitDecode_bitEncode, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true,
          entries_iff hx (bitDecode_bitEncode _), rows_iff hx (bitDecode_bitEncode _) hlen ht hr]
        refine ⟨⟨hlen, ht, hr⟩, hnd, ?_⟩
        intro j hj k hk e he h₁ h₂
        dsimp only
        rw [hrot j hj, hrot k hk, colorAt_reduce, colorAt_reduce]
        exact hsol j hj k hk e he h₁ h₂
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := List ℕ) w with
      | none => simp [hd] at hw
      | some rs =>
        simp only [hd, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true] at hw
        obtain ⟨hlen, ht, hr⟩ := (entries_iff hx hd).mp hw.1
        obtain ⟨hnd, hsol⟩ := (rows_iff hx hd hlen ht hr).mp hw.2
        exact ⟨⟨⟨hnd, fun t hm => (ht t hm).1⟩, fun t hm => (ht t hm).2⟩, (rs.getD · 0), hsol⟩

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
