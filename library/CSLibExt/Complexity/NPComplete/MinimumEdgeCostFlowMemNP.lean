/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Sparse certificates for minimum edge-cost flow

A certificate is another arc table, with flows in place of capacities. It can omit unused
arcs. Each row must match an input arc, including its price, and both tables must have
unique endpoint pairs. The verifier adds the price once per used arc, not per unit of flow.
It checks conservation only at endpoints of certificate rows: a binary vertex count need not
be polynomial in the input length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Row := ℕ × ℕ × ℕ × ℕ
private abbrev Table := List Row
private abbrev Inst := MinimumEdgeCostFlowInstance

private def ends (a : Row) := (a.1, a.2.1)
private def units (a : Row) := a.2.2.1
private def charge (a : Row) := if units a = 0 then 0 else a.2.2.2
private def into (t : Table) (v : ℕ) := (t.map fun a => if a.2.1 = v then units a else 0).sum
private def outOf (t : Table) (v : ℕ) := (t.map fun a => if a.1 = v then units a else 0).sum

private def allowed (r a : Row) : Prop :=
  ends r = ends a ∧ units r ≤ units a ∧ r.2.2.2 = a.2.2.2

private def balancedAt (z : Row) (t : Table) (v : ℕ) : Prop :=
  v = z.1 ∨ v = z.2.1 ∨ into t v = outOf t v

private def valid (i : Inst) (t : Table) : Prop :=
  WellFormed i ∧ (t.map ends).Nodup ∧ (∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a) ∧
    (∀ r ∈ t, balancedAt i.2.2 t r.1 ∧ balancedAt i.2.2 t r.2.1) ∧
    i.2.2.2.2.1 + outOf t i.2.2.2.1 ≤ into t i.2.2.2.1 ∧ (t.map charge).sum ≤ i.2.2.2.2.2

/-! ## Adding contributions of rows on the raw encoding -/

private theorem payloadSize (x : Bits) : (decodeNat x).size ≤ x.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le x

private theorem addWidth (a b : Bits) :
    (encodeNat (decodeNat a + decodeNat b)).length ≤ a.length + b.length + 2 := by
  rw [BinaryNatEncoding.length_encodeNat, Nat.size_le, show a.length + b.length + 2 =
    (a.length + b.length + 1) + 1 by omega, pow_succ]
  have ha := Nat.size_le.mp ((payloadSize a).trans
    (show a.length + 1 ≤ a.length + b.length + 1 by omega))
  have hb := Nat.size_le.mp ((payloadSize b).trans
    (show b.length + 1 ≤ a.length + b.length + 1 by omega))
  omega

-- The two frames hold a fixed query and the unprocessed table. The raw suffix is the sum.
private def advance (w : Bits → Bits → Bits) (s : Bits) : Bits :=
  let q := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if xs.isEmpty then s else
    delimit q ++ (delimit (afterFrame xs) ++
      encodeNat (decodeNat (w q (firstFrame xs)) + decodeNat acc))

private def tally (w : Bits → Bits → Bits) (q xs : Bits) : Bits :=
  let s := delimit q ++ (delimit xs ++ [])
  afterFrame (afterFrame ((advance w)^[(bitEncode s).length + 1] s))

private theorem polyTally {w : Bits → Bits → Bits}
    (hw : ∀ {a b : Bits → Bits}, IsPolyTime a → IsPolyTime b → IsPolyTime fun s => w (a s) (b s))
    (hs : ∀ a b, (w a b).length ≤ b.length + 1) {q xs : Bits → Bits}
    (hq : IsPolyTime q) (hx : IsPolyTime xs) : IsPolyTime fun s => tally w (q s) (xs s) := by
  have hr := polyAfterFrame.comp polyFirstFrame
  have hid : IsPolyTime (fun s : Bits => s) :=
    polyFromRaw (f := unframeBits) (polyBlocks _ _ _) unframeBits_encode
  have ha : IsPolyTime (advance w) :=
    polyIte (hr.comp polyIsEmpty) hid (polyPack polyFirstFrame (polyPack (hr.comp polyAfterFrame)
      (polyEncodeAdd (hw polyFirstFrame (hr.comp polyFirstFrame))
        (polyAfterFrame.comp polyAfterFrame))))
  refine (polyPack hq (polyPack hx (polyConst []))).comp
    (((ha.iterate 15 ?_).comp polyAfterFrame).comp polyAfterFrame)
  intro s
  rw [length_bitEncode_bits, length_bitEncode_bits]
  simp only [advance]
  split
  · omega
  · have := length_frames s
    have := length_frames (afterFrame s)
    have := length_frames (firstFrame (afterFrame s))
    have := hs (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
    have := addWidth (w (firstFrame s) (firstFrame (firstFrame (afterFrame s))))
      (afterFrame (afterFrame s))
    simp only [List.length_append, length_delimit]
    omega

private theorem tally_eq {w : Bits → Bits → Bits} {q xs : Bits} {t : Table}
    (hx : bitDecode xs = some t) (f : Row → ℕ)
    (hw : ∀ b r, bitDecode b = some r → decodeNat (w q b) = f r) :
    decodeNat (tally w q xs) = (t.map f).sum := by
  have loop (l : List Bits) (rs : Table)
      (h : List.Forall₂ (fun b r => bitDecode b = some r) l rs)
      (n : ℕ) (hn : rs.length ≤ n) (a : Bits) :
      decodeNat (afterFrame (afterFrame ((advance w)^[n]
        (delimit q ++ (delimit (l.map delimit).flatten ++ a))))) =
        (rs.map f).sum + decodeNat a := by
    induction h generalizing n a with
    | nil =>
      rw [Function.iterate_fixed (f := advance w) (by simp [advance])]
      simp
    | @cons b r bs rows hb _ ih =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
          cases b <;> rfl
        rw [Function.iterate_succ_apply]
        simp only [List.map_cons, List.flatten_cons, advance, firstFrame_delimit,
          afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte]
        rw [ih n (by simpa using hn), decode_encodeNat, hw _ _ hb, List.sum_cons]
        omega
  have hn := decoded_list_length_le hx
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some t at hx
  obtain ⟨bs, hb, ht⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb] at hn ⊢
  unfold tally
  apply (loop bs t (List.mapM_eq_some_iff_forall₂.mp ht) _ _ []).trans
  · rfl
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, List.length_nil]
    omega

/-! ## The checks on binary fields -/

private def dst (b : Bits) := firstFrame (afterFrame b)
private def qty (b : Bits) := firstFrame (afterFrame (afterFrame b))
private def fee (b : Bits) := afterFrame (afterFrame (afterFrame b))
private def row (b : Bits) : Row :=
  (decodeNat (firstFrame b), decodeNat (dst b), decodeNat (qty b), decodeNat (fee b))

private theorem row_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : row x = r := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₃
  exact Prod.ext (Option.some.inj h₁)
    (Prod.ext (Option.some.inj h₂) (Prod.ext (Option.some.inj h₃) (Option.some.inj h₄)))

private theorem every {xs c : Bits} {t : Table} (h : bitDecode xs = some t)
    {p : Bits → Bits → Bool} (P : Row → Prop)
    (hp : ∀ b a, bitDecode b = some a → (p c b ↔ P a)) :
    allF p c xs ↔ ∀ a ∈ t, P a := by
  classical
  rw [allF_decode (Q := fun a => decide (P a)) h (fun b a hb => by
    rw [Bool.eq_iff_iff]
    simp [hp b a hb])]
  simp

private def same (x y : Bits) := decide (decodeNat x = decodeNat y)
private def less (x y : Bits) := decide (decodeNat x < decodeNat y)
private def matchesEnds (x y : Bits) := same (firstFrame x) (firstFrame y) && same (dst x) (dst y)
private def hit (x y : Bits) : Bits := if matchesEnds y x then [true] else []
private def arrivals (x y : Bits) : Bits := if same (dst y) x then qty y else []
private def departures (x y : Bits) : Bits := if same (firstFrame y) x then qty y else []
private def payment (_ y : Bits) : Bits := if same (qty y) [] then [] else fee y

private def distinctArcs (xs : Bits) := allF (fun l b => same (tally hit b l) [true]) xs xs

private theorem distinctArcs_iff {xs : Bits} {t : Table} (h : bitDecode xs = some t) :
    distinctArcs xs ↔ (t.map ends).Nodup := by
  rw [List.nodup_iff_count_eq_one, List.forall_mem_map]
  apply every h
  intro b a ha
  have count (l : Table) : (l.map ends).count (ends a) =
      (l.map fun r => if ends r = ends a then 1 else 0).sum := by
    induction l with
    | nil => rfl
    | cons r rs ih => simp [List.count_cons, ih, add_comm]
  simp only [same, decide_eq_true_eq, count]
  change decodeNat (tally hit b xs) = 1 ↔ _
  rw [tally_eq h (fun r => if ends r = ends a then 1 else 0)]
  intro y r hy
  rw [← row_eq hy, ← row_eq ha]
  simp only [hit, matchesEnds, same, ends, row, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [apply_ite decodeNat]
  rfl

private theorem arrivals_eq {xs : Bits} {t : Table} (h : bitDecode xs = some t) (q : Bits) :
    decodeNat (tally arrivals q xs) = into t (decodeNat q) := by
  apply tally_eq h
  intro y r hy
  rw [← row_eq hy]
  simp only [arrivals, same, units, row, decide_eq_true_eq]
  rw [apply_ite decodeNat]
  rfl

private theorem departures_eq {xs : Bits} {t : Table} (h : bitDecode xs = some t) (q : Bits) :
    decodeNat (tally departures q xs) = outOf t (decodeNat q) := by
  apply tally_eq h
  intro y r hy
  rw [← row_eq hy]
  simp only [departures, same, units, row, decide_eq_true_eq]
  rw [apply_ite decodeNat]
  rfl

private theorem payment_eq {xs : Bits} {t : Table} (h : bitDecode xs = some t) :
    decodeNat (tally payment [] xs) = (t.map charge).sum := by
  apply tally_eq h
  intro y r hy
  rw [← row_eq hy]
  simp only [payment, same, charge, units, row, decide_eq_true_eq]
  change decodeNat (if decodeNat (qty y) = 0 then [] else fee y) = _
  rw [apply_ite decodeNat]
  rfl

private def goodInput (n l z : Bits) :=
  distinctArcs l && allF (fun m b => less (firstFrame b) m && less (dst b) m &&
    !same (firstFrame b) (dst b) && less [] (qty b)) n l &&
  less (firstFrame z) n && less (dst z) n && !same (firstFrame z) (dst z) &&
  less [] (qty z) && less [] (fee z)

private def permits (b a : Bits) :=
  matchesEnds b a && !less (qty a) (qty b) && same (fee b) (fee a)

private def conserves (z xs v : Bits) :=
  same v (firstFrame z) || same v (dst z) || same (tally arrivals v xs) (tally departures v xs)

private def checks (n l z xs : Bits) :=
  goodInput n l z && distinctArcs xs && allF (fun as b => anyF permits b as) l xs &&
  allF (fun c b => conserves (firstFrame c) (afterFrame c) (firstFrame b) &&
    conserves (firstFrame c) (afterFrame c) (dst b)) (delimit z ++ xs) xs &&
  !less (tally arrivals (dst z) xs)
    (encodeNat (decodeNat (qty z) + decodeNat (tally departures (dst z) xs))) &&
  !less (fee z) (tally payment [] xs)

private theorem input_iff {l : Bits} {as : Table} (hl : bitDecode l = some as) (n z : Bits) :
    goodInput n l z ↔ WellFormed (decodeNat n, as, row z) := by
  have rows := every (c := n) (p := fun m b => less (firstFrame b) m && less (dst b) m &&
      !same (firstFrame b) (dst b) && less [] (qty b)) hl
    (fun a => (a.1 < decodeNat n ∧ a.2.1 < decodeNat n ∧ a.1 ≠ a.2.1) ∧ 0 < units a)
    (fun b a ha => by
      rw [← row_eq ha]
      simp [less, same, row, units, show decodeNat [] = 0 by rfl, and_assoc])
  simp only [goodInput, Bool.and_eq_true, distinctArcs_iff hl, rows]
  simp only [WellFormed, arcs, List.forall_mem_map, forall_and, row, units, less, same,
    Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, show decodeNat [] = 0 by rfl, ne_eq, and_assoc]
  rfl

private theorem permits_iff {l : Bits} {as : Table} (hl : bitDecode l = some as)
    {b : Bits} {r : Row} (hb : bitDecode b = some r) :
    anyF permits b l ↔ ∃ a ∈ as, allowed r a := by
  classical
  rw [anyF_decode (Q := fun a => decide (allowed r a)) hl]
  · simp
  · intro x a hx
    rw [← row_eq hx, ← row_eq hb]
    rw [Bool.eq_iff_iff]
    simp [permits, matchesEnds, allowed, same, less, row, ends, units,
      and_assoc]

private theorem checks_iff {l xs : Bits} {as t : Table} (hl : bitDecode l = some as)
    (hx : bitDecode xs = some t) (n z : Bits) :
    checks n l z xs ↔ valid (decodeNat n, as, row z) t := by
  have hc (v : Bits) : conserves z xs v ↔ balancedAt (row z) t (decodeNat v) := by
    simp [conserves, balancedAt, row, same, arrivals_eq hx, departures_eq hx, or_assoc]
  simp only [checks, Bool.and_eq_true, input_iff hl, distinctArcs_iff hx, valid, less,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decode_encodeNat, arrivals_eq hx,
    departures_eq hx, payment_eq hx, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact every hx _ fun _ _ hb => permits_iff hl hb
  · apply every hx
    intro b a hb
    rw [← row_eq hb]
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, hc]
    rfl

private def verify (p : Bits × Bits) :=
  (bitDecode (α := Inst) p.1).isSome && (bitDecode (α := Table) p.2).isSome &&
    checks (firstFrame p.1) (dst p.1) (afterFrame (afterFrame p.1)) p.2

private theorem verify_iff (x y : Bits) : verify (x, y) ↔
    ∃ i t, bitDecode x = some i ∧ bitDecode y = some t ∧ valid i t := by
  simp only [verify, Bool.and_eq_true, Option.isSome_iff_exists]
  have spec (i : Inst) (t : Table) (hi : bitDecode x = some i) (ht : bitDecode y = some t) :
      checks (firstFrame x) (dst x) (afterFrame (afterFrame x)) y ↔ valid i t := by
    obtain ⟨hn, ha⟩ := decode_pair_fields hi
    obtain ⟨hl, hz⟩ := decode_pair_fields ha
    change some (decodeNat (firstFrame x)) = some i.1 at hn
    rw [dst, checks_iff hl ht, row_eq hz, Option.some.inj hn]
  constructor
  · rintro ⟨⟨⟨i, hi⟩, ⟨t, ht⟩⟩, h⟩
    exact ⟨i, t, hi, ht, (spec i t hi ht).mp h⟩
  · rintro ⟨i, t, hi, ht, h⟩
    exact ⟨⟨⟨i, hi⟩, ⟨t, ht⟩⟩, (spec i t hi ht).mpr h⟩

/-! ## Running time -/

private theorem polyDst {x : Bits → Bits} (h : IsPolyTime x) : IsPolyTime fun s => dst (x s) :=
  (h.comp polyAfterFrame).comp polyFirstFrame

private theorem polyQty {x : Bits → Bits} (h : IsPolyTime x) : IsPolyTime fun s => qty (x s) :=
  polyDst (h.comp polyAfterFrame)

private theorem polyFee {x : Bits → Bits} (h : IsPolyTime x) : IsPolyTime fun s => fee (x s) :=
  ((h.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem polyEnds {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => matchesEnds (x s) (y s) :=
  combine Bool.and (polyNatEq (hx.comp polyFirstFrame) (hy.comp polyFirstFrame))
    (polyNatEq (polyDst hx) (polyDst hy))

private theorem polyDistinct {x : Bits → Bits} (h : IsPolyTime x) :
    IsPolyTime fun s => distinctArcs (x s) := by
  apply polyAllF (P := fun l b => same (tally hit b l) [true]) _ h h
  refine polyNatEq (polyTally (w := hit) ?_ ?_ polyAfterFrame polyFirstFrame) (polyConst [true])
  · exact fun ha hb => polyIte (polyEnds hb ha) (polyConst [true]) (polyConst [])
  · intro a b
    unfold hit
    split <;> simp

private theorem qtyBound (y : Bits) : (qty y).length ≤ y.length := by
  have := length_frames y
  have := length_frames (afterFrame y)
  have := length_frames (afterFrame (afterFrame y))
  unfold qty
  omega

private theorem polyInto {v t : Bits → Bits} (hv : IsPolyTime v) (ht : IsPolyTime t) :
    IsPolyTime fun s => tally arrivals (v s) (t s) := by
  refine polyTally (w := arrivals) (fun ha hb =>
    polyIte (polyNatEq (polyDst hb) ha) (polyQty hb) (polyConst [])) ?_ hv ht
  intro a b
  have := qtyBound b
  unfold arrivals
  have empty : ([] : Bits).length = 0 := rfl
  split <;> omega

private theorem polyOut {v t : Bits → Bits} (hv : IsPolyTime v) (ht : IsPolyTime t) :
    IsPolyTime fun s => tally departures (v s) (t s) := by
  refine polyTally (w := departures) (fun ha hb =>
    polyIte (polyNatEq (hb.comp polyFirstFrame) ha) (polyQty hb) (polyConst [])) ?_ hv ht
  intro a b
  have := qtyBound b
  unfold departures
  have empty : ([] : Bits).length = 0 := rfl
  split <;> omega

private theorem polyCost {t : Bits → Bits} (ht : IsPolyTime t) :
    IsPolyTime fun s => tally payment [] (t s) := by
  refine polyTally (w := payment) (fun _ hb => polyIte (polyNatEq (polyQty hb) (polyConst []))
    (polyConst []) (polyFee hb)) ?_ (polyConst []) ht
  intro a b
  have := length_afterFrame_le b
  have := length_afterFrame_le (afterFrame b)
  have := length_afterFrame_le (afterFrame (afterFrame b))
  unfold payment fee
  have empty : ([] : Bits).length = 0 := rfl
  split <;> omega

private theorem polyConserves {z t v : Bits → Bits} (hz : IsPolyTime z) (ht : IsPolyTime t)
    (hv : IsPolyTime v) : IsPolyTime fun s => conserves (z s) (t s) (v s) :=
  combine Bool.or
    (combine Bool.or (polyNatEq hv (hz.comp polyFirstFrame)) (polyNatEq hv (polyDst hz)))
    (polyNatEq (polyInto hv ht) (polyOut hv ht))

private theorem polyInput {n l z : Bits → Bits} (hn : IsPolyTime n) (hl : IsPolyTime l)
    (hz : IsPolyTime z) : IsPolyTime fun s => goodInput (n s) (l s) (z s) := by
  have u := polyAfterFrame.comp polyFirstFrame
  have v := polyDst polyAfterFrame
  have a := hz.comp polyFirstFrame
  have b := polyDst hz
  have rows := polyAllF (P := fun m r => less (firstFrame r) m && less (dst r) m &&
      !same (firstFrame r) (dst r) && less [] (qty r))
    (combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt u polyFirstFrame)
      (polyNatLt v polyFirstFrame)) (polyNotB (polyNatEq u v)))
        (polyNatLt (polyConst []) (polyQty polyAfterFrame))) hn hl
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyDistinct hl) rows) (polyNatLt a hn)) (polyNatLt b hn))
    (polyNotB (polyNatEq a b))) (polyNatLt (polyConst []) (polyQty hz)))
    (polyNatLt (polyConst []) (polyFee hz))

private theorem polyChecks {n l z t : Bits → Bits} (hn : IsPolyTime n) (hl : IsPolyTime l)
    (hz : IsPolyTime z) (ht : IsPolyTime t) :
    IsPolyTime fun s => checks (n s) (l s) (z s) (t s) := by
  have ha := polyFirstFrame
  have hb := polyAfterFrame
  have permission : IsPolyTime fun s => permits (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyEnds ha hb)
      (polyNotB (polyNatLt (polyQty hb) (polyQty ha)))) (polyNatEq (polyFee ha) (polyFee hb))
  have links := polyAllF (P := fun as b => anyF permits b as)
    (polyAnyF (P := permits) permission hb ha) hl ht
  have balances := polyAllF (P := fun c b =>
      conserves (firstFrame c) (afterFrame c) (firstFrame b) &&
      conserves (firstFrame c) (afterFrame c) (dst b))
    (combine Bool.and (polyConserves (ha.comp ha) (ha.comp hb) (hb.comp ha))
      (polyConserves (ha.comp ha) (ha.comp hb) (polyDst hb))) (polyPack hz ht) ht
  have enough := polyNotB (polyNatLt (polyInto (polyDst hz) ht)
    (polyEncodeAdd (polyQty hz) (polyOut (polyDst hz) ht)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyInput hn hl hz) (polyDistinct ht)) links) balances) enough)
    (polyNotB (polyNatLt (polyFee hz) (polyCost ht)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have y := polyAfterFrame.comp hu
  have nat := polyDecodable_nat
  have r : PolyDecodable Row := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod nat nat))
  have t := polyDecodable_list r
  have i : PolyDecodable Inst := polyDecodable_prod nat (polyDecodable_prod t r)
  refine polyFromRaw (combine Bool.and (combine Bool.and (i _ x) (t _ y))
    (polyChecks (x.comp polyFirstFrame) (polyDst x)
      ((x.comp polyAfterFrame).comp polyAfterFrame) y)) ?_
  rintro ⟨s, w⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode s) ++ bitEncode w)),
    unframeBits (afterFrame (delimit (bitEncode s) ++ bitEncode w))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-! ## Interpreting sparse tables as matrices -/

private def cell (t : Table) (g : Row → ℕ) (u v : ℕ) :=
  (t.map fun a => if a.1 = u then (if a.2.1 = v then g a else 0) else 0).sum

private theorem onRow {t : Table} (hd : (t.map ends).Nodup) {a : Row} (ha : a ∈ t)
    (g : Row → ℕ) : cell t g a.1 a.2.1 = g a := by
  unfold cell
  rw [List.sum_map_eq_nsmul_single a, List.nodup_iff_count_eq_one.mp (hd.of_map ends) a ha]
  · simp
  · intro b hne hb
    split_ifs with hu hv
    · exact (hne (List.inj_on_of_nodup_map hd hb ha (Prod.ext hu hv))).elim
    all_goals rfl

private theorem offTable {t : Table} {u v : ℕ} (ha : (u, v) ∉ t.map ends) (g : Row → ℕ) :
    cell t g u v = 0 := by
  rw [cell, List.sum_eq_zero_iff, List.forall_mem_map]
  intro a h
  split_ifs with hu hv
  · exact (ha (List.mem_map.mpr ⟨a, h, Prod.ext hu hv⟩)).elim
  all_goals rfl

private theorem inputRow {i : Inst} (hi : WellFormed i) {a : Row} (ha : a ∈ i.2.1) :
    capacity i a.1 a.2.1 = units a ∧ price i a.1 a.2.1 = a.2.2.2 := by
  have hd : (i.2.1.map ends).Nodup := hi.1.1
  unfold capacity price
  cases h : i.2.1.find? (fun r => decide (r.1 = a.1 ∧ r.2.1 = a.2.1)) with
  | none => exact (List.find?_eq_none.mp h a ha (by simp)).elim
  | some b =>
    have he := List.find?_some h
    simp only [decide_eq_true_eq] at he
    obtain ⟨hu, hv⟩ := he
    have := List.inj_on_of_nodup_map hd (List.mem_of_find?_eq_some h) ha (Prod.ext hu hv)
    subst b
    exact ⟨rfl, rfl⟩

private theorem capZero {i : Inst} {u v : ℕ} (h : (u, v) ∉ arcs i) : capacity i u v = 0 := by
  unfold capacity
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro a ha hp
    obtain ⟨hu, hv⟩ := of_decide_eq_true hp
    exact h (List.mem_map.mpr ⟨a, ha, Prod.ext hu hv⟩)

private def inside (n : ℕ) (t : Table) := ∀ a ∈ t, a.1 < n ∧ a.2.1 < n

private theorem tableFacts {i : Inst} {t : Table} (hi : WellFormed i) (hd : (t.map ends).Nodup)
    (hp : ∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a) :
    inside i.1 t ∧ ∀ u v, cell t units u v ≤ capacity i u v ∧
      cell t charge u v = if cell t units u v = 0 then 0 else price i u v := by
  constructor
  · intro r hr
    obtain ⟨a, ha, he, _⟩ := hp r hr
    have hm : ends r ∈ arcs i := he.symm ▸ (show ends a ∈ arcs i from List.mem_map_of_mem ha)
    exact ⟨(hi.1.2 _ hm).1, (hi.1.2 _ hm).2.1⟩
  · intro u v
    by_cases h : (u, v) ∈ t.map ends
    · obtain ⟨r, hr, hkey⟩ := List.mem_map.mp h
      obtain ⟨a, ha, he, hle, hprice⟩ := hp r hr
      obtain ⟨hu, hv⟩ := Prod.mk.inj hkey
      subst u v
      obtain ⟨hu', hv'⟩ := Prod.mk.inj he
      rw [onRow hd hr, onRow hd hr, hu', hv', (inputRow hi ha).1, (inputRow hi ha).2]
      exact ⟨hle, by rw [charge, hprice]⟩
    · simp [offTable h]

private theorem sumPoint {n a : ℕ} (h : a < n) (b : ℕ) :
    (∑ u : Fin n, if a = u.val then b else 0) = b := by
  simpa only [Fin.ext_iff] using Fintype.sum_ite_eq (⟨a, h⟩ : Fin n) (fun _ => b)

private theorem rowSums {n : ℕ} {t : Table} (h : inside n t) (v : ℕ) :
    (∑ u : Fin n, cell t units u v) = into t v ∧
    (∑ u : Fin n, cell t units v u) = outOf t v ∧
    (∑ u : Fin n, ∑ w : Fin n, cell t charge u w) = (t.map charge).sum := by
  induction t with
  | nil => simp [cell, into, outOf]
  | cons a t ih =>
    obtain ⟨hu, hv⟩ := h a (by simp)
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [cell] at h₁ h₂ h₃
    simp only [cell, into, outOf, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      h₁, h₂, h₃, sumPoint hu, Finset.sum_ite_irrel, sumPoint hv, Finset.sum_const_zero,
      and_self]

private theorem isolated {t : Table} {v : ℕ} (h : ∀ a ∈ t, a.1 ≠ v ∧ a.2.1 ≠ v) :
    into t v = outOf t v := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [ite_eq_right (h a ha).1, ite_eq_right (h a ha).2]

private theorem conservation {n : ℕ} {t : Table} (ht : inside n t) (z : Row)
    (hs : z.1 < n) (hd : z.2.1 < n) :
    (∀ r ∈ t, balancedAt z t r.1 ∧ balancedAt z t r.2.1) ↔
      ∀ v : Fin n, v ≠ ⟨z.1, hs⟩ → v ≠ ⟨z.2.1, hd⟩ → into t v = outOf t v := by
  constructor
  · intro h v h₁ h₂
    by_contra ne
    apply ne
    apply isolated
    intro a ha
    have bad : ¬ balancedAt z t v := by
      simpa [balancedAt, Fin.ext_iff] using And.intro h₁ (And.intro h₂ ne)
    exact ⟨fun he => bad (he ▸ (h a ha).1), fun he => bad (he ▸ (h a ha).2)⟩
  · intro h a ha
    have ok (u : ℕ) (hu : u < n) : balancedAt z t u := by
      unfold balancedAt
      rw [or_iff_not_imp_left, or_iff_not_imp_left]
      exact fun h₁ h₂ => h ⟨u, hu⟩ (fun he => h₁ (congrArg Fin.val he))
        (fun he => h₂ (congrArg Fin.val he))
    exact ⟨ok _ (ht a ha).1, ok _ (ht a ha).2⟩

private theorem flowCriterion {i : Inst} {t : Table} (hi : WellFormed i) (hd : (t.map ends).Nodup)
    (hp : ∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a) (hs : i.2.2.1 < i.1) (ht : i.2.2.2.1 < i.1)
    (f : Fin i.1 → Fin i.1 → ℕ) (hf : ∀ u v, f u v = cell t units u v) :
    valid i t ↔
      MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow
        (fun u v : Fin i.1 => (capacity i u v : ℝ)) ⟨i.2.2.1, hs⟩ ⟨i.2.2.2.1, ht⟩
        (fun u v => (f u v : ℝ)) ∧
      (i.2.2.2.2.1 : ℝ) ≤ (∑ u, (f u ⟨i.2.2.2.1, ht⟩ : ℝ)) -
        ∑ w, (f ⟨i.2.2.2.1, ht⟩ w : ℝ) ∧
      (∑ u, ∑ v, if f u v = 0 then 0 else price i u v) ≤ i.2.2.2.2.2 := by
  obtain ⟨hin, hcell⟩ := tableFacts hi hd hp
  have hcap (u v : Fin i.1) : f u v ≤ capacity i u v := (hf u v) ▸ (hcell u v).1
  have hcost (u v : Fin i.1) : (if f u v = 0 then 0 else price i u v) = cell t charge u v := by
    rw [hf, (hcell u v).2]
  have hincoming (v : Fin i.1) : (∑ u, (f u v : ℝ)) = (into t v : ℝ) := by
    simp only [hf, ← Nat.cast_sum, (rowSums hin v).1]
  have houtgoing (v : Fin i.1) : (∑ u, (f v u : ℝ)) = (outOf t v : ℝ) := by
    simp only [hf, ← Nat.cast_sum, (rowSums hin v).2.1]
  simp only [valid, hi, hd, and_iff_right hp, true_and, conservation hin i.2.2 hs ht,
    MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow, Nat.cast_nonneg,
    Nat.cast_le, hcap, implies_true, hincoming, houtgoing, Nat.cast_inj, le_sub_iff_add_le,
    ← Nat.cast_add, hcost, (rowSums hin 0).2.2]

private theorem sound {i : Inst} {t : Table} (h : valid i t) : MinimumEdgeCostFlowFeasible i := by
  have hs := h.1.2.2.1
  have ht := h.1.2.2.2.1
  exact ⟨hs, ht, fun u v => cell t units u v,
    (flowCriterion h.1 h.2.1 h.2.2.1 hs ht _ (fun _ _ => rfl)).mp h⟩

/-! ## Constructing a short certificate -/

-- Replacing a capacity by a smaller flow cannot increase its canonical bit length.
-- Each of the four input fields can gain one bit on normalisation.
private theorem shortRow {b : Bits} {a r : Row} (ha : bitDecode b = some a) (hr : allowed r a) :
    (bitEncode r).length ≤ b.length + 10 := by
  have hs := Nat.size_le_size hr.2.1
  have h₁ := payloadSize (firstFrame b)
  have h₂ := payloadSize (dst b)
  have h₃ := payloadSize (qty b)
  have h₄ := payloadSize (fee b)
  have hw := length_frames b
  have hx := length_frames (afterFrame b)
  have hy := length_frames (afterFrame (afterFrame b))
  obtain ⟨hu, hv⟩ := Prod.mk.inj hr.1
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    (delimit (bitEncode (units r)) ++ bitEncode r.2.2.2))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, hu, hv,
    hr.2.2]
  rw [← row_eq ha] at hs ⊢
  simp only [row, units, dst, qty, fee] at hs h₂ h₃ h₄ ⊢
  omega

private theorem shortTable {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (g : Row → Row) (hg : ∀ a ∈ i.2.1, allowed (g a) a) :
    (bitEncode (i.2.1.map g)).length ≤ 21 * x.length := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨l, z, rfl, hl, _⟩ := decoded_pair_parts hr
  change (undelimitBlocks l).bind (List.mapM bitDecode) = some i.2.1 at hl
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hl
  have bound (xs : List Bits) (t : Table) (h : List.Forall₂ (fun b a => bitDecode b = some a) xs t)
      (hmem : ∀ a ∈ t, allowed (g a) a) :
      (bitEncode (t.map g)).length ≤ 21 * (xs.map delimit).flatten.length := by
    induction h with
    | nil => exact le_rfl
    | @cons b a bs as ha _ ih =>
      have hrow := shortRow ha (hmem a (by simp))
      have hrest := ih (fun r h => hmem r (List.mem_cons_of_mem _ h))
      change (delimit (bitEncode (g a)) ++ bitEncode (as.map g)).length ≤ _
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
      omega
  apply (bound bs _ (List.mapM_eq_some_iff_forall₂.mp hm) hg).trans
  rw [blocks_decode_sound hb]
  simp only [List.length_append, length_delimit]
  omega

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hi : WellFormed i)
    (h : MinimumEdgeCostFlowFeasible i) :
    ∃ t, valid i t ∧ (bitEncode t).length ≤ 21 * x.length := by
  obtain ⟨hs, ht, f, hf, hnet, hprice⟩ := h
  let g (a : Row) : Row := (a.1, a.2.1,
    if hu : a.1 < i.1 then (if hv : a.2.1 < i.1 then f ⟨a.1, hu⟩ ⟨a.2.1, hv⟩ else 0)
      else 0, a.2.2.2)
  have cap (u v : Fin i.1) : f u v ≤ capacity i u v := Nat.cast_le (α := ℝ) |>.mp (hf.2.1 u v)
  have hg (a : Row) (ha : a ∈ i.2.1) : allowed (g a) a := by
    have hv := hi.1.2 (ends a) (List.mem_map_of_mem ha)
    refine ⟨rfl, ?_, rfl⟩
    simpa only [units, g, dite_eq_left (show a.1 < i.1 from hv.1),
      dite_eq_left (show a.2.1 < i.1 from hv.2.1), (inputRow hi ha).1] using
      cap ⟨a.1, hv.1⟩ ⟨a.2.1, hv.2.1⟩
  let t := i.2.1.map g
  have keys : t.map ends = arcs i := by rw [show t = _ from rfl, List.map_map]; rfl
  have hd : (t.map ends).Nodup := keys.symm ▸ hi.1.1
  have hp : ∀ r ∈ t, ∃ a ∈ i.2.1, allowed r a := by
    rw [List.forall_mem_map]
    exact fun a ha => ⟨a, ha, hg a ha⟩
  refine ⟨t, ?_, shortTable hx g hg⟩
  refine (flowCriterion hi hd hp hs ht f ?_).mpr ⟨hf, hnet, hprice⟩
  intro u v
  by_cases huv : (u.val, v.val) ∈ arcs i
  · obtain ⟨a, ha, he⟩ := List.mem_map.mp huv
    obtain ⟨hu, hv⟩ := Prod.mk.inj he
    have hcell := onRow hd (show g a ∈ t from List.mem_map_of_mem ha) units
    simpa only [g, units, hu, hv, dite_eq_left u.isLt, dite_eq_left v.isLt, Fin.eta] using
      hcell.symm
  · rw [offTable (by rwa [keys])]
    exact Nat.eq_zero_of_le_zero ((cap u v).trans_eq (capZero huv))

/-- **MINIMUM EDGE-COST FLOW belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumEdgeCostFlow_mem_NP :
    minimumEdgeCostFlowDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 21 * Polynomial.X, verify, polyVerify, ?_⟩
  intro x
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, verify_iff]
  constructor
  · intro hx
    unfold minimumEdgeCostFlowDec at hx
    split at hx
    · rename_i i hi
      obtain ⟨hw, hf⟩ := of_decide_eq_true hx
      obtain ⟨t, ht, hb⟩ := complete hi hw hf
      exact ⟨bitEncode t, hb, i, t, hi, bitDecode_bitEncode t, ht⟩
    · contradiction
  · rintro ⟨w, _, i, t, hi, _, ht⟩
    simp [minimumEdgeCostFlowDec, hi, ht.1, sound ht]

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlow
