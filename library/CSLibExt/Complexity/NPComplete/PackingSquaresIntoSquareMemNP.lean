/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# Packing squares into a square belongs to NP

The certificate lists lower-left corners in input order. Two nested lockstep scans compare
all ordered pairs of placed rectangles. To recognise the diagonal without indices, we first
require the raw corner records to be distinct. This loses no packing of positive rectangles.
Different records for the same point still face the separation test.

`StripPacking.placementCheck` takes projections for the two dimensions of each item. Here both
are the identity. The reduction from SAT is in `PackingSquaresIntoSquareHardness`.
-/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw Bits)

namespace MetaMathlibExt.Complexity.NPComplete.StripPacking

private def corner (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def dimensions (dx dy : Bits → Bits) (r : Bits) := (decodeNat (dx r), decodeNat (dy r))

private def fits (W H : ℕ) (r p : ℕ × ℕ) : Bool :=
  decide (0 < r.1) && decide (0 < r.2) && decide (p.1 + r.1 ≤ W) && decide (p.2 + r.2 ≤ H)

private def separate (r p t q : ℕ × ℕ) : Bool :=
  decide (p.1 + r.1 ≤ q.1) || decide (q.1 + t.1 ≤ p.1) ||
    decide (p.2 + r.2 ≤ q.2) || decide (q.2 + t.2 ≤ p.2)

private def compareRow (dx dy : Bits → Bits) (c t q : Bits) : Bool :=
  decide (afterFrame c = q) || separate (dimensions dx dy (firstFrame c)) (corner (afterFrame c))
    (dimensions dx dy t) (corner q)

private def checkRow (dx dy : Bits → Bits) (c r p : Bits) : Bool :=
  fits (decodeNat (firstFrame c)) (decodeNat (firstFrame (afterFrame c)))
    (dimensions dx dy r) (corner p) &&
  all2 (compareRow dx dy) (delimit r ++ p) (firstFrame (afterFrame (afterFrame c)))
    (afterFrame (afterFrame (afterFrame c)))

/-- Check framed item records `rs` and corner records `ps` in order, using `dx` and `dy` to
extract binary dimensions. Use the total `firstFrame` and `afterFrame` maps on each corner
payload for its binary coordinates. Require equally many items and corners, distinct corner
records, positive dimensions, containment in the box with binary bounds `W`, `H`, and
separation along at least one axis for each distinct pair. -/
public def placementCheck (dx dy : List Bool → List Bool) (W H rs ps : List Bool) : Bool :=
  FrameCount.countCheck false ps [true, true] &&
    all2 (checkRow dx dy) (delimit W ++ (delimit H ++ (delimit rs ++ ps))) rs ps

/-! ### Running time on arbitrary strings -/

private theorem polyEndLE {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) := by
  convert polyNotB (polyNatLt hc (polyEncodeAdd ha hb)) using 2 with s
  rw [Bool.eq_iff_iff]
  simp

-- Appending a top bit embeds *raw* strings injectively into binary naturals.
private theorem polySameRecord {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (f s = g s) := by
  have inj : Function.Injective (fun b : Bits => decodeNat (b ++ [true])) := by
    intro a b h
    have he := congrArg encodeNat h
    simpa [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      Cslib.Complexity.FramedCNF.normalizeNat] using he
  simpa only [inj.eq_iff] using
    polyNatEq (polyAppend hf (polyConst [true])) (polyAppend hg (polyConst [true]))

private theorem polyCompareRow {dx dy : Bits → Bits} (hx : IsPolyTime dx) (hy : IsPolyTime dy) :
    IsPolyTime fun s => compareRow dx dy (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have r := polyFirstFrame.comp polyFirstFrame
  have p := polyFirstFrame.comp polyAfterFrame
  have t := polyAfterFrame.comp polyFirstFrame
  have q := polyAfterFrame.comp polyAfterFrame
  have px := p.comp polyFirstFrame
  have py := p.comp polyAfterFrame
  have qx := q.comp polyFirstFrame
  have qy := q.comp polyAfterFrame
  exact combine Bool.or (polySameRecord p q) (combine Bool.or (combine Bool.or (combine Bool.or
    (polyEndLE px (r.comp hx) qx) (polyEndLE qx (t.comp hx) px))
    (polyEndLE py (r.comp hy) qy)) (polyEndLE qy (t.comp hy) py))

private theorem polyCheckRow {dx dy : Bits → Bits} (hx : IsPolyTime dx) (hy : IsPolyTime dy) :
    IsPolyTime fun s => checkRow dx dy (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have r := polyAfterFrame.comp polyFirstFrame
  have p := polyAfterFrame.comp polyAfterFrame
  have c := polyFirstFrame.comp polyAfterFrame
  have rest := c.comp polyAfterFrame
  have pos := combine Bool.and (polyNatLt (polyConst []) (r.comp hx))
    (polyNatLt (polyConst []) (r.comp hy))
  have inside := combine Bool.and (combine Bool.and pos
    (polyEndLE (p.comp polyFirstFrame) (r.comp hx) (polyFirstFrame.comp polyFirstFrame)))
    (polyEndLE (p.comp polyAfterFrame) (r.comp hy) (c.comp polyFirstFrame))
  exact combine Bool.and inside (polyAll2 (P := compareRow dx dy) (polyCompareRow hx hy)
    (polyPack r p) (rest.comp polyFirstFrame) (rest.comp polyAfterFrame))

/-- The placement test runs in polynomial time for polynomial-time dimension projections,
box bounds, item list and certificate, all supplied as bit strings. -/
public theorem polyPlacementCheck {dx dy W H rs ps : List Bool → List Bool} (hx : IsPolyTime dx)
    (hy : IsPolyTime dy) (hW : IsPolyTime W) (hH : IsPolyTime H) (hr : IsPolyTime rs)
    (hp : IsPolyTime ps) : IsPolyTime fun s => placementCheck dx dy (W s) (H s) (rs s) (ps s) :=
  combine Bool.and ((polyPair hp (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)) (polyAll2 (P := checkRow dx dy)
      (polyCheckRow hx hy) (polyPack hW (polyPack hH (polyPack hr hp))) hr hp)

/-! ### Reading the scans by index -/

private theorem lockstep {rs ps : List Bits} {R P : Bits} (hr : undelimitBlocks R = some rs)
    (hp : undelimitBlocks P = some ps) (f : Bits → Bits → Bits → Bool) (c : Bits) :
    all2 f c R P = true ↔ ps.length = rs.length ∧
      ∀ j < rs.length, f c (rs.getD j []) (ps.getD j []) = true := by
  simp only [all2, hr, hp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  rw [eq_comm (a := rs.length)]
  refine and_congr_right fun hl => ?_
  constructor
  · intro h j hj
    have hz : j < (rs.zip ps).length := by simp [hl, hj]
    simpa only [List.getElem_zip, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem ps _ (by omega : j < ps.length)] using h _ (List.getElem_mem hz)
  · intro h z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.length_zip, hl, min_self] at hj
    simpa only [List.getElem_zip, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem ps _ (by omega : j < ps.length)] using h j hj

private theorem distinct_records {P : Bits} {ps : List Bits} (hp : undelimitBlocks P = some ps) :
    FrameCount.countCheck false P [true, true] = true ↔
      ∀ j < ps.length, ∀ k < ps.length, j < k → ps.getD j [] ≠ ps.getD k [] := by
  have h : FrameCount.countCheck false P [true, true] = true ↔ ps.Nodup := by
    simp only [FrameCount.countCheck, hp, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
    exact forall_congr' fun p => forall_congr' fun hmem => by
      have := List.count_pos_iff.mpr hmem
      omega
  rw [h, List.Nodup, List.pairwise_iff_getElem]
  constructor
  · intro hn j hj k hk hjk
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
    exact hn j k hj hk hjk
  · intro hn j k hj hk hjk
    simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] using hn j hj k hk hjk

private def Layout (i : StripPackingInstance) (ps : List (ℕ × ℕ)) : Prop :=
  ps.length = i.1.length ∧
  (∀ j < i.1.length, fits i.2.1 i.2.2 (i.1.getD j (0, 0)) (ps.getD j (0, 0)) = true) ∧
  ∀ j < i.1.length, ∀ k < i.1.length, j < k →
    separate (i.1.getD j (0, 0)) (ps.getD j (0, 0))
      (i.1.getD k (0, 0)) (ps.getD k (0, 0)) = true

private theorem layout_iff (i : StripPackingInstance) :
    (∃ ps, Layout i ps) ↔ WellFormed i ∧ StripPackingFeasible i := by
  simp only [Layout, fits, separate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    StripPackingFeasible, or_assoc]
  constructor
  · rintro ⟨ps, hl, hf, hs⟩
    refine ⟨?_, ps, hl, fun j hj => ⟨(hf j hj).1.2, (hf j hj).2⟩, hs⟩
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    simpa only [List.getD_eq_getElem _ _ hj] using (hf j hj).1.1
  · rintro ⟨hw, ps, hl, hf, hs⟩
    refine ⟨ps, hl, fun j hj => ⟨⟨hw _ ?_, (hf j hj).1⟩, (hf j hj).2⟩, hs⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _

private theorem placementCheck_iff {rs ps : List Bits} {R P : Bits}
    (hr : undelimitBlocks R = some rs) (hp : undelimitBlocks P = some ps)
    (dx dy : Bits → Bits) (W H : Bits) :
    placementCheck dx dy W H R P = true ↔
      Layout (rs.map (dimensions dx dy), decodeNat W, decodeNat H) (ps.map corner) := by
  simp only [placementCheck, Bool.and_eq_true, distinct_records hp, lockstep hr hp, checkRow,
    firstFrame_delimit, afterFrame_delimit, compareRow, Bool.or_eq_true, decide_eq_true_eq,
    Layout, List.length_map]
  have read (l : List Bits) (f : Bits → ℕ × ℕ) (j : ℕ) (hj : j < l.length) :
      (l.map f).getD j (0, 0) = f (l.getD j []) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  constructor
  · rintro ⟨hd, hl, hall⟩
    refine ⟨hl, ?_, ?_⟩
    · intro j hj
      rw [read _ _ _ hj, read ps _ _ (by omega)]
      exact (hall j hj).1
    · intro j hj k hk hjk
      rw [read _ _ _ hj, read ps _ j (by omega), read _ _ _ hk, read ps _ k (by omega)]
      exact ((hall j hj).2.2 k hk).resolve_left (hd j (by omega) k (by omega) hjk)
  · rintro ⟨hl, hf, hs⟩
    simp only [← hl] at hf hs
    refine ⟨?_, hl, ?_⟩
    · intro j hj k hk hjk he
      have hj' := hf j hj
      have hk' := hf k hk
      have h := hs j hj k hk hjk
      rw [read ps _ _ hj] at hj' h
      rw [read ps _ _ hk] at hk' h
      simp only [he, fits, separate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        at hj' hk' h
      omega
    · intro j hj
      have hj' : j < ps.length := by omega
      have h := hf j hj'
      rw [read _ _ _ hj, read _ _ _ hj'] at h
      refine ⟨h, hl, ?_⟩
      intro k hk
      have hk' : k < ps.length := by omega
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · right
        have h := hs j hj' k hk' hjk
        rw [read _ _ _ hj, read _ _ _ hj', read _ _ _ hk, read _ _ _ hk'] at h
        exact h
      · exact Or.inl rfl
      · right
        have h := hs k hk' j hj' hkj
        rw [read _ _ _ hk, read _ _ _ hk', read _ _ _ hj, read _ _ _ hj'] at h
        simp only [separate, Bool.or_eq_true] at h ⊢
        tauto

/-! ### A short certificate for every packing -/

private theorem layout_length {i : StripPackingInstance} {ps : List (ℕ × ℕ)} (h : Layout i ps) :
    (bitEncode ps).length ≤ i.1.length * (4 * i.2.1.size + 2 * i.2.2.size + 3) := by
  have small (p : ℕ × ℕ) (hp : p ∈ ps) : p.1.size ≤ i.2.1.size ∧ p.2.size ≤ i.2.2.size := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hf := h.2.1 j (h.1 ▸ hj)
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem _ _ hj] at hf
    exact ⟨Nat.size_le_size (by omega), Nat.size_le_size (by omega)⟩
  rw [← h.1]
  clear h
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨hx, hy⟩ := small p List.mem_cons_self
    have ht := ih fun q hq => small q (List.mem_cons_of_mem p hq)
    change (delimit (bitEncode p) ++ bitEncode ps).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul ps.length, one_mul]
    omega

/-- Suppose `R` parses as item records `rs`, with width and height read by `dx` and `dy`.
There is an accepted certificate of at most `budget` bits exactly when the resulting strip
instance is well formed and feasible, provided the budget allows one framed pair per item
with coordinates as long as the respective box bounds. -/
public theorem exists_placementCheck {R : List Bool} {rs : List (List Bool)}
    (hr : undelimitBlocks R = some rs) (dx dy : List Bool → List Bool) (W H : List Bool)
    {budget : ℕ} (hb : rs.length * (4 * (decodeNat W).size + 2 * (decodeNat H).size + 3) ≤ budget) :
    (∃ w : List Bool, w.length ≤ budget ∧ placementCheck dx dy W H R w = true) ↔
      let i := (rs.map fun r => (decodeNat (dx r), decodeNat (dy r)), decodeNat W, decodeNat H)
      WellFormed i ∧ StripPackingFeasible i := by
  dsimp only
  rw [← layout_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    cases hp : undelimitBlocks w with
    | none => simp [placementCheck, FrameCount.countCheck, hp] at hw
    | some ps => exact ⟨ps.map corner, (placementCheck_iff hr hp dx dy W H).mp hw⟩
  · rintro ⟨ps, h⟩
    refine ⟨bitEncode ps, (layout_length h).trans (by simpa using hb), ?_⟩
    have hp : undelimitBlocks (bitEncode ps) = some (ps.map bitEncode) :=
      undelimitBlocks_flatten_delimit (ps.map bitEncode)
    have hc (p : ℕ × ℕ) : corner (bitEncode p) = p := by
      change corner (delimit (encodeNat p.1) ++ encodeNat p.2) = p
      simp [corner]
    apply (placementCheck_iff hr hp dx dy W H).mpr
    rw [List.map_map, show corner ∘ (bitEncode (α := ℕ × ℕ)) = id from funext hc, List.map_id]
    exact h

end MetaMathlibExt.Complexity.NPComplete.StripPacking

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PackingSquaresIntoSquareInstance) q.1).isSome &&
    decide (0 < decodeNat (afterFrame q.1)) &&
    StripPacking.placementCheck id id (afterFrame q.1) (afterFrame q.1) (firstFrame q.1) q.2

private theorem polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have self : IsPolyTime (id : Bits → Bits) := polyFromRaw unpack unframeBits_encode
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have side := x.comp polyAfterFrame
  have dec := polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat
  have test := StripPacking.polyPlacementCheck self self side side (x.comp polyFirstFrame) w
  refine polyFromRaw (combine Bool.and (combine Bool.and (dec _ x)
    (polyNatLt (polyConst []) side)) test) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private theorem verify_iff {x : Bits} {i : PackingSquaresIntoSquareInstance}
    (hx : bitDecode x = some i) :
    (∃ w : Bits, w.length ≤ 9 * (x.length + 1) ^ 2 ∧ verify (x, w) = true) ↔
      WellFormed i ∧ PackingSquaresIntoSquareFeasible i := by
  obtain ⟨a, b, hx', ha, hb⟩ := decoded_pair_parts hx
  rw [decode_list_nat] at ha
  obtain ⟨rs, hr, he⟩ := Option.map_eq_some_iff.mp ha
  have hs : decodeNat b = i.2 := Option.some.inj hb
  have hn : rs.length ≤ x.length := by simpa [← he] using decoded_fst_list_length_le hx
  have hk : (decodeNat b).size ≤ x.length + 1 := by
    rw [← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le b).trans (by rw [hx']; simp)
  have bound : rs.length * (4 * (decodeNat b).size + 2 * (decodeNat b).size + 3) ≤
      9 * (x.length + 1) ^ 2 := by
    exact (Nat.mul_le_mul hn (show 4 * (decodeNat b).size + 2 * (decodeNat b).size + 3 ≤
      9 * (x.length + 1) by omega)).trans (by nlinarith)
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    show firstFrame x = a by simp [hx'], show afterFrame x = b by simp [hx']]
  simp_rw [and_left_comm (b := 0 < decodeNat b)]
  rw [exists_and_left, StripPacking.exists_placementCheck hr id id b b bound]
  simp [WellFormed, PackingSquaresIntoSquareFeasible, toStripPacking, StripPacking.WellFormed,
    ← he, hs, Function.comp_def]
  tauto

/-- **PACKING SQUARES INTO A SQUARE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem packingSquaresIntoSquare_mem_NP :
    packingSquaresIntoSquareDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PackingSquaresIntoSquareInstance) x with
  | none => simp [packingSquaresIntoSquareDec, verify, hx]
  | some i => simpa [packingSquaresIntoSquareDec, hx] using (verify_iff hx).symm

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare
