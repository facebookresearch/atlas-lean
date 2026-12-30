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
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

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
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan ListChecks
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

attribute [local fun_prop] PolyRaw.le

private theorem polyCheckRow {dx dy : Bits → Bits} (hx : IsPolyTime dx) (hy : IsPolyTime dy) :
    IsPolyTime fun s => checkRow dx dy (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
  have hx := PolyRaw.of_bits hx
  have hy := PolyRaw.of_bits hy
  have first := PolyRaw.of_bits polyFirstFrame
  have after := PolyRaw.of_bits polyAfterFrame
  have frame := PolyRaw.of_bits polyDelimit
  have num : PolyRaw fun s : Bits => decodeNat s := .of_bits PolyTime.bitsNat
  have row : IsPolyTime fun s => compareRow dx dy (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    unfold compareRow separate dimensions corner
    exact PolyRaw.isPolyTime (by fun_prop)
  unfold checkRow fits dimensions corner
  exact combine Bool.and (PolyRaw.isPolyTime (by fun_prop)) (polyAll2 row
    (PolyRaw.isPolyTime (by fun_prop)) (PolyRaw.isPolyTime (by fun_prop))
    (PolyRaw.isPolyTime (by fun_prop)))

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
  simp only [all2, hr, hp, Bool.and_eq_true, decide_eq_true_eq, eq_comm (a := rs.length)]
  exact and_congr_right fun h => all_zip_eq_true_iff [] [] h.symm

private def Layout (i : StripPackingInstance) (ps : List (ℕ × ℕ)) : Prop :=
  ps.length = i.1.length ∧
  (∀ j < i.1.length, fits i.2.1 i.2.2 (i.1.getD j (0, 0)) (ps.getD j (0, 0)) = true) ∧
  ∀ j < i.1.length, ∀ k < i.1.length, j < k →
    separate (i.1.getD j (0, 0)) (ps.getD j (0, 0))
      (i.1.getD k (0, 0)) (ps.getD k (0, 0)) = true

private theorem layout_iff (i : StripPackingInstance) :
    (∃ ps, Layout i ps) ↔ WellFormed i ∧ StripPackingFeasible i := by
  simp only [Layout, fits, separate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    StripPackingFeasible, WellFormed, or_assoc, List.forall_mem_iff_getElem]
  constructor
  · rintro ⟨ps, hl, hf, hs⟩
    exact ⟨fun j hj => by simpa [hj] using (hf j hj).1.1, ps, hl,
      fun j hj => ⟨(hf j hj).1.2, (hf j hj).2⟩, hs⟩
  · rintro ⟨hw, ps, hl, hf, hs⟩
    exact ⟨ps, hl, fun j hj => ⟨⟨by simpa [hj] using hw j hj, (hf j hj).1⟩, (hf j hj).2⟩, hs⟩

private theorem placementCheck_iff {rs ps : List Bits} {R P : Bits}
    (hr : undelimitBlocks R = some rs) (hp : undelimitBlocks P = some ps)
    (dx dy : Bits → Bits) (W H : Bits) :
    placementCheck dx dy W H R P = true ↔
      Layout (rs.map (dimensions dx dy), decodeNat W, decodeNat H) (ps.map corner) := by
  have distinct : FrameCount.countCheck false P [true, true] = true ↔ ps.Nodup :=
    distinctFrames_iff hp
  simp only [placementCheck, Bool.and_eq_true, distinct, lockstep hr hp, checkRow,
    firstFrame_delimit, afterFrame_delimit, compareRow, Bool.or_eq_true, decide_eq_true_eq,
    Layout, List.length_map]
  rw [and_left_comm, List.Nodup, List.pairwise_iff_getElem]
  refine and_congr_right fun hl => ?_
  simp +contextual only [hl, true_and, getD_map_of_lt (a := []) (b := (0, 0))]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨fun j hj => (h j hj).1, fun j hj k hk hjk => ((h j hj).2 k hk).resolve_left ?_⟩
    grind
  · rintro ⟨hf, hs⟩
    refine ⟨fun j k hj hk hjk he => ?_, fun j hj => ⟨hf j hj, fun k hk => ?_⟩⟩
    · grind [fits, separate]
    · rcases lt_trichotomy j k with h | rfl | h
      · exact .inr (hs j hj k hk h)
      · exact .inl rfl
      · grind [separate]

/-! ### A short certificate for every packing -/

private theorem layout_length {i : StripPackingInstance} {ps : List (ℕ × ℕ)} (h : Layout i ps) :
    (bitEncode ps).length ≤ i.1.length * (4 * i.2.1.size + 2 * i.2.2.size + 3) := by
  rw [← h.1]
  refine (Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le
    (m := 2 * i.2.1.size + 1 + i.2.2.size) fun p hp => ?_).trans_eq (by ring)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  have hf := h.2.1 j (h.1 ▸ hj)
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_getElem _ _ hj] at hf
  have hx := Nat.size_le_size (show ps[j].1 ≤ i.2.1 by omega)
  have hy := Nat.size_le_size (show ps[j].2 ≤ i.2.2 by omega)
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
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
