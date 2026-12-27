/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Logic.Function.Iterate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Prod

/-!
# JIGSAW PUZZLE belongs to NP

A certificate is a list of records `(j, t, y, x)`, placing piece `j` at row `y` and
column `x` with `t` clockwise quarter turns. It contains every piece and every box
position exactly once. Abutting edges must fit, and all boundary edges must be flat.
-/

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

@[expose] public section

/-- An edge `(k, c)`: a pair of naturals, read as flat (`k = 0`), a tab of shape `c`
(`k = 1`), or a pocket of shape `c` (`k = 2`). The type also holds a tag `k ≥ 3`, which `Fits`
never matches, and a flat edge still carries a shape `c`, which `Fits` ignores; tags at most
`2` belong to `WellFormed`. -/
abbrev Edge := ℕ × ℕ

/-- A piece: its top, right, bottom and left edges. -/
abbrev Piece := Edge × Edge × Edge × Edge

/-- An instance: the pieces, the number of rows `h`, and the number of columns `w` of the
box. -/
abbrev JigsawPuzzleInstance := List Piece × ℕ × ℕ

/-- A quarter turn clockwise: the new top, right, bottom and left edges are the old left, top,
right and bottom edges. -/
def rotate (p : Piece) : Piece := (p.2.2.2, p.1, p.2.1, p.2.2.1)

/-- Two edges along a common side fit: both flat, or a tab and a pocket of the same shape. -/
def Fits (e e' : Edge) : Prop :=
  (e.1 = 0 ∧ e'.1 = 0) ∨ (e.1 = 1 ∧ e'.1 = 2 ∧ e.2 = e'.2) ∨ (e.1 = 2 ∧ e'.1 = 1 ∧ e.2 = e'.2)

/-- The piece at position `(y, x)`: piece `place (y, x)`, turned `turns (y, x)` quarter
turns. -/
def placed (i : JigsawPuzzleInstance) (place : Fin i.2.1 × Fin i.2.2 → Fin i.1.length)
    (turns : Fin i.2.1 × Fin i.2.2 → Fin 4) (q : Fin i.2.1 × Fin i.2.2) : Piece :=
  rotate^[turns q] (i.1.get (place q))

/-- Well-formedness of an instance: the box has positive height and width, and every edge is
flat, a tab, or a pocket (`k ≤ 2`). -/
def WellFormed (i : JigsawPuzzleInstance) : Prop :=
  0 < i.2.1 ∧ 0 < i.2.2 ∧ ∀ p ∈ i.1, p.1.1 ≤ 2 ∧ p.2.1.1 ≤ 2 ∧ p.2.2.1.1 ≤ 2 ∧ p.2.2.2.1 ≤ 2

/-- The pieces fill the box, each exactly once (`place` is a bijection), with rotations `turns`,
so that adjacent edges fit and every boundary edge is flat. -/
def JigsawPuzzleFeasible (i : JigsawPuzzleInstance) : Prop :=
  ∃ place : Fin i.2.1 × Fin i.2.2 → Fin i.1.length, Function.Bijective place ∧
    ∃ turns : Fin i.2.1 × Fin i.2.2 → Fin 4,
      (∀ (y : Fin i.2.1) (x x' : Fin i.2.2), (x' : ℕ) = (x : ℕ) + 1 →
        Fits (placed i place turns (y, x)).2.1 (placed i place turns (y, x')).2.2.2) ∧
      (∀ (y y' : Fin i.2.1) (x : Fin i.2.2), (y' : ℕ) = (y : ℕ) + 1 →
        Fits (placed i place turns (y, x)).2.2.1 (placed i place turns (y', x)).1) ∧
      (∀ q : Fin i.2.1 × Fin i.2.2, ((q.1 : ℕ) = 0 → (placed i place turns q).1.1 = 0) ∧
        ((q.1 : ℕ) + 1 = i.2.1 → (placed i place turns q).2.2.1.1 = 0) ∧
        ((q.2 : ℕ) = 0 → (placed i place turns q).2.2.2.1 = 0) ∧
        ((q.2 : ℕ) + 1 = i.2.2 → (placed i place turns q).2.1.1 = 0))

open Classical in
/-- JIGSAW PUZZLE as a decision problem over bitstrings. -/
noncomputable def jigsawPuzzleDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := JigsawPuzzleInstance) x with
  | some i => decide (WellFormed i ∧ JigsawPuzzleFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (polyAppend polyBlocks polyPair unframeBits unframeBits_encode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Certificate := List Entry

-- The fields of a framed quadruple, and the number fields of an instance.
private abbrev field1 := firstFrame
private abbrev field2 (r : Bits) := firstFrame (afterFrame r)
private abbrev field3 (r : Bits) := firstFrame (afterFrame (afterFrame r))
private abbrev field4 (r : Bits) := afterFrame (afterFrame (afterFrame r))
private abbrev height (i : Bits) := field2 i
private abbrev width (i : Bits) := afterFrame (afterFrame i)

private abbrev zero : Bits := []
private abbrev one : Bits := [true]
private abbrev two : Bits := [false, true]
private abbrev three : Bits := [true, true]
private abbrev four : Bits := [false, false, true]
private abbrev natEq := EdgeMatchingPuzzle.natEqB
private def natLt (a b : Bits) : Bool := decide (decodeNat a < decodeNat b)
private def next (a : Bits) : Bits := encodeNat (decodeNat a + 1)
private def implies (p q : Bool) : Bool := !p || q

private def flat (e : Bits) : Bool := (firstFrame e).isEmpty

private def fitsRaw (e f : Bits) : Bool :=
  (flat e && flat f) ||
    (((natEq (firstFrame e) one && natEq (firstFrame f) two) ||
      (natEq (firstFrame e) two && natEq (firstFrame f) one)) &&
      natEq (afterFrame e) (afterFrame f))

private def validPiece (_ p : Bits) : Bool :=
  natLt (firstFrame (field1 p)) three && natLt (firstFrame (field2 p)) three &&
    natLt (firstFrame (field3 p)) three && natLt (firstFrame (field4 p)) three

private def oriented (T r : Bits) : Bits :=
  EdgeMatchingPuzzle.tileRaw T (delimit (field1 r) ++ field2 r)

private def entryRaw (i r : Bits) : Bool :=
  let p := oriented (firstFrame i) r
  let y := field3 r
  let x := field4 r
  frameLt (field1 r) (firstFrame i) && natLt (field2 r) four &&
    natLt y (height i) && natLt x (width i) &&
    implies y.isEmpty (flat (field1 p)) &&
    implies (natEq (next y) (height i)) (flat (field3 p)) &&
    implies x.isEmpty (flat (field4 p)) &&
    implies (natEq (next x) (width i)) (flat (field2 p))

-- Entries at the same position must name the same piece. Distinct piece indices are checked
-- separately, so this prevents two records from claiming the same position.
private def pairRaw (T a b : Bits) : Bool :=
  let sameRow := natEq (field3 a) (field3 b)
  let sameCol := natEq (field4 a) (field4 b)
  let p := oriented T a
  let q := oriented T b
  implies (sameRow && sameCol) (natEq (field1 a) (field1 b)) &&
    implies (sameRow && natEq (next (field4 a)) (field4 b))
      (fitsRaw (field2 p) (field4 q)) &&
    implies (sameCol && natEq (next (field3 a)) (field3 b))
      (fitsRaw (field3 p) (field1 q))

private def againstAll (c a : Bits) : Bool :=
  allF (fun d b => pairRaw (firstFrame d) (afterFrame d) b)
    (delimit (firstFrame c) ++ a) (afterFrame c)

private def checkRaw (i g : Bits) : Bool :=
  let T := firstFrame i
  !(height i).isEmpty && !(width i).isEmpty && allF validPiece [] T &&
    frameCountEq (encodeNat (decodeNat (height i) * decodeNat (width i))) g &&
    all2 (fun _ _ _ => true) [] g T &&
    FrameCount.countCheck false (EdgeMatchingPuzzle.idxCodes (delimit g)) three &&
    allF entryRaw i g && allF againstAll (delimit T ++ g) g

-- The instance and certificate must decode before checking the placement.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := JigsawPuzzleInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### Running time -/

private theorem polyField2 {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => field2 (f s)) := (hf.comp polyAfterFrame).comp polyFirstFrame

private theorem polyField3 {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => field3 (f s)) :=
  polyField2 (hf.comp polyAfterFrame)

private theorem polyField4 {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => field4 (f s)) :=
  ((hf.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem polyFlat {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => flat (f s)) := (hf.comp polyFirstFrame).comp polyIsEmpty

private theorem polyNext {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => next (f s)) := polyEncodeAdd hf (polyConst one)

private theorem polyFitsRaw {e f : Bits → Bits} (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime (fun s => fitsRaw (e s) (f s)) := by
  have hE := he.comp polyFirstFrame
  have hF := hf.comp polyFirstFrame
  exact combine Bool.or (combine Bool.and (polyFlat he) (polyFlat hf))
    (combine Bool.and (combine Bool.or
      (combine Bool.and (polyNatEq hE (polyConst one)) (polyNatEq hF (polyConst two)))
      (combine Bool.and (polyNatEq hE (polyConst two)) (polyNatEq hF (polyConst one))))
      (polyNatEq (he.comp polyAfterFrame) (hf.comp polyAfterFrame)))

private theorem polyValidPiece : IsPolyTime (fun s => validPiece (firstFrame s) (afterFrame s)) :=
  let hA := polyAfterFrame
  let hF := polyFirstFrame
  combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt ((hA.comp hF).comp hF) (polyConst three))
    (polyNatLt ((polyField2 hA).comp hF) (polyConst three)))
    (polyNatLt ((polyField3 hA).comp hF) (polyConst three)))
    (polyNatLt ((polyField4 hA).comp hF) (polyConst three))

private theorem polyOriented {T r : Bits → Bits} (hT : IsPolyTime T) (hr : IsPolyTime r) :
    IsPolyTime (fun s => oriented (T s) (r s)) :=
  EdgeMatchingPuzzle.polyTileRaw hT (polyPack (hr.comp polyFirstFrame) (polyField2 hr))

private theorem polyEntryRaw : IsPolyTime (fun s => entryRaw (firstFrame s) (afterFrame s)) := by
  have hi := polyFirstFrame
  have hr := polyAfterFrame
  have hT := hi.comp polyFirstFrame
  have hh := polyField2 hi
  have hw := (hi.comp polyAfterFrame).comp polyAfterFrame
  have hy := polyField3 hr
  have hx := polyField4 hr
  have hp := polyOriented hT hr
  unfold entryRaw
  repeat' apply combine Bool.and
  · exact polyFrameLt (hr.comp polyFirstFrame) hT
  · exact polyNatLt (polyField2 hr) (polyConst four)
  · exact polyNatLt hy hh
  · exact polyNatLt hx hw
  · exact combine implies (hy.comp polyIsEmpty) (polyFlat (hp.comp polyFirstFrame))
  · exact combine implies (polyNatEq (polyNext hy) hh) (polyFlat (polyField3 hp))
  · exact combine implies (hx.comp polyIsEmpty) (polyFlat (polyField4 hp))
  · exact combine implies (polyNatEq (polyNext hx) hw) (polyFlat (polyField2 hp))

private theorem polyPairRaw {T a b : Bits → Bits} (hT : IsPolyTime T) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => pairRaw (T s) (a s) (b s)) := by
  have hy := polyField3 ha
  have hy' := polyField3 hb
  have hx := polyField4 ha
  have hx' := polyField4 hb
  have hY := polyNatEq hy hy'
  have hX := polyNatEq hx hx'
  have hp := polyOriented hT ha
  have hq := polyOriented hT hb
  exact combine Bool.and (combine Bool.and
    (combine implies (combine Bool.and hY hX)
      (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame)))
    (combine implies (combine Bool.and hY (polyNatEq (polyNext hx) hx'))
      (polyFitsRaw (polyField2 hp) (polyField4 hq))))
    (combine implies (combine Bool.and hX (polyNatEq (polyNext hy) hy'))
      (polyFitsRaw (polyField3 hp) (hq.comp polyFirstFrame)))

private theorem polyAgainstAll :
    IsPolyTime (fun s => againstAll (firstFrame s) (afterFrame s)) := by
  have h : IsPolyTime (fun s => pairRaw (firstFrame (firstFrame s))
      (afterFrame (firstFrame s)) (afterFrame s)) :=
    polyPairRaw (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame
  exact polyAllF (P := fun d b => pairRaw (firstFrame d) (afterFrame d) b) h
    (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame)
    (polyFirstFrame.comp polyAfterFrame)

private theorem polyCheckRaw {i g : Bits → Bits} (hi : IsPolyTime i) (hg : IsPolyTime g) :
    IsPolyTime (fun s => checkRaw (i s) (g s)) := by
  have hT := hi.comp polyFirstFrame
  have hh := polyField2 hi
  have hw := (hi.comp polyAfterFrame).comp polyAfterFrame
  have hconstant : IsPolyTime (fun _ : Bits => true) :=
    combine (fun _ _ => true) polyIsEmpty polyIsEmpty
  have hidx : IsPolyTime (fun s => EdgeMatchingPuzzle.idxCodes (delimit (g s))) := by
    have h := (polyPack hg (polyConst [])).comp EdgeMatchingPuzzle.polyIdxCodes
    simpa only [Function.comp_def, List.append_nil] using h
  unfold checkRaw
  repeat' apply combine Bool.and
  · exact polyNotB (hh.comp polyIsEmpty)
  · exact polyNotB (hw.comp polyIsEmpty)
  · exact polyAllF polyValidPiece (polyConst []) hT
  · exact polyFrameCountEq (polyEncodeMul hh hw) hg
  · exact polyAll2 hconstant (polyConst []) hg hT
  · exact (polyPair hidx (polyConst three)).comp (FrameCount.isPolyTime_countCheck false)
  · exact polyAllF polyEntryRaw hi hg
  · exact polyAllF polyAgainstAll (polyPack hT hg) hg

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hi := polyFirstFrame.comp hu
  have hg := polyAfterFrame.comp hu
  have hNat := polyDecodable_nat
  have hEdge : PolyDecodable Edge := polyDecodable_prod hNat hNat
  have hPiece : PolyDecodable Piece :=
    polyDecodable_prod hEdge (polyDecodable_prod hEdge (polyDecodable_prod hEdge hEdge))
  have hInst : PolyDecodable JigsawPuzzleInstance :=
    polyDecodable_prod (polyDecodable_list hPiece) (polyDecodable_prod hNat hNat)
  have hCert : PolyDecodable Certificate := polyDecodable_list (polyDecodable_prod hNat
    (polyDecodable_prod hNat (polyDecodable_prod hNat hNat)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hInst _ hi) (hCert _ hg))
    (polyCheckRaw hi hg)) ?_
  rintro ⟨i, g⟩
  have h : bitEncode (i, g) = delimit (bitEncode i) ++ bitEncode g := rfl
  simp only [h, Function.comp_apply, unframeBits_encode, firstFrame_delimit, afterFrame_delimit,
    verify]

/-! ### Correctness on decoded values -/

private def readEdge (e : Bits) : Edge := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def readPiece (p : Bits) : Piece :=
  (readEdge (field1 p), readEdge (field2 p), readEdge (field3 p), readEdge (field4 p))

private def readEntry (r : Bits) : Entry :=
  (decodeNat (field1 r), decodeNat (field2 r), decodeNat (field3 r), decodeNat (field4 r))

private theorem readEdge_eq {e : Bits} {a : Edge} (h : bitDecode e = some a) :
    readEdge e = a := by
  obtain ⟨a, b⟩ := a
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private theorem readPiece_eq {p : Bits} {a : Piece} (h : bitDecode p = some a) :
    readPiece p = a := by
  obtain ⟨a, b, c, d⟩ := a
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  obtain ⟨hb, hr⟩ := decode_pair_fields hr
  obtain ⟨hc, hd⟩ := decode_pair_fields hr
  exact Prod.ext (readEdge_eq ha) (Prod.ext (readEdge_eq hb)
    (Prod.ext (readEdge_eq hc) (readEdge_eq hd)))

private theorem readEntry_eq {r : Bits} {a : Entry} (h : bitDecode r = some a) :
    readEntry r = a := by
  obtain ⟨j, t, y, x⟩ := a
  obtain ⟨hj, hr⟩ := decode_pair_fields h
  obtain ⟨ht, hr⟩ := decode_pair_fields hr
  obtain ⟨hy, hx⟩ := decode_pair_fields hr
  exact Prod.ext (Option.some.inj hj) (Prod.ext (Option.some.inj ht)
    (Prod.ext (Option.some.inj hy) (Option.some.inj hx)))

private theorem instance_fields {i : Bits} {I : JigsawPuzzleInstance} (h : bitDecode i = some I) :
    bitDecode (field1 i) = some I.1 ∧ decodeNat (height i) = I.2.1 ∧
      decodeNat (width i) = I.2.2 := by
  obtain ⟨T, H, W⟩ := I
  obtain ⟨hT, hr⟩ := decode_pair_fields h
  obtain ⟨hh, hw⟩ := decode_pair_fields hr
  exact ⟨hT, Option.some.inj hh, Option.some.inj hw⟩

private theorem flat_iff (e : Bits) : flat e = true ↔ (readEdge e).1 = 0 := by
  simp [flat, readEdge, decodeNat_eq_zero_iff]

private theorem fitsRaw_iff (e f : Bits) : fitsRaw e f = true ↔ Fits (readEdge e) (readEdge f) := by
  simp only [fitsRaw, Bool.and_eq_true, Bool.or_eq_true, flat_iff,
    EdgeMatchingPuzzle.natEqB, decide_eq_true_eq, Fits, readEdge,
    show decodeNat one = 1 from rfl, show decodeNat two = 2 from rfl]
  tauto

private def PieceValid (p : Piece) : Prop :=
  p.1.1 ≤ 2 ∧ p.2.1.1 ≤ 2 ∧ p.2.2.1.1 ≤ 2 ∧ p.2.2.2.1 ≤ 2

private theorem validPiece_iff {b : Bits} {p : Piece} (hb : bitDecode b = some p) :
    validPiece [] b = true ↔ PieceValid p := by
  rw [← readPiece_eq hb]
  simp only [validPiece, natLt, Bool.and_eq_true, decide_eq_true_eq, PieceValid, readPiece,
    readEdge, show decodeNat three = 3 from rfl]
  omega

private theorem readPiece_rotateRaw (p : Bits) :
    readPiece (EdgeMatchingPuzzle.rotateRaw p) = rotate (readPiece p) := by
  simp [readPiece, EdgeMatchingPuzzle.rotateRaw, rotate, field2, field3, field4]

private theorem readPiece_rotRaw (t p : Bits) :
    readPiece (EdgeMatchingPuzzle.rotRaw t p) = rotate^[min (decodeNat t) 3] (readPiece p) := by
  simp only [EdgeMatchingPuzzle.rotRaw, EdgeMatchingPuzzle.natEqB, decide_eq_true_eq,
    show decodeNat zero = 0 from rfl, show decodeNat one = 1 from rfl,
    show decodeNat two = 2 from rfl]
  split_ifs with h0 h1 h2
  · simp [h0]
  · simp [h1, readPiece_rotateRaw]
  · simp [h2, readPiece_rotateRaw, Function.iterate_succ_apply']
  · have hm : min (decodeNat t) 3 = 3 := by omega
    simp [hm, readPiece_rotateRaw, Function.iterate_succ_apply']

private def atEntry (T : List Piece) (r : Entry) : Piece :=
  rotate^[min r.2.1 3] (T.getD r.1 ((0, 0), (0, 0), (0, 0), (0, 0)))

private theorem readPiece_frameAt {b : Bits} {T : List Piece} (hb : bitDecode b = some T)
    (j : Bits) :
    readPiece (frameAt j b) = T.getD (decodeNat j) ((0, 0), (0, 0), (0, 0), (0, 0)) := by
  by_cases hj : decodeNat j < T.length
  · rw [List.getD_eq_getElem _ _ hj, readPiece_eq (frameAt_decode hb hj)]
  · rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨ps, rfl, hp⟩ := EdgeMatchingPuzzle.list_parts hb
    have hnil : frameAt j (ps.map delimit).flatten = [] := by
      simp only [frameAt, undelimitBlocks_flatten_delimit]
      exact List.getD_eq_default _ _ (hp.length_eq ▸ Nat.le_of_not_gt hj)
    rw [hnil]
    rfl

private theorem readPiece_oriented {b r : Bits} {T : List Piece} {a : Entry}
    (hb : bitDecode b = some T) (hr : bitDecode r = some a) :
    readPiece (oriented b r) = atEntry T a := by
  rw [oriented, EdgeMatchingPuzzle.tileRaw, afterFrame_delimit, firstFrame_delimit,
    readPiece_rotRaw, readPiece_frameAt hb, ← readEntry_eq hr]
  rfl

private def Boundary (h w : ℕ) (y x : ℕ) (p : Piece) : Prop :=
  (y = 0 → p.1.1 = 0) ∧ (y + 1 = h → p.2.2.1.1 = 0) ∧
    (x = 0 → p.2.2.2.1 = 0) ∧ (x + 1 = w → p.2.1.1 = 0)

private def EntryOk (I : JigsawPuzzleInstance) (a : Entry) : Prop :=
  a.1 < I.1.length ∧ a.2.1 < 4 ∧ a.2.2.1 < I.2.1 ∧ a.2.2.2 < I.2.2 ∧
    Boundary I.2.1 I.2.2 a.2.2.1 a.2.2.2 (atEntry I.1 a)

private def PairOk (T : List Piece) (a b : Entry) : Prop :=
  let p := atEntry T a
  let q := atEntry T b
  (a.2.2 = b.2.2 → a.1 = b.1) ∧
    (a.2.2.1 = b.2.2.1 → a.2.2.2 + 1 = b.2.2.2 → Fits p.2.1 q.2.2.2) ∧
    (a.2.2.2 = b.2.2.2 → a.2.2.1 + 1 = b.2.2.1 → Fits p.2.2.1 q.1)

private theorem implies_iff (p q : Bool) : implies p q = true ↔ (p = true → q = true) := by
  cases p <;> simp [implies]

private theorem entryRaw_iff {i r : Bits} {I : JigsawPuzzleInstance} {a : Entry}
    (hi : bitDecode i = some I) (hr : bitDecode r = some a) :
    entryRaw i r = true ↔ EntryOk I a := by
  obtain ⟨hT, hh, hw⟩ := instance_fields hi
  have he := readEntry_eq hr
  have h₁ : decodeNat (field1 r) = a.1 := congrArg Prod.fst he
  have h₂ : decodeNat (field2 r) = a.2.1 := congrArg (fun p : Entry => p.2.1) he
  have h₃ : decodeNat (field3 r) = a.2.2.1 := congrArg (fun p : Entry => p.2.2.1) he
  have h₄ : decodeNat (field4 r) = a.2.2.2 := congrArg (fun p : Entry => p.2.2.2) he
  have hz (b : Bits) : b.isEmpty = true ↔ decodeNat b = 0 := by simp [decodeNat_eq_zero_iff]
  have hp := readPiece_oriented hT hr
  simp only [entryRaw, Bool.and_eq_true, frameLt_decode hT, natLt, implies_iff, flat_iff,
    EdgeMatchingPuzzle.natEqB, next, decode_encodeNat, decide_eq_true_eq, hz, hh, hw, h₁, h₂, h₃,
    h₄, show decodeNat four = 4 from rfl, EntryOk, Boundary]
  have ht : (readEdge (field1 (oriented (firstFrame i) r))).1 = (atEntry I.1 a).1.1 :=
    congrArg (fun p : Piece => p.1.1) hp
  have hbot : (readEdge (field3 (oriented (firstFrame i) r))).1 = (atEntry I.1 a).2.2.1.1 :=
    congrArg (fun p : Piece => p.2.2.1.1) hp
  have hleft : (readEdge (field4 (oriented (firstFrame i) r))).1 = (atEntry I.1 a).2.2.2.1 :=
    congrArg (fun p : Piece => p.2.2.2.1) hp
  have hright : (readEdge (field2 (oriented (firstFrame i) r))).1 = (atEntry I.1 a).2.1.1 :=
    congrArg (fun p : Piece => p.2.1.1) hp
  rw [ht, hbot, hleft, hright]
  tauto

private theorem pairRaw_iff {T a b : Bits} {ts : List Piece} {p q : Entry}
    (hT : bitDecode T = some ts) (ha : bitDecode a = some p) (hb : bitDecode b = some q) :
    pairRaw T a b = true ↔ PairOk ts p q := by
  have h₁ := readPiece_oriented hT ha
  have h₂ := readPiece_oriented hT hb
  simp only [pairRaw, Bool.and_eq_true, implies_iff, fitsRaw_iff, EdgeMatchingPuzzle.natEqB,
    next, decode_encodeNat, decide_eq_true_eq, PairOk, and_imp]
  change (((readEntry a).2.2.1 = (readEntry b).2.2.1 →
      (readEntry a).2.2.2 = (readEntry b).2.2.2 → (readEntry a).1 = (readEntry b).1) ∧
      ((readEntry a).2.2.1 = (readEntry b).2.2.1 →
      (readEntry a).2.2.2 + 1 = (readEntry b).2.2.2 →
        Fits (readPiece (oriented T a)).2.1 (readPiece (oriented T b)).2.2.2)) ∧
      ((readEntry a).2.2.2 = (readEntry b).2.2.2 →
        (readEntry a).2.2.1 + 1 = (readEntry b).2.2.1 →
          Fits (readPiece (oriented T a)).2.2.1 (readPiece (oriented T b)).1) ↔ _
  rw [readEntry_eq ha, readEntry_eq hb, h₁, h₂, Prod.ext_iff]
  tauto

private theorem allF_iff {α : Type} [BitstringEncoding α] {b c : Bits} {xs : List α}
    {P : Bits → Bits → Bool} {R : α → Prop} (hb : bitDecode b = some xs)
    (hR : ∀ z a, bitDecode z = some a → (P c z = true ↔ R a)) :
    allF P c b = true ↔ ∀ a ∈ xs, R a := by
  classical
  rw [allF_decode (Q := fun a => decide (R a)) hb fun z a hz =>
    Bool.eq_iff_iff.2 ((hR z a hz).trans (by simp)), List.all_eq_true]
  simp only [decide_eq_true_eq]

private theorem idxCodes_eq {g : Bits} {G : Certificate} (hg : bitDecode g = some G) :
    EdgeMatchingPuzzle.idxCodes (delimit g) = bitEncode (G.map Prod.fst) := by
  obtain ⟨ps, rfl, hps⟩ := EdgeMatchingPuzzle.list_parts hg
  clear hg
  have asPairs : ∃ es : List EdgeMatchingPuzzle.Entry,
      List.Forall₂ (fun b e => bitDecode b = some e) ps es ∧ es.map Prod.fst = G.map Prod.fst := by
    induction hps with
    | nil => exact ⟨[], .nil, rfl⟩
    | @cons b a bs as hab _ ih =>
      obtain ⟨es, hb, he⟩ := ih
      obtain ⟨j, t, y, x⟩ := a
      obtain ⟨q, r, rfl, ha, _⟩ := decoded_pair_parts hab
      have hpair : bitDecode (α := ℕ × ℕ) (delimit q ++ r) = some (j, decodeNat r) := by
        change (match undelimit (delimit q ++ r) with
          | none => none
          | some (p, rest) => (bitDecode (α := ℕ) p).bind fun n =>
              (bitDecode (α := ℕ) rest).map fun m => (n, m)) = _
        simp only [undelimit_delimit, ha]
        rfl
      exact ⟨(j, decodeNat r) :: es, .cons hpair hb, by simp [he]⟩
  obtain ⟨es, hes, hf⟩ := asPairs
  have hd : bitDecode (α := List EdgeMatchingPuzzle.Entry) (ps.map delimit).flatten = some es := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr hes
  have hd' : bitDecode (α := EdgeMatchingPuzzle.Certificate) (delimit (ps.map delimit).flatten) =
      some [es] := by
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    have hs := undelimitBlocks_flatten_delimit [(ps.map delimit).flatten]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      at hs
    rw [hs]
    simp [hd]
  simpa [EdgeMatchingPuzzle.indices, hf] using EdgeMatchingPuzzle.idxCodes_eq hd'

private theorem distinct_iff (js : List ℕ) :
    FrameCount.countCheck false (bitEncode js) three = true ↔ js.Nodup := by
  rw [EdgeMatchingPuzzle.countCheck_codes, List.all_eq_true, List.nodup_iff_count_le_one]
  simp only [decide_eq_true_eq, not_le]
  constructor
  · intro h j
    by_cases hj : j ∈ js
    · have := h j hj
      omega
    · simp [List.count_eq_zero_of_not_mem hj]
  · intro h j _
    have := h j
    omega

private def Valid (I : JigsawPuzzleInstance) (G : Certificate) : Prop :=
  WellFormed I ∧ G.length = I.2.1 * I.2.2 ∧ G.length = I.1.length ∧
    (G.map Prod.fst).Nodup ∧ (∀ a ∈ G, EntryOk I a) ∧ (∀ a ∈ G, ∀ b ∈ G, PairOk I.1 a b)

private theorem checkRaw_iff {i g : Bits} {I : JigsawPuzzleInstance} {G : Certificate}
    (hi : bitDecode i = some I) (hg : bitDecode g = some G) : checkRaw i g = true ↔ Valid I G := by
  obtain ⟨hT, hh, hw⟩ := instance_fields hi
  have hPairs : allF againstAll (delimit (firstFrame i) ++ g) g = true ↔
      ∀ a ∈ G, ∀ b ∈ G, PairOk I.1 a b := by
    apply allF_iff hg
    intro z a hz
    simp only [againstAll, firstFrame_delimit, afterFrame_delimit]
    exact allF_iff hg fun _ _ hb => by simpa using pairRaw_iff hT hz hb
  have hCount : all2 (fun _ _ _ => true) [] g (firstFrame i) = decide (G.length = I.1.length) := by
    rw [all2_decode hg hT (Q := fun _ _ => true) fun _ _ _ _ _ _ => rfl]
    simp
  have hpos (z : Bits) : (!z.isEmpty) = true ↔ 0 < decodeNat z := by
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  simp only [checkRaw, Bool.and_eq_true, hpos, hh, hw, allF_iff hT (fun _ _ => validPiece_iff),
    frameCountEq_decode hg, decode_encodeNat, decide_eq_true_eq, hCount, idxCodes_eq hg,
    distinct_iff, allF_iff hg (fun _ _ => entryRaw_iff hi), hPairs, Valid, WellFormed, PieceValid]
  tauto

/-! ### A passing certificate is exactly a solution -/

private theorem Valid.sound {I : JigsawPuzzleInstance} {G : Certificate} (h : Valid I G) :
    WellFormed I ∧ JigsawPuzzleFeasible I := by
  obtain ⟨T, H, W⟩ := I
  obtain ⟨hw, hbox, hpieces, hnd, he, hp⟩ := h
  let E (k : Fin G.length) : Entry := G.get k
  have mem (k : Fin G.length) : E k ∈ G := List.get_mem _ _
  have ok (k : Fin G.length) := he (E k) (mem k)
  let piece (k : Fin G.length) : Fin T.length := ⟨(E k).1, (ok k).1⟩
  let cell (k : Fin G.length) : Fin H × Fin W :=
    (⟨(E k).2.2.1, (ok k).2.2.1⟩, ⟨(E k).2.2.2, (ok k).2.2.2.1⟩)
  have pieceInj : Function.Injective piece := by
    intro k l hkl
    let hlen : G.length = (G.map Prod.fst).length := by simp
    apply (Fin.cast_inj hlen).1
    apply List.nodup_iff_injective_get.mp hnd
    simpa [E, piece] using congrArg Fin.val hkl
  have cellInj : Function.Injective cell := by
    intro k l hkl
    apply pieceInj
    apply Fin.ext
    exact (hp (E k) (mem k) (E l) (mem l)).1
      (congrArg (fun p : Fin H × Fin W => (p.1.val, p.2.val)) hkl)
  have hPiece : Function.Bijective piece :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨pieceInj, by simpa using hpieces⟩
  have hCell : Function.Bijective cell :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨cellInj, by simpa using hbox⟩
  let k := (Equiv.ofBijective cell hCell).symm
  let place := piece ∘ k
  let turns (p : Fin H × Fin W) : Fin 4 := ⟨(E (k p)).2.1, (ok (k p)).2.1⟩
  have hk (p : Fin H × Fin W) : cell (k p) = p := (Equiv.ofBijective cell hCell).apply_symm_apply p
  have row (p : Fin H × Fin W) : (E (k p)).2.2.1 = p.1.val := congrArg (Fin.val ∘ Prod.fst) (hk p)
  have col (p : Fin H × Fin W) : (E (k p)).2.2.2 = p.2.val := congrArg (Fin.val ∘ Prod.snd) (hk p)
  have placed_eq (p : Fin H × Fin W) : atEntry T (E (k p)) = placed (T, H, W) place turns p := by
    have ht := (ok (k p)).2.1
    rw [atEntry, min_eq_left (by omega), List.getD_eq_getElem _ _ (ok (k p)).1]
    rfl
  have relevant (p q : Fin H × Fin W) := hp (E (k p)) (mem (k p)) (E (k q)) (mem (k q))
  refine ⟨hw, place, hPiece.comp k.bijective, turns, ?_, ?_, ?_⟩
  · intro y x x' hx
    rw [← placed_eq, ← placed_eq]
    exact (relevant (y, x) (y, x')).2.1 (by rw [row, row]) (by simpa only [col] using hx.symm)
  · intro y y' x hy
    rw [← placed_eq, ← placed_eq]
    exact (relevant (y, x) (y', x)).2.2 (by rw [col, col]) (by simpa only [row] using hy.symm)
  · intro p
    have hb := (ok (k p)).2.2.2.2
    simpa only [Boundary, row, col, placed_eq] using hb

private theorem exists_valid {I : JigsawPuzzleInstance} (hw : WellFormed I)
    (hf : JigsawPuzzleFeasible I) : ∃ G, Valid I G := by
  obtain ⟨T, H, W⟩ := I
  obtain ⟨place, hp, turns, hH, hV, hB⟩ := hf
  let pos := (Equiv.ofBijective place hp).symm
  let E (j : Fin T.length) : Entry := (j, (turns (pos j)).val, (pos j).1.val, (pos j).2.val)
  have hPieces : H * W = T.length := by simpa using Fintype.card_of_bijective hp
  have horient (j : Fin T.length) : atEntry T (E j) = placed (T, H, W) place turns (pos j) := by
    have ht := (turns (pos j)).isLt
    have he : place (pos j) = j := (Equiv.ofBijective place hp).apply_symm_apply j
    unfold atEntry placed
    change rotate^[min (turns (pos j)).val 3] (T.getD j.val _) = _
    rw [he, min_eq_left (by omega), List.getD_eq_getElem _ _ j.isLt]
    rfl
  refine ⟨List.ofFn E, hw, by simpa using hPieces.symm, List.length_ofFn, ?_, ?_, ?_⟩
  · rw [List.map_ofFn, List.nodup_ofFn]
    exact Fin.val_injective
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨j.isLt, (turns (pos j)).isLt, (pos j).1.isLt, (pos j).2.isLt, ?_⟩
    simpa only [Boundary, E, horient] using hB (pos j)
  · intro a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    -- Use the respective row or column equality only for the relevant neighboring pair.
    simp only [PairOk, horient]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have he : pos j = pos l := Prod.ext (Fin.ext (congrArg Prod.fst h))
        (Fin.ext (congrArg Prod.snd h))
      exact congrArg Fin.val (pos.injective he)
    · intro hy hx
      have hy' : (pos j).1 = (pos l).1 := Fin.ext hy
      have h := hH (pos j).1 (pos j).2 (pos l).2 hx.symm
      rwa [show ((pos j).1, (pos l).2) = pos l from Prod.ext hy' rfl] at h
    · intro hx hy
      have hx' : (pos j).2 = (pos l).2 := Fin.ext hx
      have h := hV (pos j).1 (pos l).1 (pos j).2 hy.symm
      rwa [show ((pos l).1, (pos j).2) = pos l from Prod.ext rfl hx'] at h

private theorem length_certificate_le {i : Bits} {I : JigsawPuzzleInstance} {G : Certificate}
    (hi : bitDecode i = some I) (hv : Valid I G) :
    (bitEncode G).length ≤ 16 * (i.length + 1) ^ 2 := by
  have hT : I.1.length ≤ i.length := decoded_fst_list_length_le hi
  have hH : I.2.1 ≤ I.1.length := (Nat.le_mul_of_pos_right _ hv.1.2.1).trans
    (hv.2.1.symm.trans hv.2.2.1).le
  have hW : I.2.2 ≤ I.1.length := (Nat.le_mul_of_pos_left _ hv.1.1).trans
    (hv.2.1.symm.trans hv.2.2.1).le
  have size {n : ℕ} (hn : n < i.length) : n.size ≤ i.length :=
    Nat.size_le.2 (hn.trans (Nat.lt_two_pow_self (n := i.length)))
  have hEntry (r : Entry) (hr : r ∈ G) : (bitEncode r).length ≤ 7 * i.length + 7 := by
    obtain ⟨j, t, y, x⟩ := r
    obtain ⟨hj, ht, hy, hx, _⟩ := hv.2.2.2.2.1 _ hr
    dsimp only at hj ht hy hx
    have hJ := size (hj.trans_le hT)
    have hY := size (hy.trans_le (hH.trans hT))
    have hX := size (hx.trans_le (hW.trans hT))
    have hR : t.size ≤ 2 := Nat.size_le.2 (by omega)
    change (delimit (bitEncode j) ++ (delimit (bitEncode t) ++
      (delimit (bitEncode y) ++ bitEncode x))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have h := EdgeMatchingPuzzle.length_encode_list_le G _ hEntry
  have hn := Nat.mul_le_mul_right (2 * (7 * i.length + 7) + 1) (hv.2.2.1.le.trans hT)
  exact h.trans (hn.trans (by nlinarith))

/-- **JIGSAW PUZZLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem jigsawPuzzle_mem_NP : jigsawPuzzleDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun i => ?_⟩
  cases hi : bitDecode (α := JigsawPuzzleInstance) i with
  | none => simp [jigsawPuzzleDec, hi, verify]
  | some I =>
    simp only [jigsawPuzzleDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨G, hv⟩ := exists_valid hw hf
      refine ⟨bitEncode G, ?_, ?_⟩
      · simpa using length_certificate_le hi hv
      · simp [verify, hi, (checkRaw_iff hi (bitDecode_bitEncode G)).2 hv]
    · rintro ⟨g, -, hg⟩
      simp only [verify, Bool.and_eq_true] at hg
      obtain ⟨⟨-, hd⟩, hv⟩ := hg
      obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 hd
      exact ((checkRaw_iff hi hG).1 hv).sound

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
