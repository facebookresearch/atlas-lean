/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.JuosanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# JUOSAN belongs to NP

A certificate for an instance whose grid has `R` rows, `C` columns and `n` territories is a grid
of cell records and one record per territory. The record of cell `(r, c)` holds its mark (`true`
for a `−`-mark), the mark of the cell below it and the mark of the cell to its right. The record of
territory `k` holds `k`, its rows and its columns as bit masks, its cells as a bit grid, and two
slacks.

The check `check i C` asks that the grid is nonempty, with rows of equal length and territory
indices below `n`; that the cell grid has the shape of the grid; that each cell record agrees with
the marks of the cells below and to the right, and that no column has three consecutive `−`-marks
and no row three consecutive `|`-marks; that there are `n` territory records, whose indices are
below `n` and strictly increasing, hence `0, 1, …, n - 1`; and that each territory record gives
the cells of its territory as the product of its rows and its columns, each a nonempty interval
(`intervalB`), and, for a numbered territory, that each of its two mark counts plus a slack is its
number, with one slack `0`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  filling that satisfies the rules, and a well-formed instance with a filling that satisfies the
  rules passes the certificate of that filling, which has at most `144 (|x| + 1)³` bits on an
  encoding `x` (`length_certificateOf_le`).
* `checkRaw`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, finite-state scans, and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` for the sums; it is polynomial-time (`polyCheckRaw`),
  and `checkRaw_eq` relates it to `check`.
* `juosan_mem_NP`: JUOSAN belongs to NP.

The layout of the proof follows `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
The helpers copied or adapted from private declarations of other modules sit together in one
section, each credited at its statement.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Juosan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Heyawake (HeyawakeInstance rows cols roomOf WellFormed)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan blocks polyBlocks blocks_frame
  unframeBits unframeBits_encode polyPair polyAppend polyDelimit)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Certificates -/

/-- A cell of the certificate: the mark of the cell below, the mark of the cell to the right, and
the cell's own mark (`true` for a `−`-mark). -/
private abbrev Cell := Bool × Bool × Bool

/-- A territory of the certificate: its index `v`, its rows `TR` and columns `TC` as bit masks,
its cells `In` as a bit grid, and two slacks. -/
private abbrev Room := ℕ × List Bool × List Bool × List (List Bool) × ℕ × ℕ

/-- The certificate: a grid of cells and a list of territories. -/
private abbrev Certificate := List (List Cell) × List Room

/-! ### The check on raw bit strings -/

-- The mark of a raw cell `c`, the recorded mark below it, and the recorded mark to its right.
local notation "markR " c:max => List.headD (afterFrame (afterFrame c)) false
local notation "downR " c:max => List.headD (firstFrame c) false
local notation "rightR " c:max => List.headD (firstFrame (afterFrame c)) false

-- The index of a raw territory `r`.
local notation "idxR " r:max => decodeNat (firstFrame r)

/-- The raw cell of a sentinel: all three bits `true`. -/
private def sentR : List Bool := [true, true, false, true, true, false, true]

/-- Two lists of frames of equal length, read on `delimit c ++ delimit x ++ y`. -/
private def sameLenR (_ x y : List Bool) : Bool := all2 (fun _ _ _ => true) [] x y

/-- A cell `a` above a cell `b`: `a` records the mark of `b`, and the column has no three `−`-marks
in a row. -/
private def vertCellR (_ a b : List Bool) : Bool :=
  (downR a == markR b) && !(markR a && markR b && downR b)

/-- A row `x` above a row `y`, or `y` the empty sentinel. -/
private def vertRowR (_ x y : List Bool) : Bool := y.isEmpty || all2 vertCellR [] x y

/-- A cell `a` left of a cell `b`: `a` records the mark of `b`, and the row has no three `|`-marks
in a row. -/
private def horCellR (_ a b : List Bool) : Bool :=
  (rightR a == markR b) && !(!markR a && !markR b && !rightR b)

/-- A row of cells, each against its right neighbour (the last one against the sentinel). -/
private def horRowR (_ row : List Bool) : Bool :=
  all2 horCellR [] row (afterFrame row ++ delimit sentR)

/-- A territory `a` followed by `b`, against the raw clues `K`: the index of `a` is below the
number of clues, and either `b` is the empty sentinel or `b` is a territory whose index is above
the index of `a`. -/
private def indexR (K a b : List Bool) : Bool :=
  frameLt (firstFrame a) K && (b.isEmpty || decide (idxR a < idxR b))

/-- A grid entry against the index `v`: the bit `b` says whether the entry is `v`. -/
private def inCellR (v e b : List Bool) : Bool :=
  decide (decodeNat e = decodeNat v) == b.headD false

/-- A grid row against a row of the cell grid of the territory with index `v`. -/
private def inRowR (v row bits : List Bool) : Bool := all2 inCellR v row bits

/-- A bit `b` of the cell grid of a territory against its row bit `tr` and column bit `tc`. -/
private def prodCellR (tr b tc : List Bool) : Bool :=
  b.headD false == (tr.headD false && tc.headD false)

/-- A row of the cell grid of a territory against its row bit, given the column bits `TC`. -/
private def prodRowR (TC row tr : List Bool) : Bool := all2 prodCellR tr row TC

/-- One transition of the interval scan: the state records whether a `true` was seen, whether a
`false` followed it, and whether the bits so far form one block of `true`s. -/
private def ivStep (q : Bool × Bool × Bool) (b : Bool) : (Bool × Bool × Bool) × List Bool :=
  (if b then (if q.2.1 then (q.1, q.2.1, false) else (true, q.2.1, q.2.2))
    else (q.1, q.1, q.2.2), [])

/-- The answer of the interval scan. -/
private def ivFinish (q : Bool × Bool × Bool) : List Bool := [q.1 && q.2.2]

/-- The bits contain a `true`, and their `true`s form one block. -/
private def intervalB (bits : List Bool) : Bool :=
  (scan ivStep ivFinish (false, false, true) bits).headD false

/-- For each raw cell, the number `1` if its mark is `b` and `0` otherwise, as raw frames. -/
private def itemsR (b : Bool) : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun o => if o = some b then [true, true, false] else [false])

/-- `s` plus the number of cells of the bit grid `In` whose mark in the cell grid `M` is `b` is the
number `n`. -/
private def countR (b : Bool) (n s M In : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (normalizeNat n) ++ (delimit (normalizeNat s) ++ itemsR b (unframeBits M)))
    (true :: unframeBits (unframeBits In))

/-- A territory `r` with its clue `q`, read on `delimit (delimit G ++ M) ++ delimit q ++ r`. -/
private def roomR (c q r : List Bool) : Bool :=
  all2 inRowR (firstFrame r) (firstFrame c) (firstFrame (afterFrame (afterFrame (afterFrame r)))) &&
    all2 prodRowR (firstFrame (afterFrame (afterFrame r)))
      (firstFrame (afterFrame (afterFrame (afterFrame r)))) (firstFrame (afterFrame r)) &&
    intervalB (unframeBits (firstFrame (afterFrame r))) &&
    intervalB (unframeBits (firstFrame (afterFrame (afterFrame r)))) &&
    (!(firstFrame q).headD false ||
      (countR true (afterFrame q) (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame r)))))
          (afterFrame c) (firstFrame (afterFrame (afterFrame (afterFrame r)))) &&
        countR false (afterFrame q)
          (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame r)))))
          (afterFrame c) (firstFrame (afterFrame (afterFrame (afterFrame r)))) &&
        ((firstFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))).isEmpty ||
          (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))).isEmpty)))

/-- The check on a raw instance `x = delimit G ++ K` and a raw certificate `w = delimit M ++ R`. -/
private def checkRaw (x w : List Bool) : Bool :=
  -- the instance is a nonempty grid of equal rows whose entries index clues
  (!(firstFrame x).isEmpty && !(firstFrame (firstFrame x)).isEmpty &&
    allF (fun f row => sameLenR [] row f) (firstFrame (firstFrame x)) (firstFrame x) &&
    allF (fun K row => allF (fun K' e => frameLt e K') K row) (afterFrame x) (firstFrame x)) &&
  -- the cell grid has the shape of the grid, and its records and marks follow the rules
  (all2 (fun _ g m => sameLenR [] g m) [] (firstFrame x) (firstFrame w) &&
    all2 vertRowR [] (firstFrame w) (afterFrame (firstFrame w) ++ delimit []) &&
    allF horRowR [] (firstFrame w)) &&
  -- one territory per clue, with increasing indices below the number of clues, each checked
  (sameLenR [] (afterFrame x) (afterFrame w) &&
    all2 indexR (afterFrame x) (afterFrame w) (afterFrame (afterFrame w) ++ delimit []) &&
    all2 roomR (delimit (firstFrame x) ++ firstFrame w) (afterFrame x) (afterFrame w))

/-! ### The raw check is polynomial-time -/

private theorem polyCount (b : Bool) {N S M I : List Bool → List Bool} (hN : IsPolyTime N)
    (hS : IsPolyTime S) (hM : IsPolyTime M) (hI : IsPolyTime I) :
    IsPolyTime fun s => countR b (N s) (S s) (M s) (I s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have polyUnframe : IsPolyTime unframeBits := polyBlocks _ _ _
  exact (polyPair (polyPack (hN.comp hn) (polyPack (hS.comp hn)
    ((hM.comp polyUnframe).comp (polyBlocks _ _ _))))
    (polyAppend (polyConst [true]) ((hI.comp polyUnframe).comp polyUnframe))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyInterval {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun s => intervalB (g s) :=
  polyHead (hg.comp (polyScan ivStep ivFinish (false, false, true)))

/-- **The raw check is polynomial-time**, uniformly in polynomial-time maps that give its two
arguments. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have polyUnframe : IsPolyTime unframeBits := polyBlocks _ _ _
  -- the three arguments of a lockstep predicate, read on `delimit c ++ delimit x ++ y`
  have ha : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hb : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hT : IsPolyTime fun _ : List Bool => true := Cslib.Complexity.isPolyTime_const true
  have hSame : IsPolyTime fun s => sameLenR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 hT (polyConst []) ha hb
  have hSame' : IsPolyTime fun s =>
      (fun f row => sameLenR [] row f) (firstFrame s) (afterFrame s) :=
    polyAll2 hT (polyConst []) hA hF
  have hEntries : IsPolyTime fun s =>
      (fun K row => allF (fun K' e => frameLt e K') K row) (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun K' e => frameLt e K') (polyFrameLt hA hF) hF hA
  have hGM : IsPolyTime fun s => (fun _ g m => sameLenR [] g m) (firstFrame s)
      (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := polyAll2 hT (polyConst []) ha hb
  have hMark {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => markR (g s) := polyHead ((hg.comp hA).comp hA)
  have hDown {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => downR (g s) := polyHead (hg.comp hF)
  have hRight {g : List Bool → List Bool} (hg : IsPolyTime g) :
      IsPolyTime fun s => rightR (g s) := polyHead ((hg.comp hA).comp hF)
  have hVC : IsPolyTime fun s => vertCellR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine (· == ·) (hDown ha) (hMark hb))
      (polyNotB (combine Bool.and (combine Bool.and (hMark ha) (hMark hb)) (hDown hb)))
  have hVR : IsPolyTime fun s => vertRowR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (hb.comp polyIsEmpty) (polyAll2 hVC (polyConst []) ha hb)
  have hHC : IsPolyTime fun s => horCellR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine (· == ·) (hRight ha) (hMark hb))
      (polyNotB (combine Bool.and (combine Bool.and (polyNotB (hMark ha)) (polyNotB (hMark hb)))
        (polyNotB (hRight hb))))
  have hHR : IsPolyTime fun s => horRowR (firstFrame s) (afterFrame s) :=
    polyAll2 hHC (polyConst []) hA (polyAppend (hA.comp hA) (polyConst (delimit sentR)))
  have hIndex : IsPolyTime fun s => indexR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt (ha.comp hF) hF)
      (combine Bool.or (hb.comp polyIsEmpty) (polyNatLt (ha.comp hF) (hb.comp hF)))
  have hInCell : IsPolyTime fun s => inCellR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyNatEq ha hF) (polyHead hb)
  have hInRow : IsPolyTime fun s => inRowR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 hInCell hF ha hb
  have hProdCell : IsPolyTime fun s => prodCellR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (· == ·) (polyHead ha) (combine Bool.and (polyHead hF) (polyHead hb))
  have hProdRow : IsPolyTime fun s => prodRowR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyAll2 hProdCell hb ha hF
  -- the fields of a territory `r` and its clue `q`
  have hq := ha
  have hr := hb
  have hv := hr.comp hF
  have hTR := (hr.comp hA).comp hF
  have hTC := ((hr.comp hA).comp hA).comp hF
  have hIn := (((hr.comp hA).comp hA).comp hA).comp hF
  have hS₁ := ((((hr.comp hA).comp hA).comp hA).comp hA).comp hF
  have hS₂ := ((((hr.comp hA).comp hA).comp hA).comp hA).comp hA
  have hRoom : IsPolyTime fun s => roomR (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAll2 hInRow hv (hF.comp hF) hIn) (polyAll2 hProdRow hTC hIn hTR))
      (polyInterval (hTR.comp polyUnframe))) (polyInterval (hTC.comp polyUnframe)))
      (combine Bool.or (polyNotB (polyHead (hq.comp hF)))
        (combine Bool.and (combine Bool.and
          (polyCount true (hq.comp hA) hS₁ (hF.comp hA) hIn)
          (polyCount false (hq.comp hA) hS₂ (hF.comp hA) hIn))
          (combine Bool.or (hS₁.comp polyIsEmpty) (hS₂.comp polyIsEmpty))))
  -- the raw instance and certificate
  have hG := hX.comp hF
  have hK := hX.comp hA
  have hM := hW.comp hF
  have hR := hW.comp hA
  have h₁ := combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (hG.comp polyIsEmpty)) (polyNotB ((hG.comp hF).comp polyIsEmpty)))
    (polyAllF (P := fun f row => sameLenR [] row f) hSame' (hG.comp hF) hG))
    (polyAllF (P := fun K row => allF (fun K' e => frameLt e K') K row) hEntries hK hG)
  have h₂ := combine Bool.and (combine Bool.and
    (polyAll2 (P := fun _ g m => sameLenR [] g m) hGM (polyConst []) hG hM)
    (polyAll2 hVR (polyConst []) hM (polyAppend (hM.comp hA) (polyConst (delimit [])))))
    (polyAllF hHR (polyConst []) hM)
  have h₃ := combine Bool.and (combine Bool.and
    (polyAll2 (P := fun _ _ _ => true) hT (polyConst []) hK hR)
    (polyAll2 hIndex hK hR (polyAppend (hR.comp hA) (polyConst (delimit [])))))
    (polyAll2 hRoom (polyPack hG hM) hK hR)
  exact combine Bool.and (combine Bool.and h₁ h₂) h₃

/-! ### Helpers copied from other modules -/

-- Adapted from the private `bitDecode_list_iff` of `KAnonymityMemNP.lean` (with the private
-- `blocks_of_decode` of `PolynomialEncoding/FrameLoop.lean`).
private theorem bitDecode_list_iff {α : Type} [BitstringEncoding α] (x : List Bool) (l : List α) :
    bitDecode x = some l ↔ ∃ bs : List (List Bool),
      x = (bs.map delimit).flatten ∧ List.Forall₂ (fun b a => bitDecode b = some a) bs l := by
  constructor
  · intro h
    change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      List.mapM_eq_some_iff_forall₂.mp hm⟩
  · rintro ⟨bs, rfl, hf⟩
    change (undelimitBlocks _).bind (List.mapM bitDecode) = some l
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr hf

-- Copy of the private `unframeBits_frames` of `KAnonymityMemNP.lean`.
private theorem unframeBits_frames (zs : List (List Bool)) :
    unframeBits (zs.map delimit).flatten = zs.flatten := by
  induction zs with
  | nil => simp [unframeBits]
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold unframeBits at ih ⊢
    rw [blocks_frame, ih]
    simp

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- The verifier of a raw check `R`: both components decode, and `R` accepts them. -/
private def verifier (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := α) q.1).isSome && (bitDecode (α := β) q.2).isSome && R q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem isPolyTime_verifier {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {R : List Bool → List Bool → Bool} (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verifier α β R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hR hX hW))
    fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifier]

/-! ### Reading raw values -/

private theorem cell_fields {c : List Bool} {a : Cell} (h : bitDecode c = some a) :
    downR c = a.1 ∧ rightR c = a.2.1 ∧ markR c = a.2.2 := by
  obtain ⟨d, e, m⟩ := a
  obtain ⟨hd, hr⟩ := decode_pair_fields h
  obtain ⟨he, hm⟩ := decode_pair_fields hr
  simp [bool_eq_of_decode hd, bool_eq_of_decode he, bool_eq_of_decode hm]

private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode x = some l) : x.isEmpty = l.isEmpty := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x l).1 h
  cases hf with
  | nil => rfl
  | cons _ _ => simp [Cslib.Complexity.Karp.SSVerify.delimit_ne_nil]

private theorem decode_firstFrame_list {α : Type} [BitstringEncoding α] {x : List Bool}
    {l : List (List α)} (h : bitDecode x = some l) :
    bitDecode (firstFrame x) = some (l.headD []) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x l).1 h
  cases hf with
  | nil => rfl
  | cons hb _ => simpa using hb

-- The frames after the first frame of a raw list, with one more frame at the end.
private theorem decode_shift {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (h : bitDecode x = some l) (s : α) :
    bitDecode (afterFrame x ++ delimit (bitEncode s)) = some (l.tail ++ [s]) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x l).1 h
  refine (bitDecode_list_iff _ _).2 ⟨bs.tail ++ [bitEncode s], ?_, ?_⟩
  · cases bs <;> simp [afterFrame_delimit]
  · refine List.rel_append ?_ (List.Forall₂.cons (bitDecode_bitEncode s) List.Forall₂.nil)
    cases hf with
    | nil => exact List.Forall₂.nil
    | cons _ h' => exact h'

private theorem sameLenR_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y : List Bool} {as : List α} {bs : List β} (hx : bitDecode x = some as)
    (hy : bitDecode y = some bs) (c : List Bool) :
    sameLenR c x y = decide (as.length = bs.length) := by
  obtain ⟨xs, rfl, hfx⟩ := (bitDecode_list_iff x as).1 hx
  obtain ⟨ys, rfl, hfy⟩ := (bitDecode_list_iff y bs).1 hy
  rw [sameLenR, all2_frames, hfx.length_eq, hfy.length_eq]
  simp

private theorem eq_bitEncode_bools {x : List Bool} {l : List Bool} (h : bitDecode x = some l) :
    x = bitEncode l := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x l).1 h
  clear h
  change _ = ((l.map bitEncode).map delimit).flatten
  congr 2
  induction hf with
  | nil => rfl
  | cons hb _ ih => rw [bool_eq_of_decode hb, ih]; rfl

private theorem eq_bitEncode_grid {x : List Bool} {l : List (List Bool)}
    (h : bitDecode x = some l) : x = bitEncode l := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x l).1 h
  clear h
  change _ = ((l.map bitEncode).map delimit).flatten
  congr 2
  induction hf with
  | nil => rfl
  | cons hb _ ih => rw [eq_bitEncode_bools hb, ih]; rfl

private theorem eq_bitEncode_cell {x : List Bool} {a : Cell} (h : bitDecode x = some a) :
    x = bitEncode a := by
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨q, t, rfl, hq, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  rw [bool_eq_of_decode hp, bool_eq_of_decode hq, bool_eq_of_decode ht]
  rfl

private theorem eq_bitEncode_cells {x : List Bool} {l : List (List Cell)}
    (h : bitDecode x = some l) : x = bitEncode l := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff x l).1 h
  clear h
  change _ = ((l.map bitEncode).map delimit).flatten
  congr 2
  induction hf with
  | nil => rfl
  | cons hb _ ih =>
    rw [ih]
    obtain ⟨cs, rfl, hc⟩ := (bitDecode_list_iff _ _).1 hb
    congr 1
    change _ = (((_ : List Cell).map bitEncode).map delimit).flatten
    congr 2
    clear hb ih
    induction hc with
    | nil => rfl
    | cons hx _ ih' => rw [eq_bitEncode_cell hx, ih']; rfl

private theorem bitEncode_flatten {α : Type} [BitstringEncoding α] (L : List (List α)) :
    (L.map bitEncode).flatten = bitEncode L.flatten := by
  change (L.map fun l => ((l.map bitEncode).map delimit).flatten).flatten =
    ((L.flatten.map bitEncode).map delimit).flatten
  simp [List.map_flatten, List.flatten_flatten, Function.comp_def]

/-! ### The check on decoded values -/

/-- A cell `a` above a cell `b`. -/
private def vOk (a b : Cell) : Bool := (a.1 == b.2.2) && !(a.2.2 && b.2.2 && b.1)

/-- A cell `a` left of a cell `b`. -/
private def hOk (a b : Cell) : Bool := (a.2.1 == b.2.2) && !(!a.2.2 && !b.2.2 && !b.2.1)

/-- The sentinel cell. -/
private def sent : Cell := (true, true, true)

/-- The number of cells of the bit grid `In` whose mark in the cell grid `M` is `b`, read on the
flattened grids. -/
private def tally (b : Bool) (M : List (List Cell)) (In : List (List Bool)) : ℕ :=
  (Cslib.Complexity.Karp.SSVerify.pick (M.flatten.map fun c => if c.2.2 = b then 1 else 0)
    In.flatten).sum

/-- The check of a territory `r` with clue `q`, against the grid `G` and the cell grid `M`. -/
private def roomOk (G : List (List ℕ)) (M : List (List Cell)) (q : Bool × ℕ) (r : Room) : Bool :=
  (decide (G.length = r.2.2.2.1.length) && (G.zip r.2.2.2.1).all fun p =>
      decide (p.1.length = p.2.length) && (p.1.zip p.2).all fun e => decide (e.1 = r.1) == e.2) &&
    (decide (r.2.2.2.1.length = r.2.1.length) && (r.2.2.2.1.zip r.2.1).all fun p =>
      decide (p.1.length = r.2.2.1.length) && (p.1.zip r.2.2.1).all fun e => e.1 == (p.2 && e.2)) &&
    intervalB r.2.1 && intervalB r.2.2.1 &&
    (!q.1 || (decide (r.2.2.2.2.1 + tally true M r.2.2.2.1 = q.2) &&
      decide (r.2.2.2.2.2 + tally false M r.2.2.2.1 = q.2) &&
      (decide (r.2.2.2.2.1 = 0) || decide (r.2.2.2.2.2 = 0))))

/-- The check of a certificate against a decoded instance. -/
private def check (i : HeyawakeInstance) (C : Certificate) : Bool :=
  (!i.1.isEmpty && !(i.1.headD []).isEmpty &&
    i.1.all (fun row => decide (row.length = (i.1.headD []).length)) &&
    i.1.all (fun row => row.all fun e => decide (e < i.2.length))) &&
  ((decide (i.1.length = C.1.length) &&
      (i.1.zip C.1).all fun p => decide (p.1.length = p.2.length)) &&
    (decide (C.1.length = (C.1.tail ++ [[]]).length) &&
      (C.1.zip (C.1.tail ++ [[]])).all fun p =>
        p.2.isEmpty ||
          (decide (p.1.length = p.2.length) && (p.1.zip p.2).all fun e => vOk e.1 e.2)) &&
    C.1.all fun row => decide (row.length = (row.tail ++ [sent]).length) &&
      (row.zip (row.tail ++ [sent])).all fun e => hOk e.1 e.2) &&
  (decide (i.2.length = C.2.length) &&
    (decide (C.2 ≠ []) && (C.2.all (fun r => decide (r.1 < i.2.length)) &&
      (C.2.zip C.2.tail).all fun p => decide (p.1.1 < p.2.1))) &&
    (decide (i.2.length = C.2.length) && (i.2.zip C.2).all fun p => roomOk i.1 C.1 p.1 p.2))

/-! ### The raw check reads the decoded values -/

private theorem itemsR_frames (b : Bool) (cs : List Cell) :
    itemsR b ((cs.map bitEncode).map delimit).flatten =
      (cs.map fun c => delimit (encodeNat (if c.2.2 = b then 1 else 0))).flatten := by
  induction cs with
  | nil => simp [itemsR]
  | cons c cs ih =>
    obtain ⟨d, e, m⟩ := c
    simp only [List.map_cons, List.flatten_cons]
    unfold itemsR at ih ⊢
    rw [blocks_frame, ih]
    have hl : (bitEncode ((d, e, m) : Cell)).getLast? = some m := by
      change (delimit [d] ++ (delimit [e] ++ [m])).getLast? = some m
      simp
    rw [hl]
    cases m <;> cases b <;> simp <;> rfl

private theorem countR_eq (b : Bool) {n s M In : List Bool} {nv sv : ℕ} {Mv : List (List Cell)}
    {Iv : List (List Bool)} (hn : bitDecode n = some nv) (hs : bitDecode s = some sv)
    (hM : bitDecode M = some Mv) (hI : bitDecode In = some Iv) :
    countR b n s M In = decide (sv + tally b Mv Iv = nv) := by
  rw [eq_bitEncode_cells hM, eq_bitEncode_grid hI]
  have hu (L : List (List Bool)) : unframeBits (bitEncode L) = (L.map bitEncode).flatten := by
    change unframeBits (((L.map bitEncode).map delimit).flatten) = _
    exact unframeBits_frames _
  have hu' (L : List (List Cell)) : unframeBits (bitEncode L) = (L.map bitEncode).flatten := by
    change unframeBits (((L.map bitEncode).map delimit).flatten) = _
    exact unframeBits_frames _
  have hinst : delimit (normalizeNat n) ++ (delimit (normalizeNat s) ++
      itemsR b (unframeBits (bitEncode Mv))) =
      Cslib.Complexity.Karp.encodeSS
        (sv :: Mv.flatten.map fun c => if c.2.2 = b then 1 else 0) nv := by
    rw [hu', bitEncode_flatten]
    change _ = _ ++ _
    rw [show bitEncode Mv.flatten = ((Mv.flatten.map bitEncode).map delimit).flatten from rfl,
      itemsR_frames, normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode,
      (Option.some.inj hn : decodeNat _ = _), (Option.some.inj hs : decodeNat _ = _)]
    simp [List.flatMap, Function.comp_def]
  rw [countR, hinst, hu, bitEncode_flatten, unframeBits_encode, Bool.eq_iff_iff,
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode, Cslib.Complexity.Karp.SSVerify.sum_pick_cons,
    decide_eq_true_iff, tally]
  simp only [List.headD_cons, List.tail_cons, ↓reduceIte]

private theorem roomR_eq {G M q r : List Bool} {Gv : List (List ℕ)} {Mv : List (List Cell)}
    {qv : Bool × ℕ} {rv : Room} (hG : bitDecode G = some Gv) (hM : bitDecode M = some Mv)
    (hq : bitDecode q = some qv) (hr : bitDecode r = some rv) :
    roomR (delimit G ++ M) q r = roomOk Gv Mv qv rv := by
  obtain ⟨v, TR, TC, In, s₁, s₂⟩ := rv
  obtain ⟨hv, hr₁⟩ := decode_pair_fields hr
  obtain ⟨hTR, hr₂⟩ := decode_pair_fields hr₁
  obtain ⟨hTC, hr₃⟩ := decode_pair_fields hr₂
  obtain ⟨hIn, hr₄⟩ := decode_pair_fields hr₃
  obtain ⟨hs₁, hs₂⟩ := decode_pair_fields hr₄
  obtain ⟨b, nv⟩ := qv
  obtain ⟨hb, hn⟩ := decode_pair_fields hq
  simp only [roomR, firstFrame_delimit, afterFrame_delimit, roomOk]
  rw [all2_decode (Q := fun g row => decide (g.length = row.length) &&
      (g.zip row).all fun e => decide (e.1 = v) == e.2) hG hIn
      (fun x y g row hx hy => by
        rw [inRowR, all2_decode (Q := fun e bit => decide (e = v) == bit) hx hy
          (fun e t ev bv he ht => by
            rw [inCellR, (Option.some.inj he : decodeNat _ = _),
              (Option.some.inj hv : decodeNat _ = _), bool_eq_of_decode ht]
            rfl)]),
    all2_decode (Q := fun row tr => decide (row.length = TC.length) &&
      (row.zip TC).all fun e => e.1 == (tr && e.2)) hIn hTR
      (fun x y row tr hx hy => by
        rw [prodRowR, all2_decode (Q := fun bit tc => bit == (tr && tc)) hx hTC
          (fun e t bv tv he ht => by
            rw [prodCellR, bool_eq_of_decode he, bool_eq_of_decode ht, bool_eq_of_decode hy]
            rfl)]),
    eq_bitEncode_bools hTR, eq_bitEncode_bools hTC, unframeBits_encode, unframeBits_encode,
    bool_eq_of_decode hb, countR_eq true hn hs₁ hM hIn,
    countR_eq false hn hs₂ hM hIn]
  have e₁ : (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))).isEmpty =
      decide (s₁ = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← (Option.some.inj hs₁ : decodeNat _ = _),
      decodeNat_eq_zero_iff,
      List.isEmpty_iff]
  have e₂ : (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame r))))).isEmpty =
      decide (s₂ = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← (Option.some.inj hs₂ : decodeNat _ = _),
      decodeNat_eq_zero_iff,
      List.isEmpty_iff]
  rw [e₁, e₂]
  rfl

private theorem index_all {K : List Bool} {Kv : List (Bool × ℕ)} (hK : bitDecode K = some Kv)
    {bs : List (List Bool)} {Rs : List Room}
    (hf : List.Forall₂ (fun b a => bitDecode b = some a) bs Rs) :
    ((bs.zip (bs.tail ++ [[]])).all fun p => indexR K p.1 p.2) =
      (Rs.all (fun r => decide (r.1 < Kv.length)) &&
        (Rs.zip Rs.tail).all fun p => decide (p.1.1 < p.2.1)) := by
  induction hf with
  | nil => rfl
  | @cons b a bs' Rs' hb hf' ih =>
    have hv : decodeNat (firstFrame b) = a.1 := Option.some.inj (decode_pair_fields hb).1
    have hlt : frameLt (firstFrame b) K = decide (a.1 < Kv.length) := by
      rw [frameLt_decode hK, hv]
    cases hf' with
    | nil => simp [indexR, hlt]
    | @cons b' a' bs'' Rs'' hb' hf'' =>
      have hne : b'.isEmpty = false := by
        obtain ⟨p, r, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb'
        simp [Cslib.Complexity.Karp.SSVerify.delimit_ne_nil]
      simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons] at ih ⊢
      rw [ih, indexR, hlt, hne, Bool.false_or, hv,
        (Option.some.inj (decode_pair_fields hb').1 : decodeNat _ = _)]
      ac_rfl

private theorem index_eq {K R : List Bool} {Kv : List (Bool × ℕ)} {Rs : List Room}
    (hK : bitDecode K = some Kv) (h : bitDecode R = some Rs) :
    all2 indexR K R (afterFrame R ++ delimit []) =
      (decide (Rs ≠ []) && (Rs.all (fun r => decide (r.1 < Kv.length)) &&
        (Rs.zip Rs.tail).all fun p => decide (p.1.1 < p.2.1))) := by
  obtain ⟨bs, rfl, hf⟩ := (bitDecode_list_iff R Rs).1 h
  have ha : afterFrame (bs.map delimit).flatten ++ delimit [] =
      ((bs.tail ++ [[]]).map delimit).flatten := by
    cases bs <;> simp
  rw [ha, all2_frames, index_all hK hf]
  congr 1
  have hl := hf.length_eq
  clear h ha hf
  cases bs with
  | nil => cases Rs <;> simp_all
  | cons b bs => cases Rs <;> simp_all

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : HeyawakeInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨G, K⟩ := i
  obtain ⟨M, Rs⟩ := C
  obtain ⟨hG, hK⟩ := decode_pair_fields hx
  obtain ⟨hM, hR⟩ := decode_pair_fields hw
  have hM' : bitDecode (afterFrame (firstFrame w) ++ delimit []) = some (M.tail ++ [[]]) :=
    decode_shift hM ([] : List Cell)
  have hsent : sentR = bitEncode sent := rfl
  simp only [checkRaw, check]
  rw [isEmpty_of_decode hG, isEmpty_of_decode (decode_firstFrame_list hG),
    allF_decode (Q := fun row => decide (row.length = (G.headD []).length)) hG
      (fun b row hb => sameLenR_eq hb (decode_firstFrame_list hG) []),
    allF_decode (Q := fun row => row.all fun e => decide (e < K.length)) hG
      (fun b row hb => allF_decode hb (fun e ev he => by
        rw [frameLt_decode hK, (Option.some.inj he : decodeNat _ = _)])),
    all2_decode (P := fun _ g m => sameLenR [] g m) (Q := fun g m => decide (g.length = m.length))
      hG hM
      (fun g m gv mv hg hm => sameLenR_eq hg hm []),
    all2_decode (Q := fun a b => b.isEmpty || (decide (a.length = b.length) &&
      (a.zip b).all fun e => vOk e.1 e.2)) hM hM'
      (fun x y a b hx' hy' => by
        rw [vertRowR, isEmpty_of_decode hy', all2_decode (Q := vOk) hx' hy'
          (fun c d cv dv hc hd => by
            obtain ⟨hc₁, -, hc₃⟩ := cell_fields hc
            obtain ⟨hd₁, -, hd₃⟩ := cell_fields hd
            rw [vertCellR, hc₁, hc₃, hd₁, hd₃]
            rfl)]),
    allF_decode (Q := fun row => decide (row.length = (row.tail ++ [sent]).length) &&
      (row.zip (row.tail ++ [sent])).all fun e => hOk e.1 e.2) hM
      (fun x row hx' => by
        rw [horRowR, hsent, all2_decode (Q := hOk) hx' (decode_shift hx' sent)
          (fun c d cv dv hc hd => by
            obtain ⟨-, hc₂, hc₃⟩ := cell_fields hc
            obtain ⟨-, hd₂, hd₃⟩ := cell_fields hd
            rw [horCellR, hc₂, hc₃, hd₂, hd₃]
            rfl)]),
    sameLenR_eq hK hR [],
    index_eq hK hR,
    all2_decode (Q := fun q r => roomOk G M q r) hK hR
      (fun q r qv rv hq hr => roomR_eq hG hM hq hr)]

/-! ### The interval scan -/

/-- Every bit is `false`. -/
private def AllFalse (l : List Bool) : Prop := ∀ j, l.getD j false = false

/-- Once a bit is `false`, every later bit is `false`. -/
private def FalseStays (l : List Bool) : Prop :=
  ∀ i k, i ≤ k → l.getD i false = false → l.getD k false = false

/-- Every bit between two `true` bits is `true`. -/
private def Convex (l : List Bool) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → l.getD i false = true → l.getD k false = true → l.getD j false = true

private theorem scan_iv_dead (s c : Bool) (l : List Bool) :
    (scan ivStep ivFinish (s, c, false) l).headD false = false := by
  induction l generalizing s c with
  | nil => simp [scan, ivFinish]
  | cons b l ih =>
    obtain ⟨x, y, hxy⟩ : ∃ x y, (ivStep (s, c, false) b).1 = (x, y, false) := by
      cases b <;> cases c <;> exact ⟨_, _, rfl⟩
    change (scan ivStep ivFinish (ivStep (s, c, false) b).1 l).headD false = false
    rw [hxy]
    exact ih x y

private theorem accept_after (l : List Bool) :
    (scan ivStep ivFinish (true, true, true) l).headD false = true ↔ AllFalse l := by
  induction l with
  | nil => simp [scan, ivFinish, AllFalse]
  | cons b l ih =>
    cases b with
    | true =>
      change (scan ivStep ivFinish (true, true, false) l).headD false = true ↔ _
      rw [scan_iv_dead]
      exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd (h 0) (by simp)⟩
    | false =>
      change (scan ivStep ivFinish (true, true, true) l).headD false = true ↔ _
      rw [ih]
      constructor
      · intro h j
        cases j with
        | zero => rfl
        | succ j => simpa using h j
      · intro h j
        simpa using h (j + 1)

private theorem accept_inside (l : List Bool) :
    (scan ivStep ivFinish (true, false, true) l).headD false = true ↔ FalseStays l := by
  induction l with
  | nil => simp [scan, ivFinish, FalseStays]
  | cons b l ih =>
    cases b with
    | true =>
      change (scan ivStep ivFinish (true, false, true) l).headD false = true ↔ _
      rw [ih]
      constructor
      · intro h i k hik hi
        cases i with
        | zero => simp at hi
        | succ i =>
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa using h i k (by omega) (by simpa using hi)
      · intro h i k hik hi
        simpa using h (i + 1) (k + 1) (by omega) (by simpa using hi)
    | false =>
      change (scan ivStep ivFinish (true, true, true) l).headD false = true ↔ _
      rw [accept_after]
      constructor
      · intro h i k _ _
        cases k with
        | zero => rfl
        | succ k => simpa using h k
      · intro h j
        simpa using h 0 (j + 1) (by omega) rfl

private theorem intervalB_iff (l : List Bool) :
    intervalB l = true ↔ (∃ j, l.getD j false = true) ∧ Convex l := by
  unfold intervalB
  induction l with
  | nil => simp [scan, ivFinish]
  | cons b l ih =>
    cases b with
    | false =>
      change (scan ivStep ivFinish (false, false, true) l).headD false = true ↔ _
      refine ih.trans ?_
      constructor
      · rintro ⟨⟨j, hj⟩, hc⟩
        refine ⟨⟨j + 1, by simpa using hj⟩, fun i j' k hij hjk hi hk => ?_⟩
        cases i with
        | zero => simp at hi
        | succ i =>
          obtain ⟨j', rfl⟩ : ∃ j'', j' = j'' + 1 := ⟨j' - 1, by omega⟩
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simpa using hc i j' k (by omega) (by omega) (by simpa using hi) (by simpa using hk)
      · rintro ⟨⟨j, hj⟩, hc⟩
        cases j with
        | zero => simp at hj
        | succ j =>
          exact ⟨⟨j, by simpa using hj⟩, fun i j' k hij hjk hi hk => by
            simpa using hc (i + 1) (j' + 1) (k + 1) (by omega) (by omega) (by simpa using hi)
              (by simpa using hk)⟩
    | true =>
      change (scan ivStep ivFinish (true, false, true) l).headD false = true ↔ _
      rw [accept_inside]
      constructor
      · intro h
        refine ⟨⟨0, rfl⟩, fun i j k hij hjk hi hk => ?_⟩
        cases j with
        | zero => rfl
        | succ j =>
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          by_contra hj
          have := h j k (by omega) (by simpa using hj)
          simp_all
      · rintro ⟨-, hc⟩ i k hik hi
        by_contra hk
        have := hc 0 (i + 1) (k + 1) (by omega) (by omega) rfl (by simpa using hk)
        simp_all

/-! ### Counting marks -/

private theorem pick_sum_append (l₂ : List ℕ) (w₂ : List Bool) : ∀ (l₁ : List ℕ) (w₁ : List Bool),
    l₁.length = w₁.length →
    (Cslib.Complexity.Karp.SSVerify.pick (l₁ ++ l₂) (w₁ ++ w₂)).sum =
      (Cslib.Complexity.Karp.SSVerify.pick l₁ w₁).sum +
        (Cslib.Complexity.Karp.SSVerify.pick l₂ w₂).sum
  | [], [], _ => by simp [Cslib.Complexity.Karp.SSVerify.pick]
  | a :: l₁, x :: w₁, h => by
    rw [List.cons_append, List.cons_append, Cslib.Complexity.Karp.SSVerify.sum_pick_cons,
      Cslib.Complexity.Karp.SSVerify.sum_pick_cons, List.headD_cons, List.headD_cons,
      List.tail_cons, List.tail_cons, pick_sum_append l₂ w₂ l₁ w₁ (by simpa using h),
      Nat.add_assoc]

private theorem pick_row_sum (b : Bool) : ∀ (row : List Cell) (bits : List Bool),
    row.length = bits.length →
    (Cslib.Complexity.Karp.SSVerify.pick (row.map fun c => if c.2.2 = b then 1 else 0)
      bits).sum = ∑ c ∈ Finset.range row.length,
        if bits.getD c false = true ∧ (row.getD c sent).2.2 = b then 1 else 0
  | [], [], _ => rfl
  | a :: row, x :: bits, h => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← pick_row_sum b row bits (by simpa using h)]
    cases x <;> by_cases ha : a.2.2 = b <;>
      simp [Cslib.Complexity.Karp.SSVerify.pick, ha, Nat.add_comm]

private theorem tally_eq (b : Bool) : ∀ (M : List (List Cell)) (In : List (List Bool)) (C : ℕ),
    In.length = M.length → (∀ r < M.length, (M.getD r []).length = C ∧ (In.getD r []).length = C) →
    tally b M In = ∑ r ∈ Finset.range M.length, ∑ c ∈ Finset.range C,
      if (In.getD r []).getD c false = true ∧ ((M.getD r []).getD c sent).2.2 = b then 1 else 0
  | [], [], _, _, _ => rfl
  | row :: M, irow :: In, C, hl, hr => by
    have h0 := hr 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have ih := tally_eq b M In C (by simpa using hl) fun r h => by
      simpa using hr (r + 1) (by simpa using h)
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← ih, tally, tally, List.flatten_cons, List.flatten_cons, List.map_append,
      pick_sum_append _ _ _ _ (by rw [List.length_map, h0.1, h0.2]),
      pick_row_sum b row irow (by rw [h0.1, h0.2]), h0.1, Nat.add_comm]

/-! ### Soundness -/

private theorem zip_forall_iff {X Y : Type} {as : List X} {bs : List Y} (hl : as.length = bs.length)
    (P : X → Y → Prop) (dx : X) (dy : Y) :
    (∀ p ∈ as.zip bs, P p.1 p.2) ↔ ∀ j < as.length, P (as.getD j dx) (bs.getD j dy) := by
  constructor
  · intro h j hj
    have hj' : j < bs.length := hl ▸ hj
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
    have hm : (as[j], bs[j]) ∈ as.zip bs := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [hl, hj'], by simp⟩
    exact h _ hm
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    have hja : j < as.length := by simp at hj; omega
    have hjb : j < bs.length := hl ▸ hja
    have := h j hja
    rw [List.getD_eq_getElem _ _ hja, List.getD_eq_getElem _ _ hjb] at this
    simpa using this

private theorem getD_tail_append {X : Type} {l : List X} {j : ℕ} (hj : j + 1 < l.length) (s d : X) :
    (l.tail ++ [s]).getD j d = l.getD (j + 1) d := by
  cases l with
  | nil => simp at hj
  | cons a l => simpa using List.getD_append l [s] d j (by simpa using hj)

/-- The facts a passing territory check gives, on a nonempty grid `G` whose rows have `C`
cells. -/
private theorem roomOk_sound {G : List (List ℕ)} {M : List (List Cell)} {q : Bool × ℕ} {r : Room}
    {C : ℕ} (hR : 0 < G.length) (hC : ∀ row ∈ G, row.length = C) (h : roomOk G M q r = true) :
    (∀ a < G.length, ∀ c < C,
      (r.2.2.2.1.getD a []).getD c false = decide ((G.getD a []).getD c 0 = r.1)) ∧
    (∀ a < G.length, ∀ c < C, (r.2.2.2.1.getD a []).getD c false =
      (r.2.1.getD a false && r.2.2.1.getD c false)) ∧
    r.2.2.2.1.length = G.length ∧ (∀ a < G.length, (r.2.2.2.1.getD a []).length = C) ∧
    r.2.1.length = G.length ∧ r.2.2.1.length = C ∧
    intervalB r.2.1 = true ∧ intervalB r.2.2.1 = true ∧
    (q.1 = true → q.2 = max (tally true M r.2.2.2.1) (tally false M r.2.2.2.1)) := by
  obtain ⟨v, TR, TC, In, s₁, s₂⟩ := r
  obtain ⟨b, n⟩ := q
  simp only [roomOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hGI, hI⟩, hIT, hP⟩, hTR⟩, hTC⟩, hcount⟩ := h
  have hI' := (zip_forall_iff hGI (fun g row => g.length = row.length ∧
    ∀ e ∈ g.zip row, decide (e.1 = v) = e.2) [] []).1 hI
  have hP' := (zip_forall_iff hIT (fun row tr => row.length = TC.length ∧
    ∀ e ∈ row.zip TC, e.1 = (tr && e.2)) [] false).1 hP
  have hrowI : ∀ a < G.length, (In.getD a []).length = C := by
    intro a ha
    rw [← (hI' a ha).1, hC _ (by rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha)]
  refine ⟨fun a ha c hc => ?_, fun a ha c hc => ?_, hGI.symm, hrowI, by dsimp only; omega,
    by dsimp only; rw [← (hP' 0 (by omega)).1, hrowI 0 hR], hTR, hTC, fun hb => ?_⟩
  · have hrow := (hI' a ha).1
    have hlen : ((G.getD a []).length = C) :=
      hC _ (by rw [List.getD_eq_getElem _ _ ha]; exact List.getElem_mem ha)
    have := (zip_forall_iff hrow (fun e bit => decide (e = v) = bit) 0 false).1 (hI' a ha).2 c
      (by omega)
    simpa [eq_comm] using this.symm
  · have hrow := (hP' a (by omega)).1
    have := (zip_forall_iff hrow (fun bit tc => bit = (TR.getD a false && tc)) false false).1
      (hP' a (by omega)).2 c (by rw [hrowI a ha]; exact hc)
    simpa using this
  · subst hb
    dsimp only
    rcases hcount with h | ⟨⟨h₁, h₂⟩, h₃⟩
    · simp at h
    · rcases h₃ with h₃ | h₃ <;> omega

/-- The filling read from a cell grid. -/
private def fillOf (M : List (List Cell)) (r c : ℕ) : Bool := ((M.getD r []).getD c sent).2.2

private theorem getD_mem {X : Type} {l : List X} {j : ℕ} (hj : j < l.length) (d : X) :
    l.getD j d ∈ l :=
  List.mem_iff_getElem.2 ⟨j, hj, (List.getD_eq_getElem l d hj).symm⟩

private theorem lt_of_getD_true {l : List Bool} {j : ℕ} (h : l.getD j false = true) :
    j < l.length :=
  Nat.lt_of_not_le fun hj => absurd (List.getD_eq_default l false hj ▸ h) Bool.false_ne_true

/-- Indices that increase strictly along a list of territories and stay below its length are
`0, 1, …`. -/
private theorem chain_index {Rs : List Room} (hlt : ∀ r ∈ Rs, r.1 < Rs.length)
    (hch : ∀ p ∈ Rs.zip Rs.tail, p.1.1 < p.2.1) :
    ∀ k < Rs.length, (Rs.getD k (0, [], [], [], 0, 0)).1 = k := by
  have step : ∀ j (hj : j + 1 < Rs.length), Rs[j].1 < Rs[j + 1].1 := fun j hj =>
    hch (Rs[j], Rs[j + 1]) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
  have low : ∀ j (hj : j < Rs.length), j ≤ Rs[j].1 := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih => intro hj; have := step j hj; have := ih (by omega); omega
  have up : ∀ d j (hj : j + d < Rs.length), Rs[j].1 + d ≤ Rs[j + d].1 := by
    intro d
    induction d with
    | zero => intro j _; exact le_refl _
    | succ d ih =>
      intro j hj
      have h₁ := step (j + d) hj
      have h₂ := ih j (by omega)
      change Rs[j].1 + (d + 1) ≤ Rs[j + d + 1].1
      omega
  intro k hk
  rw [List.getD_eq_getElem _ _ hk]
  have h₁ := low k hk
  have h₂ := up (Rs.length - 1 - k) k (by omega)
  have h₃ := hlt _ (List.getElem_mem (show k + (Rs.length - 1 - k) < Rs.length by omega))
  omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a filling that
satisfies the rules. -/
private theorem check_sound {i : HeyawakeInstance} {C : Certificate} (h : check i C = true) :
    WellFormed i ∧ JuosanFeasible i := by
  obtain ⟨G, K⟩ := i
  obtain ⟨M, Rs⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hG0, hC0⟩, hrow⟩, hent⟩, ⟨⟨hGM, hGMz⟩, hV, hVz⟩, hH⟩,
    ⟨hKR, -, hlt, hch⟩, -, hrooms⟩ := h
  have hR : 0 < G.length := by
    cases G with
    | nil => simp at hG0
    | cons _ _ => simp
  have hCpos : 0 < (G.headD []).length := by
    cases hg : G.headD [] with
    | nil => rw [hg] at hC0; simp at hC0
    | cons _ _ => simp
  have hMrow : ∀ a < G.length, (M.getD a []).length = (G.headD []).length := by
    intro a ha
    have := (zip_forall_iff hGM (fun g m => g.length = m.length) [] []).1 hGMz a ha
    rw [← this]
    exact hrow _ (getD_mem ha [])
  have hvert : ∀ a, a + 1 < G.length → ∀ c < (G.headD []).length,
      vOk ((M.getD a []).getD c sent) ((M.getD (a + 1) []).getD c sent) = true := by
    intro a ha c hc
    have haM : a + 1 < M.length := by rw [← hGM]; exact ha
    have hz := (zip_forall_iff hV (fun x y => y.isEmpty = true ∨
      (x.length = y.length ∧ ∀ e ∈ x.zip y, vOk e.1 e.2 = true)) [] []).1 hVz a (by omega)
    rw [getD_tail_append haM] at hz
    rcases hz with hz | ⟨hl, hz⟩
    · have h1 := hMrow (a + 1) ha
      rw [List.isEmpty_iff.1 hz, List.length_nil] at h1
      omega
    · have ha' : a < G.length := by omega
      exact (zip_forall_iff hl (fun x y => vOk x y = true) sent sent).1 hz c
        (by rw [hMrow a ha']; exact hc)
  have hhor : ∀ a < G.length, ∀ c, c + 1 < (G.headD []).length →
      hOk ((M.getD a []).getD c sent) ((M.getD a []).getD (c + 1) sent) = true := by
    intro a ha c hc
    obtain ⟨hl, hz⟩ := hH _ (getD_mem (by rw [← hGM]; exact ha) [])
    have := (zip_forall_iff hl (fun x y => hOk x y = true) sent sent).1 hz c
      (by rw [hMrow a ha]; omega)
    rwa [getD_tail_append (by rw [hMrow a ha]; omega)] at this
  have hidx := chain_index (fun r hr => hKR ▸ hlt r hr) hch
  have hroom : ∀ k < K.length,
      roomOk G M (K.getD k (false, 0)) (Rs.getD k (0, [], [], [], 0, 0)) = true :=
    fun k hk => (zip_forall_iff hKR (fun q r => roomOk G M q r = true) (false, 0)
      (0, [], [], [], 0, 0)).1 hrooms k hk
  have hiff : ∀ k < K.length, ∀ a < G.length, ∀ c < (G.headD []).length,
      ((G.getD a []).getD c 0 = k ↔ ((Rs.getD k (0, [], [], [], 0, 0)).2.1.getD a false = true ∧
        (Rs.getD k (0, [], [], [], 0, 0)).2.2.1.getD c false = true)) := by
    intro k hk a ha c hc
    obtain ⟨hI, hP, -⟩ := roomOk_sound hR hrow (hroom k hk)
    have e := (hI a ha c hc).symm.trans (hP a ha c hc)
    rw [hidx k (by omega)] at e
    rw [← Bool.and_eq_true, ← e, decide_eq_true_iff]
  refine ⟨⟨hR, hCpos, hrow, hent, fun k hk => ?_, ?_⟩, fillOf M, fun k hk hnum => ?_,
    fun r c hr hc => ?_, fun r c hr hc => ?_⟩
  · -- every territory has a cell
    obtain ⟨-, -, -, -, hTRl, hTCl, hTR, hTC, -⟩ := roomOk_sound hR hrow (hroom k hk)
    obtain ⟨⟨a, ha⟩, -⟩ := (intervalB_iff _).1 hTR
    obtain ⟨⟨c, hc⟩, -⟩ := (intervalB_iff _).1 hTC
    have ha' := lt_of_getD_true ha
    have hc' := lt_of_getD_true hc
    have ha'' : a < G.length := hTRl ▸ ha'
    have hc'' : c < (G.headD []).length := hTCl ▸ hc'
    exact ⟨a, ha'', c, hc'', (hiff k hk a ha'' c hc'').2 ⟨ha, hc⟩⟩
  · -- every territory is a rectangle
    intro r₁ hr₁ c₁ hc₁ r₂ hr₂ c₂ hc₂ heq r hr c hc h₁ h₂ h₃ h₄
    simp only [rows, cols, roomOf] at hr₁ hc₁ hr₂ hc₂ heq hr hc ⊢
    have hk : (G.getD r₁ []).getD c₁ 0 < K.length :=
      hent _ (getD_mem hr₁ []) _ (getD_mem (by rw [hrow _ (getD_mem hr₁ [])]; exact hc₁) 0)
    obtain ⟨-, -, -, -, -, -, hTR, hTC, -⟩ := roomOk_sound hR hrow (hroom _ hk)
    have hTR' := ((intervalB_iff _).1 hTR).2
    have hTC' := ((intervalB_iff _).1 hTC).2
    have p₁ := (hiff _ hk r₁ hr₁ c₁ hc₁).1 rfl
    have p₂ := (hiff _ hk r₂ hr₂ c₂ hc₂).1 heq.symm
    refine (hiff _ hk r hr c hc).2 ⟨?_, ?_⟩
    · rcases le_total r₁ r₂ with hle | hle
      · exact hTR' r₁ r r₂ (by omega) (by omega) p₁.1 p₂.1
      · exact hTR' r₂ r r₁ (by omega) (by omega) p₂.1 p₁.1
    · rcases le_total c₁ c₂ with hle | hle
      · exact hTC' c₁ c c₂ (by omega) (by omega) p₁.2 p₂.2
      · exact hTC' c₂ c c₁ (by omega) (by omega) p₂.2 p₁.2
  · -- the numbers
    obtain ⟨hI, -, hIl, hIrow, -, -, -, -, hcount⟩ := roomOk_sound hR hrow (hroom k hk)
    have hk' : k < Rs.length := by rw [← hKR]; exact hk
    have hmc (b : Bool) : tally b M (Rs.getD k (0, [], [], [], 0, 0)).2.2.2.1 =
        markCount (G, K) (fillOf M) k b := by
      rw [tally_eq b M _ (G.headD []).length (by omega) (fun a ha => ⟨hMrow a (by omega),
        hIrow a (by omega)⟩)]
      simp only [markCount, rows, cols, Finset.card_filter, Finset.sum_product]
      rw [← hGM]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
      simp only [Finset.mem_range] at ha hc
      rw [hI a ha c hc, hidx k hk']
      simp [fillOf, roomOf]
    rw [hcount hnum, hmc, hmc]
  · -- no three `−`-marks in a column
    rintro ⟨e₁, e₂, e₃⟩
    simp only [rows, cols] at hr hc
    have v₁ := hvert r (by omega) c hc
    have v₂ := hvert (r + 1) (by omega) c hc
    simp only [fillOf] at e₁ e₂ e₃
    simp only [vOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      show r + 1 + 1 = r + 2 from rfl] at v₁ v₂
    rw [e₁, e₂, v₂.1, e₃] at v₁
    simp at v₁
  · -- no three `|`-marks in a row
    rintro ⟨e₁, e₂, e₃⟩
    simp only [rows, cols] at hr hc
    have v₁ := hhor r hr c (by omega)
    have v₂ := hhor r hr (c + 1) (by omega)
    simp only [fillOf] at e₁ e₂ e₃
    simp only [hOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      show c + 1 + 1 = c + 2 from rfl] at v₁ v₂
    rw [e₁, e₂, v₂.1, e₃] at v₁
    simp at v₁

/-! ### Completeness -/

/-- The cell of the certificate of a filling `m` at `(r, c)`. -/
private def cellOf (i : HeyawakeInstance) (m : ℕ → ℕ → Bool) (r c : ℕ) : Cell :=
  (if r + 1 < rows i then m (r + 1) c else false, if c + 1 < cols i then m r (c + 1) else true,
    m r c)

/-- The cell grid of the certificate of a filling `m`. -/
private def gridOf (i : HeyawakeInstance) (m : ℕ → ℕ → Bool) : List (List Cell) :=
  (List.range (rows i)).map fun r => (List.range (cols i)).map fun c => cellOf i m r c

/-- The cells of territory `k`, as a bit grid. -/
private def cellsOf (i : HeyawakeInstance) (k : ℕ) : List (List Bool) :=
  (List.range (rows i)).map fun r => (List.range (cols i)).map fun c => decide (roomOf i r c = k)

/-- The territory `k` of the certificate of a filling `m`. -/
private def roomCert (i : HeyawakeInstance) (m : ℕ → ℕ → Bool) (k : ℕ) : Room :=
  (k, (List.range (rows i)).map
      (fun r => (List.range (cols i)).any fun c => decide (roomOf i r c = k)),
    (List.range (cols i)).map
      (fun c => (List.range (rows i)).any fun r => decide (roomOf i r c = k)),
    cellsOf i k, (i.2.getD k (false, 0)).2 - markCount i m k true,
    (i.2.getD k (false, 0)).2 - markCount i m k false)

/-- The certificate of a filling `m`. -/
private def certificateOf (i : HeyawakeInstance) (m : ℕ → ℕ → Bool) : Certificate :=
  (gridOf i m, (List.range i.2.length).map (roomCert i m))

private theorem tally_cert {i : HeyawakeInstance} (m : ℕ → ℕ → Bool) (b : Bool) (k : ℕ) :
    tally b (gridOf i m) (cellsOf i k) = markCount i m k b := by
  have hget : ∀ {X : Type} {n j : ℕ} (f : ℕ → X) (d : X), j < n →
      ((List.range n).map f).getD j d = f j := fun _ _ hj => by simp [hj]
  have hlen : (gridOf i m).length = rows i := by simp [gridOf]
  rw [tally_eq b (gridOf i m) (cellsOf i k) (cols i) (by simp [gridOf, cellsOf])
    (fun r hr => by
      rw [hlen] at hr
      rw [gridOf, cellsOf, hget _ _ hr, hget _ _ hr]
      simp), hlen]
  simp only [markCount, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
  simp only [Finset.mem_range] at ha hc
  rw [gridOf, cellsOf, hget _ _ ha, hget _ _ ha, hget _ _ hc,
    hget _ _ hc]
  simp [cellOf]

/-- In a well-formed instance, cell `(r, c)` is in territory `k` exactly when territory `k` meets
row `r` and column `c`. -/
private theorem room_iff {i : HeyawakeInstance} (hw : WellFormed i) {k r c : ℕ} (hr : r < rows i)
    (hc : c < cols i) : roomOf i r c = k ↔
      (∃ c' < cols i, roomOf i r c' = k) ∧ ∃ r' < rows i, roomOf i r' c = k := by
  obtain ⟨-, -, -, -, -, hrect⟩ := hw
  constructor
  · rintro rfl
    exact ⟨⟨c, hc, rfl⟩, r, hr, rfl⟩
  · rintro ⟨⟨c', hc', h₁⟩, r', hr', h₂⟩
    rw [← h₁]
    exact hrect r hr c' hc' r' hr' c hc (h₁.trans h₂.symm) r hr c hc (min_le_left _ _)
      (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)

private theorem roomOk_complete {i : HeyawakeInstance} (hw : WellFormed i) {m : ℕ → ℕ → Bool}
    (hs : Solves i m) {k : ℕ} (hk : k < i.2.length) :
    roomOk i.1 (gridOf i m) (i.2.getD k (false, 0)) (roomCert i m k) = true := by
  have hget : ∀ {X : Type} {n j : ℕ} (f : ℕ → X) (d : X), j < n →
      ((List.range n).map f).getD j d = f j := fun _ _ hj => by simp [hj]
  have hw' := hw
  obtain ⟨hR, hC, hrow, -, hne, hrect⟩ := hw'
  have hrowlen : ∀ j < rows i, (i.1.getD j []).length = cols i := fun j hj =>
    hrow _ (getD_mem hj [])
  have hlen : (cellsOf i k).length = i.1.length := by simp [cellsOf, rows]
  have hany : ∀ {n : ℕ} (p : ℕ → Prop) [DecidablePred p],
      ((List.range n).any fun c => decide (p c)) = true ↔ ∃ c < n, p c := by
    intro n p _
    simp
  dsimp only [roomOk, roomCert]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, tally_cert]
  refine ⟨⟨⟨⟨⟨hlen.symm, ?_⟩, by simp [cellsOf], ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine (zip_forall_iff hlen.symm (fun g row => g.length = row.length ∧
      ∀ e ∈ g.zip row, decide (e.1 = k) = e.2) [] []).2 fun j hj => ?_
    have hj' : j < rows i := hj
    have hl : (i.1.getD j []).length = ((cellsOf i k).getD j []).length := by
      rw [hrowlen j hj', cellsOf, hget _ _ hj']
      simp
    refine ⟨hl, (zip_forall_iff hl (fun e bit => decide (e = k) = bit) 0 false).2 fun c hc => ?_⟩
    have hc' : c < cols i := by rw [← hrowlen j hj']; exact hc
    rw [cellsOf, hget _ _ hj', hget _ _ hc']
    rfl
  · have hTRl : (cellsOf i k).length = ((List.range (rows i)).map fun r =>
        (List.range (cols i)).any fun c => decide (roomOf i r c = k)).length := by
      simp [cellsOf]
    refine (zip_forall_iff hTRl (fun row tr => row.length = ((List.range (cols i)).map fun c =>
        (List.range (rows i)).any fun r => decide (roomOf i r c = k)).length ∧
      ∀ e ∈ row.zip ((List.range (cols i)).map fun c =>
        (List.range (rows i)).any fun r => decide (roomOf i r c = k)), e.1 = (tr && e.2))
      [] false).2 fun j hj => ?_
    have hj' : j < rows i := by simpa [cellsOf] using hj
    rw [cellsOf, hget _ _ hj', hget _ _ hj']
    refine ⟨by simp, (zip_forall_iff (by simp) (fun bit tc => bit =
      (((List.range (cols i)).any fun c => decide (roomOf i j c = k)) && tc)) false false).2
      fun c hc => ?_⟩
    have hc' : c < cols i := by simpa using hc
    rw [hget _ _ hc', hget _ _ hc', Bool.eq_iff_iff, Bool.and_eq_true,
      hany, hany, decide_eq_true_iff]
    exact room_iff hw hj' hc'
  · rw [intervalB_iff]
    obtain ⟨r, hr, c, hc, hrc⟩ := hne k hk
    refine ⟨⟨r, ?_⟩, fun a b d hab hbd ha hd => ?_⟩
    · rw [hget _ _ hr, hany]
      exact ⟨c, hc, hrc⟩
    · have ha' : a < rows i := by simpa using lt_of_getD_true ha
      have hd' : d < rows i := by simpa using lt_of_getD_true hd
      rw [hget _ _ ha', hany] at ha
      rw [hget _ _ hd', hany] at hd
      obtain ⟨c₁, hc₁, h₁⟩ := ha
      obtain ⟨c₂, hc₂, h₂⟩ := hd
      rw [hget _ _ (by omega), hany]
      refine ⟨c₁, hc₁, ?_⟩
      rw [← h₁]
      exact hrect a ha' c₁ hc₁ d hd' c₂ hc₂ (h₁.trans h₂.symm) b (by omega) c₁ hc₁
        (by omega) (by omega) (min_le_left _ _) (le_max_left _ _)
  · rw [intervalB_iff]
    obtain ⟨r, hr, c, hc, hrc⟩ := hne k hk
    refine ⟨⟨c, ?_⟩, fun a b d hab hbd ha hd => ?_⟩
    · rw [hget _ _ hc, hany]
      exact ⟨r, hr, hrc⟩
    · have ha' : a < cols i := by simpa using lt_of_getD_true ha
      have hd' : d < cols i := by simpa using lt_of_getD_true hd
      rw [hget _ _ ha', hany] at ha
      rw [hget _ _ hd', hany] at hd
      obtain ⟨r₁, hr₁, h₁⟩ := ha
      obtain ⟨r₂, hr₂, h₂⟩ := hd
      rw [hget _ _ (by omega), hany]
      refine ⟨r₁, hr₁, ?_⟩
      rw [← h₁]
      exact hrect r₁ hr₁ a ha' r₂ hr₂ d hd' (h₁.trans h₂.symm) r₁ hr₁ b (by omega)
        (min_le_left _ _) (le_max_left _ _) (by omega) (by omega)
  · cases hq : (i.2.getD k (false, 0)).1 with
    | false => exact Or.inl rfl
    | true =>
      right
      have hmax := hs.1 k hk hq
      rcases le_total (markCount i m k true) (markCount i m k false) with h | h
      · rw [max_eq_right h] at hmax
        omega
      · rw [max_eq_left h] at hmax
        omega

private theorem getD_tail_append_last {X : Type} {l : List X} {j : ℕ} (hj : j + 1 = l.length)
    (s d : X) : (l.tail ++ [s]).getD j d = s := by
  have hlen : l.tail.length = j := by rw [List.length_tail]; omega
  rw [← hlen, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
  rfl

/-- **Completeness.** A well-formed instance with a filling that satisfies the rules passes the
certificate of that filling. -/
private theorem check_complete {i : HeyawakeInstance} (hw : WellFormed i) {m : ℕ → ℕ → Bool}
    (hs : Solves i m) : check i (certificateOf i m) = true := by
  have hget : ∀ {X : Type} {n j : ℕ} (f : ℕ → X) (d : X), j < n →
      ((List.range n).map f).getD j d = f j := fun _ _ hj => by simp [hj]
  have hw' := hw
  obtain ⟨hR, hC, hrow, hent, -, -⟩ := hw'
  have hrowlen : ∀ j < rows i, (i.1.getD j []).length = cols i := fun j hj =>
    hrow _ (getD_mem hj [])
  have hn : 0 < i.2.length := by
    have h0 := hrowlen 0 hR
    exact Nat.lt_of_le_of_lt (Nat.zero_le _)
      (hent _ (getD_mem hR []) _ (getD_mem (j := 0) (by omega) 0))
  have hglen : (gridOf i m).length = rows i := by simp [gridOf]
  dsimp only [check, certificateOf]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  have hKl : i.2.length = ((List.range i.2.length).map (roomCert i m)).length := by simp
  have hVl : (gridOf i m).length = ((gridOf i m).tail ++ [[]]).length := by
    simp only [List.length_append, List.length_tail, List.length_singleton]
    omega
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, hrow⟩, hent⟩, ⟨⟨⟨hglen.symm, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩⟩,
    ⟨⟨hKl, ?_, ?_, ?_⟩, ⟨hKl, ?_⟩⟩⟩
  · cases h : i.1 with
    | nil => simp [rows, h] at hR
    | cons _ _ => rfl
  · cases h : i.1.headD [] with
    | nil => exact absurd hC (by rw [cols, h]; simp)
    | cons _ _ => rfl
  · refine (zip_forall_iff hglen.symm (fun g row => g.length = row.length) [] []).2 fun j hj => ?_
    have hj' : j < rows i := hj
    rw [hrowlen j hj', gridOf, hget _ _ hj']
    simp
  · exact hVl
  · refine (zip_forall_iff hVl (fun x y => y.isEmpty = true ∨
      (x.length = y.length ∧ ∀ e ∈ x.zip y, vOk e.1 e.2 = true)) [] []).2 fun j hj => ?_
    rw [hglen] at hj
    by_cases hj₁ : j + 1 < rows i
    · right
      rw [getD_tail_append (by rw [hglen]; exact hj₁), gridOf, hget _ _ hj,
        hget _ _ hj₁]
      refine ⟨by simp, (zip_forall_iff (by simp) (fun x y => vOk x y = true) sent sent).2
        fun c hc => ?_⟩
      have hc' : c < cols i := by simpa using hc
      rw [hget _ _ hc', hget _ _ hc']
      have h3 := hs.2.1 j c
      simp only [cellOf, vOk, hj₁, ↓reduceIte, show j + 1 + 1 = j + 2 from rfl]
      by_cases hj₂ : j + 2 < rows i
      · have h3' := h3 hj₂ hc'
        simp only [hj₂, ↓reduceIte]
        revert h3'
        cases m j c <;> cases m (j + 1) c <;> cases m (j + 2) c <;> simp
      · simp [hj₂]
    · left
      rw [getD_tail_append_last (by rw [hglen]; omega)]
      rfl
  · intro row hrow'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow'
    rw [List.mem_range] at hr
    have hl : ((List.range (cols i)).map fun c => cellOf i m r c).length =
        (((List.range (cols i)).map fun c => cellOf i m r c).tail ++ [sent]).length := by
      simp only [List.length_append, List.length_tail, List.length_map, List.length_range,
        List.length_singleton]
      omega
    refine ⟨hl, (zip_forall_iff hl (fun x y => hOk x y = true) sent sent).2 fun c hc => ?_⟩
    have hc' : c < cols i := by simpa using hc
    rw [hget _ _ hc']
    by_cases hc₁ : c + 1 < cols i
    · rw [getD_tail_append (by simpa using hc₁), hget _ _ hc₁]
      have h3 := hs.2.2 r c
      simp only [cellOf, hOk, hc₁, ↓reduceIte, show c + 1 + 1 = c + 2 from rfl]
      by_cases hc₂ : c + 2 < cols i
      · have h3' := h3 hr hc₂
        simp only [hc₂, ↓reduceIte]
        revert h3'
        cases m r c <;> cases m r (c + 1) <;> cases m r (c + 2) <;> simp
      · simp [hc₂]
    · rw [getD_tail_append_last (by simp; omega)]
      simp [cellOf, hOk, sent, hc₁]
  · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]
    omega
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    exact List.mem_range.1 hk
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
    simp [roomCert]
  · refine (zip_forall_iff (by simp) (fun q r => roomOk i.1 (gridOf i m) q r = true) (false, 0)
      (0, [], [], [], 0, 0)).2 fun k hk => ?_
    rw [hget _ _ hk]
    exact roomOk_complete hw hs hk

/-! ### The certificate is short -/

private theorem length_bitEncode_le {α : Type} [BitstringEncoding α] (l : List α) {L : ℕ}
    (h : ∀ a ∈ l, (bitEncode a).length ≤ L) : (bitEncode l).length ≤ l.length * (2 * L + 1) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  have := List.sum_le_length_nsmul (l.map fun a => (delimit (bitEncode a)).length) (2 * L + 1)
    (fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      have := h a ha
      rw [length_delimit]
      omega)
  simpa using this

/-- The sizes of an instance are bounded by its encoding. -/
private theorem sizes_le {x : List Bool} {i : HeyawakeInstance} (hx : bitDecode x = some i)
    (hR : 0 < rows i) :
    rows i ≤ x.length ∧ cols i ≤ x.length ∧ i.2.length ≤ x.length ∧
      ∀ k < i.2.length, (i.2.getD k (false, 0)).2.size ≤ x.length + 1 := by
  obtain ⟨G, K⟩ := i
  obtain ⟨Gp, Kp, rfl, hG, hK⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have hGl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hG
  have hKl := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hK
  simp only [List.length_append, length_delimit, rows, cols] at hR ⊢
  refine ⟨by omega, ?_, by omega, fun k hk => ?_⟩
  · have hmem : G.headD [] ∈ G := by
      cases G with
      | nil => simp at hR
      | cons g G => simp
    have hsum := sum_le_of_decode List.length
      (fun b a hb => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hb) hG
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hmem)
    omega
  · have hf : ∀ (b : List Bool) (a : Bool × ℕ), bitDecode b = some a → a.2.size ≤ b.length := by
      intro b a hb
      obtain ⟨ab, an⟩ := a
      obtain ⟨p, np, rfl, -, hnp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
      have hsz : an.size ≤ np.length + 1 := by
        rw [← (Option.some.inj hnp : decodeNat np = an), ← BinaryNatEncoding.length_encodeNat,
          ← normalizeNat_eq_encode_decode]
        exact Cslib.Complexity.FramedCNF.length_normalizeNat_le np
      simp only [List.length_append, length_delimit]
      omega
    have hsum := sum_le_of_decode (fun e : Bool × ℕ => e.2.size) hf hK
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Bool × ℕ => e.2.size)
      (getD_mem hk (false, 0)))
    omega

/-- **The certificate is short.** The certificate of a filling has at most `144 (|x| + 1)³` bits
on an encoding `x` of a well-formed instance. -/
private theorem length_certificateOf_le {x : List Bool} {i : HeyawakeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (m : ℕ → ℕ → Bool) :
    (bitEncode (certificateOf i m)).length ≤ 144 * (x.length + 1) ^ 3 := by
  obtain ⟨hRl, hCl, hnl, hsz⟩ := sizes_le hx hw.1
  have hsq : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by ring
  -- the cell grid
  have hcell (a : Cell) : (bitEncode a).length = 7 := by
    obtain ⟨d, e, f⟩ := a
    rfl
  have hrow (r : ℕ) : (bitEncode ((List.range (cols i)).map fun c => cellOf i m r c)).length ≤
      cols i * 15 := by
    have := length_bitEncode_le ((List.range (cols i)).map fun c => cellOf i m r c) (L := 7)
      (fun a _ => (hcell a).le)
    simpa using this
  have hM : (bitEncode (gridOf i m)).length ≤ rows i * (2 * (cols i * 15) + 1) := by
    have := length_bitEncode_le (gridOf i m) (L := cols i * 15) (fun row hr => by
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hr
      exact hrow r)
    simpa [gridOf] using this
  -- the territories
  have hbits := length_bitEncode_bits
  have hRC : rows i * cols i ≤ x.length * x.length := Nat.mul_le_mul hRl hCl
  have hroom (k : ℕ) (hk : k < i.2.length) :
      (bitEncode (roomCert i m k)).length ≤ 40 * (x.length + 1) ^ 2 := by
    have hk' := hsz k hk
    have hv : (bitEncode k).length ≤ x.length :=
      (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le k).trans (by omega)
    have hs₁ : (bitEncode ((i.2.getD k (false, 0)).2 - markCount i m k true)).length ≤
        x.length + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (Nat.sub_le _ _)).trans hk'
    have hs₂ : (bitEncode ((i.2.getD k (false, 0)).2 - markCount i m k false)).length ≤
        x.length + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (Nat.sub_le _ _)).trans hk'
    have hIn : (bitEncode (cellsOf i k)).length ≤ rows i * (2 * (3 * cols i) + 1) := by
      have := length_bitEncode_le (cellsOf i k) (L := 3 * cols i) (fun row hr => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hr
        rw [hbits]
        simp)
      simpa [cellsOf] using this
    have hIn' : (bitEncode (cellsOf i k)).length ≤ 6 * (x.length * x.length) + x.length := by
      have : rows i * (2 * (3 * cols i) + 1) = 6 * (rows i * cols i) + rows i := by ring
      omega
    have hTR := hbits ((List.range (rows i)).map fun r =>
      (List.range (cols i)).any fun c => decide (roomOf i r c = k))
    have hTC := hbits ((List.range (cols i)).map fun c =>
      (List.range (rows i)).any fun r => decide (roomOf i r c = k))
    simp only [List.length_map, List.length_range] at hTR hTC
    dsimp only [roomCert]
    change (delimit (bitEncode k) ++ (delimit (bitEncode _) ++ (delimit (bitEncode _) ++
      (delimit (bitEncode (cellsOf i k)) ++ (delimit (bitEncode _) ++ bitEncode _))))).length ≤ _
    simp only [List.length_append, length_delimit]
    rw [hTR, hTC, hsq]
    omega
  have hRs : (bitEncode ((List.range i.2.length).map (roomCert i m))).length ≤
      i.2.length * (2 * (40 * (x.length + 1) ^ 2) + 1) := by
    have := length_bitEncode_le ((List.range i.2.length).map (roomCert i m))
      (L := 40 * (x.length + 1) ^ 2) (fun r hr => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
        exact hroom k (List.mem_range.1 hk))
    simpa using this
  change (delimit (bitEncode (gridOf i m)) ++
    bitEncode ((List.range i.2.length).map (roomCert i m))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : rows i * (2 * (cols i * 15) + 1) ≤ 31 * (x.length + 1) ^ 3 := by
    have : rows i * (2 * (cols i * 15) + 1) = 30 * (rows i * cols i) + rows i := by ring
    nlinarith
  have h₂ : i.2.length * (2 * (40 * (x.length + 1) ^ 2) + 1) ≤ 81 * (x.length + 1) ^ 3 := by
    have := Nat.mul_le_mul_right (2 * (40 * (x.length + 1) ^ 2) + 1) hnl
    nlinarith
  have h₃ : 1 ≤ (x.length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  omega

/-! ### JUOSAN belongs to NP -/

private theorem polyDecodable_instance : PolyDecodable HeyawakeInstance :=
  polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))

private theorem polyDecodable_certificate : PolyDecodable Certificate := by
  have hB := polyDecodable_bool
  have hN := polyDecodable_nat
  exact polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hB (polyDecodable_prod hB hB))))
    (polyDecodable_list (polyDecodable_prod hN (polyDecodable_prod (polyDecodable_list hB)
      (polyDecodable_prod (polyDecodable_list hB) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_list hB)) (polyDecodable_prod hN hN))))))

/-- **JUOSAN belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem juosan_mem_NP :
    juosanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 144 * (Polynomial.X + 1) ^ 3, verifier HeyawakeInstance Certificate checkRaw,
    isPolyTime_verifier polyDecodable_instance polyDecodable_certificate polyCheckRaw,
    fun x => ?_⟩
  cases hx : bitDecode (α := HeyawakeInstance) x with
  | none => simp [juosanDec, hx, verifier]
  | some i =>
    simp only [juosanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, m, hs⟩
      refine ⟨bitEncode (certificateOf i m), by simpa using length_certificateOf_le hx hw m, ?_⟩
      simp [verifier, hx, checkRaw_eq hx (bitDecode_bitEncode _), check_complete hw hs]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifier, hw] at hv
      | some C =>
        simp only [verifier, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.Juosan
