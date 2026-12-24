/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeneralizedInstantInsanityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# GENERALIZED INSTANT INSANITY belongs to NP

A certificate lists, for each cube in order, the four colors `(f, b, r, l)` that the cube shows
on the front, back, right and left sides of the column. The check `check i T` asks that the
instance is well formed, that the certificate has one entry per cube, that some placement of each
cube (a front-back axis, a different right-left axis, and which face of each faces front and
right) shows the colors of its entry, and that on each of the four sides the colors of the entries
are pairwise distinct. With `|Q| = |C|` cubes whose colors are below `|C|`, pairwise distinct
colors on a side are exactly the colors `0, …, |C| - 1`, each once.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  stacking, and the side colors of a stacking of a well-formed instance pass; that certificate
  has at most `14 (|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input. The placements are compared with the
  loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; the colors of each side
  are extracted and normalized by finite-state scans run inside the frames
  (`Cslib.Complexity.PolynomialEncoding.FrameMap`), and their distinctness is the frame-multiplicity
  check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`. `checkRaw_eq` relates it to
  `check`.
* `generalizedInstantInsanity_mem_NP`: GENERALIZED INSTANT INSANITY belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair unframeBits polyBlocks
  unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: for each cube, in order, the colors it shows on the front, back, right and
left sides. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ × ℕ)

/-- The placements of a cube: a front-back axis, a different right-left axis, and which face of
each faces front and right. -/
private def orientations : List (Fin 3 × Fin 3 × Bool × Bool) :=
  (List.finRange 3 ×ˢ List.finRange 3 ×ˢ [false, true] ×ˢ [false, true]).filter
    fun o => o.1 != o.2.1

private theorem mem_orientations (o : Fin 3 × Fin 3 × Bool × Bool) :
    o ∈ orientations ↔ o.1 ≠ o.2.1 := by
  obtain ⟨a, b, s, t⟩ := o
  cases s <;> cases t <;> simp [orientations, List.mem_filter, List.mem_product]

/-- The cube `c`, placed with orientation `o`, shows the colors `e` on the front, back, right and
left sides. -/
private def shows (c : Cube) (o : Fin 3 × Fin 3 × Bool × Bool) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (faceColor c o.1 o.2.2.1 = e.1) && decide (faceColor c o.1 (!o.2.2.1) = e.2.1) &&
    decide (faceColor c o.2.1 o.2.2.2 = e.2.2.1) &&
    decide (faceColor c o.2.1 (!o.2.2.2) = e.2.2.2)

/-- Some placement of the cube `c` shows the colors `e`. -/
private def cubeOk (c : Cube) (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  orientations.any fun o => shows c o e

/-- The six colors of the cube `c` are below `n`. -/
private def colorsOk (n : ℕ) (c : Cube) : Bool :=
  (List.finRange 3).all fun a => decide (faceColor c a false < n) && decide (faceColor c a true < n)

/-- The color of the entry `e` on the front, back, right or left side. -/
private def side (k : Fin 4) : ℕ × ℕ × ℕ × ℕ → ℕ :=
  ![fun e => e.1, fun e => e.2.1, fun e => e.2.2.1, fun e => e.2.2.2] k

/-- The check of a certificate against a decoded instance. -/
private def check (i : GeneralizedInstantInsanityInstance) (T : Certificate) : Bool :=
  decide (i.2.length = i.1) && i.2.all (colorsOk i.1) &&
    (decide (i.2.length = T.length) && (i.2.zip T).all fun p => cubeOk p.1 p.2) &&
    (List.finRange 4).all fun k => decide (T.map (side k)).Nodup

private theorem colorsOk_iff (n : ℕ) (c : Cube) : colorsOk n c = true ↔
    c.1.1 < n ∧ c.1.2 < n ∧ c.2.1.1 < n ∧ c.2.1.2 < n ∧ c.2.2.1 < n ∧ c.2.2.2 < n := by
  simp [colorsOk, Fin.forall_fin_succ, faceColor, oppositePair, and_assoc]

private theorem faceColor_lt {n : ℕ} {c : Cube} (h : colorsOk n c = true) (a : Fin 3)
    (s : Bool) : faceColor c a s < n := by
  simp only [colorsOk, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq,
    forall_const] at h
  cases s
  · exact (h a).1
  · exact (h a).2

/-- With `m = n` cubes and colors below `n`, distinct colors on a side are each color once. -/
private theorem exactlyOnce_of_injective {n m : ℕ} (hm : m = n) {f : Fin m → ℕ}
    (hlt : ∀ q, f q < n) (hinj : Function.Injective f) : ExactlyOnce n f := by
  subst hm
  have hg : Function.Injective fun q => (⟨f q, hlt q⟩ : Fin m) := fun q₁ q₂ h =>
    hinj (congrArg Fin.val h)
  intro col hcol
  obtain ⟨q, hq⟩ := Finite.injective_iff_surjective.mp hg ⟨col, hcol⟩
  have hq' : f q = col := congrArg Fin.val hq
  exact ⟨q, hq', fun q' h' => hinj (h'.trans hq'.symm)⟩

private theorem injective_of_exactlyOnce {n m : ℕ} {f : Fin m → ℕ} (hlt : ∀ q, f q < n)
    (h : ExactlyOnce n f) : Function.Injective f := by
  intro q₁ q₂ he
  obtain ⟨q, -, hu⟩ := h (f q₁) (hlt q₁)
  exact (hu q₁ rfl).trans (hu q₂ he.symm).symm

/-- **Soundness.** A passing certificate gives a well-formed instance with a stacking. -/
private theorem check_sound {i : GeneralizedInstantInsanityInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ GeneralizedInstantInsanityFeasible i := by
  classical
  obtain ⟨n, cubes⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  obtain ⟨⟨⟨hlen, hcol⟩, hTlen, hzip⟩, hnd⟩ := h
  have hq : ∀ q : Fin cubes.length, cubeOk (cubes.get q) (T.get (q.cast hTlen)) = true := by
    intro q
    have hmem := List.getElem_mem (l := cubes.zip T) (n := q.1) (by simp [← hTlen])
    rw [List.getElem_zip] at hmem
    simpa using hzip _ hmem
  have ho : ∀ q : Fin cubes.length,
      ∃ o ∈ orientations, shows (cubes.get q) o (T.get (q.cast hTlen)) = true := fun q => by
    simpa only [cubeOk, List.any_eq_true] using hq q
  choose o hoMem hoShows using ho
  have hlt : ∀ (q : Fin cubes.length) a s, faceColor (cubes.get q) a s < n := fun q =>
    faceColor_lt (hcol _ (List.get_mem _ _))
  -- On each side, the colors of the entries are distinct, hence each color once.
  have hside : ∀ (k : Fin 4) (g : Fin cubes.length → ℕ),
      (∀ q, g q = side k (T.get (q.cast hTlen))) → (∀ q, g q < n) → ExactlyOnce n g := by
    intro k g hg hgn
    refine exactlyOnce_of_injective hlen hgn fun q₁ q₂ he => Fin.ext ?_
    rw [hg, hg] at he
    have h₁ : (T.map (side k))[q₁.1]'(by simp [← hTlen]) =
        (T.map (side k))[q₂.1]'(by simp [← hTlen]) := by
      simpa using he
    exact (hnd k).getElem_inj_iff.mp h₁
  refine ⟨⟨hlen, fun c hc => (colorsOk_iff n c).mp (hcol c hc)⟩,
    fun q => (o q).1, fun q => (o q).2.1, fun q => (o q).2.2.1, fun q => (o q).2.2.2,
    fun q => (mem_orientations _).mp (hoMem q), ?_, ?_, ?_, ?_⟩
  · refine hside 0 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.1.1.1
  · refine hside 1 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.1.1.2
  · refine hside 2 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.1.2
  · refine hside 3 _ (fun q => ?_) (fun q => hlt q _ _)
    have := hoShows q
    simp only [shows, Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [side] using this.2

/-- The certificate of a stacking: the colors each cube shows on the front, back, right and left
sides. -/
private def certificateOf (cubes : List Cube) (fb lr : Fin cubes.length → Fin 3)
    (sf sr : Fin cubes.length → Bool) : Certificate :=
  List.ofFn fun q => (faceColor (cubes.get q) (fb q) (sf q), faceColor (cubes.get q) (fb q) (!sf q),
    faceColor (cubes.get q) (lr q) (sr q), faceColor (cubes.get q) (lr q) (!sr q))

/-- **Completeness.** The certificate of a stacking of a well-formed instance passes. -/
private theorem check_complete {i : GeneralizedInstantInsanityInstance} (hw : WellFormed i)
    {fb lr : Fin i.2.length → Fin 3} {sf sr : Fin i.2.length → Bool} (hne : ∀ q, fb q ≠ lr q)
    (h₁ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (fb q) (sf q))
    (h₂ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (fb q) (!sf q))
    (h₃ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (lr q) (sr q))
    (h₄ : ExactlyOnce i.1 fun q => faceColor (i.2.get q) (lr q) (!sr q)) :
    check i (certificateOf i.2 fb lr sf sr) = true := by
  obtain ⟨n, cubes⟩ := i
  obtain ⟨hlen, hcol⟩ := hw
  dsimp only at hlen hcol hne h₁ h₂ h₃ h₄ ⊢
  have hcol' : ∀ c ∈ cubes, colorsOk n c = true := fun c hc => (colorsOk_iff n c).mpr (hcol c hc)
  have hlt : ∀ (q : Fin cubes.length) a s, faceColor (cubes.get q) a s < n := fun q =>
    faceColor_lt (hcol' _ (List.get_mem _ _))
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const]
  refine ⟨⟨⟨hlen, hcol'⟩, by simp [certificateOf], fun p hp => ?_⟩, fun k => ?_⟩
  · rw [List.mem_iff_getElem] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have hj' : j < cubes.length := by simpa [certificateOf] using hj
    simp only [List.getElem_zip, certificateOf, List.getElem_ofFn, cubeOk, List.any_eq_true]
    refine ⟨(fb ⟨j, hj'⟩, lr ⟨j, hj'⟩, sf ⟨j, hj'⟩, sr ⟨j, hj'⟩),
      (mem_orientations _).mpr (hne _), ?_⟩
    simp [shows]
  · simp only [certificateOf, List.map_ofFn]
    rw [List.nodup_ofFn]
    fin_cases k
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₁
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₂
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₃
    · exact injective_of_exactlyOnce (fun q => hlt q _ _) h₄

/-! ### The check on raw bit strings -/

/-- The payload of the `a`-th pair of opposite faces of a raw cube `c`. -/
private def pairRaw (c : List Bool) (a : Fin 3) : List Bool :=
  ![firstFrame c, firstFrame (afterFrame c), afterFrame (afterFrame c)] a

/-- The payload of the color of one face of the `a`-th pair of a raw cube `c`: the second face if
`s`, else the first. -/
private def faceRaw (c : List Bool) (a : Fin 3) (s : Bool) : List Bool :=
  if s then afterFrame (pairRaw c a) else firstFrame (pairRaw c a)

/-- `shows`, read on a raw cube `c` and a raw entry `t`. -/
private def showsRaw (o : Fin 3 × Fin 3 × Bool × Bool) (c t : List Bool) : Bool :=
  decide (decodeNat (faceRaw c o.1 o.2.2.1) = decodeNat (firstFrame t)) &&
    decide (decodeNat (faceRaw c o.1 (!o.2.2.1)) = decodeNat (firstFrame (afterFrame t))) &&
    decide (decodeNat (faceRaw c o.2.1 o.2.2.2) =
      decodeNat (firstFrame (afterFrame (afterFrame t)))) &&
    decide (decodeNat (faceRaw c o.2.1 (!o.2.2.2)) =
      decodeNat (afterFrame (afterFrame (afterFrame t))))

/-- `cubeOk`, read on a raw cube `c` and a raw entry `t`. -/
private def cubeOkRaw (c t : List Bool) : Bool :=
  orientations.any fun o => showsRaw o c t

/-- `colorsOk`, read on `delimit N ++ c`. -/
private def colorsOkRaw (N c : List Bool) : Bool :=
  (List.finRange 3).all fun a => decide (decodeNat (faceRaw c a false) < decodeNat N) &&
    decide (decodeNat (faceRaw c a true) < decodeNat N)

/-- The step of `firstFrame`, to run inside frames. -/
private def firstStep : Option Bool → Bool → Option Bool × List Bool
  | none, _ => (none, [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, [b])

/-- The step of `afterFrame`, to run inside frames. -/
private def afterStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, [b])
  | some false, b => (if b then some true else none, [])
  | some true, _ => (some false, [])

/-- The step of `normalizeNat`: copy each bit and remember whether the last one was `false`. -/
private def lastStep (_ : Bool) (b : Bool) : Bool × List Bool := (!b, [b])

/-- The end of `normalizeNat`: a `true` after a last bit `false`. -/
private def lastFinish (q : Bool) : List Bool := if q then [true] else []

private theorem scan_firstStep : scan firstStep (fun _ => []) (some false) = firstFrame := by
  unfold firstFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

private theorem scan_afterStep : scan afterStep (fun _ => []) (some false) = afterFrame := by
  unfold afterFrame
  congr 1
  funext q b
  cases q with
  | none => rfl
  | some c => cases c <;> rfl

private theorem scan_last (p : List Bool) : scan lastStep lastFinish false p = normalizeNat p := by
  have h : ∀ (q : Bool) (p : List Bool), scan lastStep lastFinish q p =
      p ++ lastFinish ((p.getLast?.map (!·)).getD q) := by
    intro q p
    induction p generalizing q with
    | nil => rfl
    | cons b p ih =>
      simp only [scan, lastStep, ih, List.cons_append]
      cases p <;> simp [List.getLast?_cons]
  rw [h, normalizeNat]
  cases hp : p.getLast? with
  | none => simp [lastFinish]
  | some b => cases b <;> simp [lastFinish]

/-- The frames of a raw certificate, each replaced by its first frame. -/
private def fmFirst : List Bool → List Bool := frameMap firstStep (fun _ => []) (some false)

/-- The frames of a raw certificate, each replaced by the bits after its first frame. -/
private def fmAfter : List Bool → List Bool := frameMap afterStep (fun _ => []) (some false)

/-- The frames of a raw list, each normalized as a binary natural number. -/
private def fmNorm : List Bool → List Bool := frameMap lastStep lastFinish false

private theorem fmFirst_frames (ts : List (List Bool)) :
    fmFirst (ts.map delimit).flatten = ((ts.map firstFrame).map delimit).flatten := by
  rw [fmFirst, frameMap_frames, scan_firstStep, List.map_map]
  rfl

private theorem fmAfter_frames (ts : List (List Bool)) :
    fmAfter (ts.map delimit).flatten = ((ts.map afterFrame).map delimit).flatten := by
  rw [fmAfter, frameMap_frames, scan_afterStep, List.map_map]
  rfl

private theorem fmNorm_frames (ts : List (List Bool)) :
    fmNorm (ts.map delimit).flatten = ((ts.map normalizeNat).map delimit).flatten := by
  rw [fmNorm, frameMap_frames, List.map_map]
  simp only [Function.comp_def, scan_last]

/-- The payload of the color on side `k` in a raw entry. -/
private def sidePay (k : Fin 4) : List Bool → List Bool :=
  ![firstFrame, fun t => firstFrame (afterFrame t), fun t => firstFrame (afterFrame (afterFrame t)),
    fun t => afterFrame (afterFrame (afterFrame t))] k

/-- The colors of a raw certificate on side `k`, normalized, as a raw list. -/
private def sideRaw (k : Fin 4) (w : List Bool) : List Bool :=
  fmNorm (![fmFirst, fun w => fmFirst (fmAfter w), fun w => fmFirst (fmAfter (fmAfter w)),
    fun w => fmAfter (fmAfter (fmAfter w))] k w)

private theorem sideRaw_frames (k : Fin 4) (ts : List (List Bool)) :
    sideRaw k (ts.map delimit).flatten =
      ((ts.map fun t => normalizeNat (sidePay k t)).map delimit).flatten := by
  fin_cases k
  · change fmNorm (fmFirst (ts.map delimit).flatten) = _
    rw [fmFirst_frames, fmNorm_frames]
    simp [sidePay, Function.comp_def]
  · change fmNorm (fmFirst (fmAfter (ts.map delimit).flatten)) = _
    rw [fmAfter_frames, fmFirst_frames, fmNorm_frames]
    simp [sidePay, Function.comp_def]
  · change fmNorm (fmFirst (fmAfter (fmAfter (ts.map delimit).flatten))) = _
    rw [fmAfter_frames, fmAfter_frames, fmFirst_frames, fmNorm_frames]
    simp [sidePay, Function.comp_def]
  · change fmNorm (fmAfter (fmAfter (fmAfter (ts.map delimit).flatten))) = _
    rw [fmAfter_frames, fmAfter_frames, fmAfter_frames, fmNorm_frames]
    simp [sidePay, Function.comp_def]

/-- The raw check: the instance is well formed, the certificate has one entry per cube that some
placement of the cube shows, and the colors on each side are distinct. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame x) (afterFrame x) && allF colorsOkRaw (firstFrame x) (afterFrame x) &&
    all2 (fun _ c t => cubeOkRaw c t) [] (afterFrame x) w &&
    (List.finRange 4).all fun k => countCheck false (sideRaw k w) [true, true]

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GeneralizedInstantInsanityInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem decode_pairRaw {c : List Bool} {cube : Cube} (h : bitDecode c = some cube)
    (a : Fin 3) : bitDecode (α := ℕ × ℕ) (pairRaw c a) = some (oppositePair cube a) := by
  obtain ⟨p₁, p₂, p₃⟩ := cube
  obtain ⟨h₁, h₂₃⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂₃
  fin_cases a
  · simpa [pairRaw, oppositePair] using h₁
  · simpa [pairRaw, oppositePair] using h₂
  · simpa [pairRaw, oppositePair] using h₃

private theorem decodeNat_faceRaw {c : List Bool} {cube : Cube} (h : bitDecode c = some cube)
    (a : Fin 3) (s : Bool) : decodeNat (faceRaw c a s) = faceColor cube a s := by
  have hp := decode_pairRaw h a
  obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := (oppositePair cube a).1)
    (b := (oppositePair cube a).2) hp
  cases s
  · simpa [faceRaw, faceColor] using decodeNat_eq_of_decode h₁
  · simpa [faceRaw, faceColor] using decodeNat_eq_of_decode h₂

private theorem decodeNat_sidePay {t : List Bool} {e : ℕ × ℕ × ℕ × ℕ}
    (h : bitDecode t = some e) (k : Fin 4) : decodeNat (sidePay k t) = side k e := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := e
  obtain ⟨h₁, h₂₃₄⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃₄⟩ := decode_pair_fields h₂₃₄
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₃₄
  fin_cases k
  · simpa [sidePay, side] using decodeNat_eq_of_decode h₁
  · simpa [sidePay, side] using decodeNat_eq_of_decode h₂
  · simpa [sidePay, side] using decodeNat_eq_of_decode h₃
  · simpa [sidePay, side] using decodeNat_eq_of_decode h₄

private theorem colorsOkRaw_eq (N c : List Bool) {cube : Cube} (h : bitDecode c = some cube) :
    colorsOkRaw N c = colorsOk (decodeNat N) cube := by
  simp only [colorsOkRaw, colorsOk, decodeNat_faceRaw h]

private theorem cubeOkRaw_eq {c t : List Bool} {cube : Cube} {e : ℕ × ℕ × ℕ × ℕ}
    (hc : bitDecode c = some cube) (ht : bitDecode t = some e) :
    cubeOkRaw c t = cubeOk cube e := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := e
  obtain ⟨h₁, h₂₃₄⟩ := decode_pair_fields ht
  obtain ⟨h₂, h₃₄⟩ := decode_pair_fields h₂₃₄
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₃₄
  simp only [cubeOkRaw, cubeOk, showsRaw, shows, decodeNat_faceRaw hc,
    decodeNat_eq_of_decode h₁, decodeNat_eq_of_decode h₂, decodeNat_eq_of_decode h₃,
    decodeNat_eq_of_decode h₄]

/-- A raw list that decodes is the frames of payloads that decode to its entries. -/
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {w : List Bool} {T : List α}
    (h : bitDecode (α := List α) w = some T) :
    ∃ ts, w = (ts.map delimit).flatten ∧
      List.Forall₂ (fun t e => bitDecode (α := α) t = some e) ts T := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some T at h
  obtain ⟨ts, hts, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ts, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hts,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- `countCheck false x [true, true]` accepts exactly when the frames of `x` are pairwise distinct.
-- This lemma states only the case the verifier needs, the canonical encoding of a list of natural
-- numbers, and is kept private: a general public form belongs with the frame-multiplicity check.
private theorem countCheck_nodup (L : List ℕ) :
    countCheck false (((L.map encodeNat).map delimit).flatten) [true, true] = decide L.Nodup := by
  have hinj : Function.Injective encodeNat := fun a b hab => by
    simpa using congrArg decodeNat hab
  rw [Bool.eq_iff_iff]
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, List.length_cons,
    List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le, decide_eq_true_eq]
  rw [← List.nodup_map_iff hinj, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L.map encodeNat
    · have := h a ha
      omega
    · simp [List.count_eq_zero_of_not_mem ha]
  · intro h a _
    have := h a
    omega

private theorem countCheck_sideRaw {w : List Bool} {T : Certificate}
    (hw : bitDecode (α := Certificate) w = some T) (k : Fin 4) :
    countCheck false (sideRaw k w) [true, true] = decide (T.map (side k)).Nodup := by
  obtain ⟨ts, rfl, hts⟩ := frames_of_decode hw
  have he : ts.map (fun t => normalizeNat (sidePay k t)) = (T.map (side k)).map encodeNat := by
    clear hw
    induction hts with
    | nil => rfl
    | cons ht _ ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, ih, normalizeNat_eq_encode_decode,
        decodeNat_sidePay ht]
  rw [sideRaw_frames, he, countCheck_nodup]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : GeneralizedInstantInsanityInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨n, cubes⟩ := i
  obtain ⟨hN, hC⟩ := decode_pair_fields hx
  have en := decodeNat_eq_of_decode hN
  simp only [checkRaw, check]
  rw [frameCountEq_decode hC, allF_decode hC (fun c cube hc => colorsOkRaw_eq _ c hc),
    all2_decode hC hw (fun c t cube e hc ht => cubeOkRaw_eq hc ht), en]
  simp only [countCheck_sideRaw hw]

private theorem verify_of_decode {x w : List Bool} {i : GeneralizedInstantInsanityInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    verify (x, w) = check i T := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := GeneralizedInstantInsanityInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

-- A test that is a disjunction over a fixed list of polynomial-time tests is polynomial-time.
private theorem polyAnyList {ι : Type} (L : List ι) {g : ι → List Bool → Bool}
    (hg : ∀ o ∈ L, IsPolyTime (g o)) : IsPolyTime fun s => L.any fun o => g o s := by
  induction L with
  | nil => exact combine (fun _ _ => false) polyIsEmpty polyIsEmpty
  | cons o L ih =>
    exact combine Bool.or (hg o (by simp)) (ih fun o' h => hg o' (by simp [h]))

-- A test that is a conjunction over a fixed list of polynomial-time tests is polynomial-time.
private theorem polyAllList {ι : Type} (L : List ι) {g : ι → List Bool → Bool}
    (hg : ∀ o ∈ L, IsPolyTime (g o)) : IsPolyTime fun s => L.all fun o => g o s := by
  induction L with
  | nil => exact combine (fun _ _ => true) polyIsEmpty polyIsEmpty
  | cons o L ih =>
    exact combine Bool.and (hg o (by simp)) (ih fun o' h => hg o' (by simp [h]))

private theorem polyFaceRaw {C : List Bool → List Bool} (hC : IsPolyTime C) (a : Fin 3)
    (s : Bool) : IsPolyTime fun x => faceRaw (C x) a s := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  fin_cases a <;> cases s
  · exact (hC.comp hF).comp hF
  · exact (hC.comp hF).comp hA
  · exact ((hC.comp hA).comp hF).comp hF
  · exact ((hC.comp hA).comp hF).comp hA
  · exact ((hC.comp hA).comp hA).comp hF
  · exact ((hC.comp hA).comp hA).comp hA

private theorem polyShowsRaw (o : Fin 3 × Fin 3 × Bool × Bool) {C T : List Bool → List Bool}
    (hC : IsPolyTime C) (hT : IsPolyTime T) : IsPolyTime fun x => showsRaw o (C x) (T x) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (polyFaceRaw hC _ _) (hT.comp hF))
    (polyNatEq (polyFaceRaw hC _ _) ((hT.comp hA).comp hF)))
    (polyNatEq (polyFaceRaw hC _ _) (((hT.comp hA).comp hA).comp hF)))
    (polyNatEq (polyFaceRaw hC _ _) (((hT.comp hA).comp hA).comp hA))

private theorem polySideRaw (k : Fin 4) : IsPolyTime (sideRaw k) := by
  have hF : IsPolyTime fmFirst := polyFrameMap _ _ _
  have hA : IsPolyTime fmAfter := polyFrameMap _ _ _
  have hN : IsPolyTime fmNorm := polyFrameMap _ _ _
  fin_cases k
  · exact hF.comp hN
  · exact (hA.comp hF).comp hN
  · exact ((hA.comp hA).comp hF).comp hN
  · exact ((hA.comp hA).comp hA).comp hN

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hColors : IsPolyTime fun s => colorsOkRaw (firstFrame s) (afterFrame s) :=
    polyAllList _ fun a _ => combine Bool.and (polyNatLt (polyFaceRaw hA a false) hF)
      (polyNatLt (polyFaceRaw hA a true) hF)
  have hCube : IsPolyTime fun s =>
      cubeOkRaw (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAnyList _ fun o _ => polyShowsRaw o (hA.comp hF) (hA.comp hA)
  have hSides : IsPolyTime fun s =>
      (List.finRange 4).all fun k => countCheck false (sideRaw k (W s)) [true, true] :=
    polyAllList _ fun k _ =>
      (polyPair (hW.comp (polySideRaw k)) (polyConst [true, true])).comp
        (isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq (hX.comp hF) (hX.comp hA)) (polyAllF hColors (hX.comp hF) (hX.comp hA)))
    (polyAll2 (P := fun _ c t => cubeOkRaw c t) hCube (polyConst []) (hX.comp hA) hW)) hSides

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable GeneralizedInstantInsanityInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem length_encode_entries_le (T : Certificate) (m : ℕ)
    (h : ∀ e ∈ T, e.1.size ≤ m ∧ e.2.1.size ≤ m ∧ e.2.2.1.size ≤ m ∧ e.2.2.2.size ≤ m) :
    (bitEncode T).length ≤ T.length * (14 * m + 7) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e T ih =>
    have he := h e (by simp)
    have hT := ih fun e' he' => h e' (by simp [he'])
    have hl : (bitEncode e).length =
        2 * e.1.size + 1 + (2 * e.2.1.size + 1 + (2 * e.2.2.1.size + 1 + e.2.2.2.size)) := by
      change (delimit (encodeNat e.1) ++ (delimit (encodeNat e.2.1) ++
        (delimit (encodeNat e.2.2.1) ++ encodeNat e.2.2.2))).length = _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    change (delimit (bitEncode e) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, hl, List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** The certificate of a stacking of a well-formed instance is at
most `14 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certificateOf_le {x : List Bool} {i : GeneralizedInstantInsanityInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (fb lr : Fin i.2.length → Fin 3)
    (sf sr : Fin i.2.length → Bool) :
    (bitEncode (certificateOf i.2 fb lr sf sr)).length ≤ 14 * (x.length + 1) ^ 2 := by
  obtain ⟨n, cubes⟩ := i
  obtain ⟨hlen, hcol⟩ := hw
  dsimp only at hlen hcol fb lr sf sr ⊢
  have hcx : cubes.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
  have hcol' : ∀ c ∈ cubes, colorsOk n c = true := fun c hc => (colorsOk_iff n c).mpr (hcol c hc)
  have hsz : ∀ (q : Fin cubes.length) a s, (faceColor (cubes.get q) a s).size ≤ x.length :=
    fun q a s => Nat.size_le.mpr ((faceColor_lt (hcol' _ (List.get_mem _ _)) a s).trans
      ((hlen ▸ hcx).trans_lt Nat.lt_two_pow_self))
  have hb := length_encode_entries_le (certificateOf cubes fb lr sf sr) x.length (fun e he => by
    simp only [certificateOf, List.mem_ofFn] at he
    obtain ⟨q, rfl⟩ := he
    exact ⟨hsz q _ _, hsz q _ _, hsz q _ _, hsz q _ _⟩)
  have hT : (certificateOf cubes fb lr sf sr).length ≤ x.length := by
    simpa [certificateOf] using hcx
  have h₁ : (certificateOf cubes fb lr sf sr).length * (14 * x.length + 7) ≤
      x.length * (14 * x.length + 7) := Nat.mul_le_mul_right _ hT
  nlinarith

/-- **GENERALIZED INSTANT INSANITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem generalizedInstantInsanity_mem_NP :
    generalizedInstantInsanityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 14 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GeneralizedInstantInsanityInstance) x with
  | none =>
    simp [generalizedInstantInsanityDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [generalizedInstantInsanityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, fb, lr, sf, sr, hne, h₁, h₂, h₃, h₄⟩
      refine ⟨bitEncode (certificateOf i.2 fb lr sf sr), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hw fb lr sf sr
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hne h₁ h₂ h₃ h₄
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.GeneralizedInstantInsanity
