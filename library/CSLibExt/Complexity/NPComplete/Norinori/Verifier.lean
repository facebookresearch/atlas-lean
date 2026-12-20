/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Board
public import CSLibExt.Complexity.NPComplete.Norinori.Unary
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# Polynomial checks for a ranked Norinori filling

The first two witness frames supply the dimensions in unary. Later frames give a table of
colours and ranks. There is no need to validate the table: the total frame lookups always
define a colour and a rank at each address. We validate the *instance*, including every row
length, and compare labels by their decoded value rather than by bitstring equality.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Verifier

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability Code Board Tile
open BkVPGRecognition (GridAdj)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse renaming Bits → Word
open Cslib.Complexity (isPolyTime_id)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

def height (w : Word) := (firstFrame w).length

def width (w : Word) := (firstFrame (afterFrame w)).length

def within (w : Word) (p : Cell) := p.1 < height w ∧ p.2 < width w

def get (t : Word) (p : Cell) := frameAt (encodeNat p.2) (frameAt (encodeNat p.1) t)

def readLabel (x : Word) (p : Cell) := decodeNat (get x p)

def mark (w : Word) := get (afterFrame (afterFrame w))

def black (w : Word) (p : Cell) := (mark w p).headD false = true

def rank (w : Word) (p : Cell) := (mark w p).tail.length

def lower (x w : Word) (p : Cell) :=
  ∃ q, within w q ∧ GridAdj p q ∧ readLabel x q = readLabel x p ∧ rank w q < rank w p

def shape (x w : Word) :=
  0 < height w ∧ 0 < width w ∧ frameCountEq (encodeNat (height w)) x = true ∧
    ∀ i < height w, frameCountEq (encodeNat (width w)) (frameAt (encodeNat i) x) = true

def connected (x w : Word) :=
  ∀ p, within w p → ∀ q, within w q → readLabel x p = readLabel x q →
    p = q ∨ lower x w p ∨ lower x w q

def partners (w : Word) :=
  ∀ p, within w p → black w p → ∃! q, within w q ∧ GridAdj p q ∧ black w q

def counts (x w : Word) :=
  ∀ p, within w p → Two fun q => within w q ∧ readLabel x q = readLabel x p ∧ black w q

def accepts (x w : Word) := (bitDecode (α := NorinoriInstance) x).isSome = true ∧
  shape x w ∧ connected x w ∧ partners w ∧ counts x w

private def Test (P : Word → Prop) : Prop :=
  ∃ f : Word → Bool, IsPolyTime f ∧ ∀ x, f x = true ↔ P x

namespace Test

variable {P Q : Word → Prop} {f : Word → Bool} {a b : Word → ℕ}

private theorem ofPoly (h : IsPolyTime f) : Test fun x => f x = true :=
  ⟨f, h, fun _ => Iff.rfl⟩

private theorem ofDec [DecidablePred P] (h : IsPolyTime fun x => decide (P x)) : Test P :=
  ⟨_, h, fun _ => decide_eq_true_iff⟩

private theorem and (h : Test P) (k : Test Q) : Test fun x => P x ∧ Q x := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨_, combine Bool.and hf hg, fun x => by rw [Bool.and_eq_true, ef, eg]⟩

private theorem or (h : Test P) (k : Test Q) : Test fun x => P x ∨ Q x := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨_, combine Bool.or hf hg, fun x => by rw [Bool.or_eq_true, ef, eg]⟩

private theorem not (h : Test P) : Test fun x => ¬P x := by
  obtain ⟨f, hf, ef⟩ := h
  refine ⟨_, polyNotB hf, fun x => ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr (ef x)

private theorem imp (h : Test P) (k : Test Q) : Test fun x => P x → Q x := by
  simpa only [imp_iff_not_or] using h.not.or k

private theorem lt (ha : Unary a) (hb : Unary b) : Test fun x => a x < b x := by
  simpa only [decode_encodeNat] using ofDec (polyNatLt ha.enc hb.enc)

-- A successful body emits one bit. An empty concatenation therefore means that there
-- was no witness. The bodies take the original input preceded by a framed unary index.
private theorem someIndex {P : Word → ℕ → Prop} (ha : Unary a)
    (body : Test fun s => P (afterFrame s) (firstFrame s).length) :
    Test fun x => ∃ i < a x, P x i := by
  obtain ⟨f, hf, ef⟩ := body
  let send (x : Word) (i : ℕ) := if f (delimit (zeros i) ++ x) then [true] else []
  have hs : IsPolyTime fun s => send (afterFrame s) (firstFrame s).length := by
    have hh : IsPolyTime fun s => zeros (firstFrame s).length := by
      simpa [zeros, Function.comp_def] using polyFirstFrame.comp (polySize Polynomial.X)
    exact polyIte ((polyPack hh polyAfterFrame).comp hf) (polyConst _) (polyConst _)
  have flat := polyFlatMapRange (n := a) (f := send) ha hs
  refine ⟨_, polyNotB (flat.comp polyIsEmpty), fun x => ?_⟩
  have emit (i) : send x i = [] ↔ ¬P x i := by
    have spec := ef (delimit (zeros i) ++ x)
    simp only [afterFrame_delimit, firstFrame_delimit, zeros, List.length_replicate] at spec
    unfold send zeros
    rw [← spec]
    split <;> rename_i h <;> simp [h]
  have empty (l : Word) : (!l.isEmpty) = true ↔ ¬l = [] := by cases l <;> simp
  simp only [Function.comp_apply, empty, List.flatMap_eq_nil_iff, List.mem_range, emit]
  push Not
  rfl

private theorem everyIndex {P : Word → ℕ → Prop} (ha : Unary a)
    (body : Test fun s => P (afterFrame s) (firstFrame s).length) :
    Test fun x => ∀ i < a x, P x i := by
  simpa using (someIndex (P := fun s i => ¬P s i) ha body.not).not

end Test

private def Coord (p : Word → Cell) := (Unary fun x => (p x).1) ∧ (Unary fun x => (p x).2)

variable {x w f : Word → Word} {p q : Word → Cell}

private theorem Coord.pre (h : Coord p) (hf : IsPolyTime f) : Coord fun t => p (f t) :=
  ⟨hf.comp h.1, hf.comp h.2⟩

private theorem Coord.eq (hp : Coord p) (hq : Coord q) : Test fun t => p t = q t := by
  simpa only [Prod.ext_iff, decode_encodeNat] using
    (Test.ofDec (polyNatEq hp.1.enc hq.1.enc)).and (Test.ofDec (polyNatEq hp.2.enc hq.2.enc))

private theorem Coord.side (hp : Coord p) (hq : Coord q) : Test fun t => GridAdj (p t) (q t) := by
  have next {a : Word → ℕ} (ha : Unary a) : Unary fun t => a t + 1 := by
    simpa only [Unary, zeros, List.replicate_add] using
      StreamScan.polyAppend ha (polyConst (zeros 1))
  have same {a b : Word → ℕ} (ha : Unary a) (hb : Unary b) : Test fun t => a t = b t := by
    simpa only [decode_encodeNat] using Test.ofDec (polyNatEq ha.enc hb.enc)
  have succ {a b : Word → ℕ} (ha : Unary a) (hb : Unary b) :
      Test fun t => a t + 1 = b t ∨ b t + 1 = a t :=
    (same (next ha) hb).or (same (next hb) ha)
  exact ((same hp.1 hq.1).and (succ hp.2 hq.2)).or ((same hp.2 hq.2).and (succ hp.1 hq.1))

private theorem polyHeight (hw : IsPolyTime w) : Unary fun t => height (w t) := by
  simpa [Unary, zeros, height, Function.comp_def] using
    (hw.comp polyFirstFrame).comp (polySize Polynomial.X)

private theorem polyWidth (hw : IsPolyTime w) : Unary fun t => width (w t) :=
  polyHeight (hw.comp polyAfterFrame)

private theorem polyGet (hx : IsPolyTime x) (hp : Coord p) : IsPolyTime fun t => get (x t) (p t) :=
  polyFrameAt hp.2.enc (polyFrameAt hp.1.enc hx)

private theorem polyMark (hw : IsPolyTime w) (hp : Coord p) :
    IsPolyTime fun t => mark (w t) (p t) :=
  polyGet ((hw.comp polyAfterFrame).comp polyAfterFrame) hp

private theorem testBlack (hw : IsPolyTime w) (hp : Coord p) : Test fun t => black (w t) (p t) :=
  Test.ofPoly (polyHead (polyMark hw hp))

private theorem testLabel (hx : IsPolyTime x) (hp : Coord p) (hq : Coord q) :
    Test fun t => readLabel (x t) (p t) = readLabel (x t) (q t) :=
  Test.ofDec (polyNatEq (polyGet hx hp) (polyGet hx hq))

private theorem polyRank (hw : IsPolyTime w) (hp : Coord p) : Unary fun t => rank (w t) (p t) := by
  simpa [Unary, zeros, rank, Function.comp_def] using
    ((polyMark hw hp).comp polyTail).comp (polySize Polynomial.X)

private def Body (P : Word → Cell → Prop) :=
  ∀ {g : Word → Word} {a : Word → Cell}, IsPolyTime g → Coord a → Test fun t => P (g t) (a t)

private theorem anyCell {P : Word → Cell → Prop} (hw : IsPolyTime w) (body : Body P) :
    Test fun t => ∃ a, within (w t) a ∧ P t a := by
  have h := Test.someIndex (a := fun t => height (w t))
    (P := fun t i => ∃ j < width (w t), P t (i, j)) (polyHeight hw)
    (Test.someIndex (P := fun t j => P (afterFrame t) ((firstFrame t).length, j))
      (polyWidth (polyAfterFrame.comp hw))
      (body (polyAfterFrame.comp polyAfterFrame)
        (a := fun t => ((firstFrame (afterFrame t)).length, (firstFrame t).length))
        ⟨polyHeight polyAfterFrame, polyHeight isPolyTime_id⟩))
  convert h using 1
  funext t
  simp only [Prod.exists, within]
  exact propext (by aesop)

private theorem allCells {P : Word → Cell → Prop} (hw : IsPolyTime w) (body : Body P) :
    Test fun t => ∀ a, within (w t) a → P t a := by
  simpa using (anyCell (P := fun t a => ¬P t a) hw (fun h k => (body h k).not)).not

private theorem uniqueCell {P : Word → Cell → Prop} (hw : IsPolyTime w) (body : Body P) :
    Test fun t => ∃! a, within (w t) a ∧ P t a := by
  have h := anyCell (P := fun t a => P t a ∧ ∀ b, within (w t) b → P t b → b = a) hw (by
    intro g a hg ha
    apply (body hg ha).and
    apply allCells (P := fun t b => P (g t) b → b = a t) (hg.comp hw)
    intro f b hf hb
    exact (body (hf.comp hg) hb).imp (hb.eq (ha.pre hf)))
  simpa only [ExistsUnique, and_assoc, and_imp] using h

private theorem twoCells {P : Word → Cell → Prop} (hw : IsPolyTime w) (body : Body P) :
    Test fun t => Two fun a => within (w t) a ∧ P t a := by
  have h := anyCell (P := fun t a => P t a ∧ ∃ b, within (w t) b ∧ a ≠ b ∧ P t b ∧
      ∀ c, within (w t) c → P t c → c = a ∨ c = b) hw (by
    intro g a hg ha
    apply (body hg ha).and
    apply anyCell (P := fun t b => a t ≠ b ∧ P (g t) b ∧
      ∀ c, within (w (g t)) c → P (g t) c → c = a t ∨ c = b) (hg.comp hw)
    intro f b hf hb
    apply ((ha.pre hf).eq hb).not.and
    apply (body (hf.comp hg) hb).and
    apply allCells (P := fun t c => P (g (f t)) c → c = a (f t) ∨ c = b t) ((hf.comp hg).comp hw)
    intro u c hu hc
    exact (body (hu.comp (hf.comp hg)) hc).imp
      ((hc.eq ((ha.pre hf).pre hu)).or (hc.eq (hb.pre hu))))
  convert h using 1
  funext t
  apply propext
  constructor
  · rintro ⟨a, b, hn, ⟨ha, pa⟩, ⟨hb, pb⟩, hc⟩
    exact ⟨a, ha, pa, b, hb, hn, pb, fun c h₁ h₂ => hc c ⟨h₁, h₂⟩⟩
  · rintro ⟨a, ha, pa, b, hb, hn, pb, hc⟩
    exact ⟨a, b, hn, ⟨ha, pa⟩, ⟨hb, pb⟩, fun c h => hc c h.1 h.2⟩

private theorem testLower (hx : IsPolyTime x) (hw : IsPolyTime w) (hp : Coord p) :
    Test fun t => lower (x t) (w t) (p t) := by
  unfold lower
  apply anyCell hw
  intro g b hg hb
  have hw' := hg.comp hw
  exact ((hp.pre hg).side hb).and ((testLabel (hg.comp hx) hb (hp.pre hg)).and
    (Test.lt (polyRank hw' hb) (polyRank hw' (hp.pre hg))))

private theorem testConnected (hx : IsPolyTime x) (hw : IsPolyTime w) :
    Test fun t => connected (x t) (w t) := by
  unfold connected
  apply allCells hw
  intro g a hg ha
  apply allCells (hg.comp hw)
  intro f b hf hb
  have x' := (hf.comp hg).comp hx
  have w' := (hf.comp hg).comp hw
  have a' := ha.pre hf
  exact (testLabel x' a' hb).imp ((a'.eq hb).or
    ((testLower x' w' a').or (testLower x' w' hb)))

private theorem testPartners (hw : IsPolyTime w) : Test fun t => partners (w t) := by
  unfold partners
  apply allCells hw
  intro g a hg ha
  apply (testBlack (hg.comp hw) ha).imp
  apply uniqueCell (hg.comp hw)
  intro f b hf hb
  exact ((ha.pre hf).side hb).and (testBlack ((hf.comp hg).comp hw) hb)

private theorem testCounts (hx : IsPolyTime x) (hw : IsPolyTime w) :
    Test fun t => counts (x t) (w t) := by
  unfold counts
  apply allCells hw
  intro g a hg ha
  apply twoCells (hg.comp hw)
  intro f b hf hb
  exact (testLabel ((hf.comp hg).comp hx) hb (ha.pre hf)).and
    (testBlack ((hf.comp hg).comp hw) hb)

private theorem testShape (hx : IsPolyTime x) (hw : IsPolyTime w) :
    Test fun t => shape (x t) (w t) := by
  have hh := polyHeight hw
  have hk := polyWidth hw
  have zero : Unary fun _ => 0 := polyConst []
  refine (Test.lt zero hh).and ((Test.lt zero hk).and
    ((Test.ofPoly (polyFrameCountEq hh.enc hx)).and ?_))
  apply Test.everyIndex hh
  exact Test.ofPoly (polyFrameCountEq (polyAfterFrame.comp hk.enc)
    (polyFrameAt (polyHeight isPolyTime_id).enc (polyAfterFrame.comp hx)))

private theorem testAccepts (hx : IsPolyTime x) (hw : IsPolyTime w) :
    Test fun t => accepts (x t) (w t) :=
  (Test.ofPoly (polyDecodable_list (polyDecodable_list polyDecodable_nat) x hx)).and
    ((testShape hx hw).and ((testConnected hx hw).and ((testPartners hw).and (testCounts hx hw))))

open StreamScan MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
theorem polyVerify : ∃ f : Word × Word → Bool, IsPolyTime f ∧
    ∀ x w, f (x, w) = true ↔ accepts x w := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  obtain ⟨f, hf, spec⟩ := testAccepts (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨fun p => f (bitEncode p), polyFromRaw hf (fun _ => rfl), fun x w => ?_⟩
  simpa only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode] using
    spec (bitEncode (x, w))

end MetaMathlibExt.Complexity.NPComplete.Norinori.Verifier
