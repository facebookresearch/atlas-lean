/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Nat

/-!
# CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS belongs to NP

The instance encodes the number of variables in binary. The certificate records the instruction
count, a list of reserved second bytes and its length, a slack value, and a table of rows.
Each row gives an instruction index, the locations of the instruction and its target, and a
distance witness.

The verifier checks row coverage, pairwise consistency, memory capacity and instruction spans.
It uses loops over frames and binary addition on the raw fields, including noncanonical encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Input := CodeGenerationUnfixedVariableLocationsInstance

/-! ### The certificate and the local consistency tests -/

-- Instruction count, reserved count, slack, reserved bytes, and rows. A row contains the
-- index, instruction location, target location, and distance witness.
private abbrev Cert := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)

private def refAt (i : Input) (k : ℕ) := i.2.1.getD k (0, 0)

private def compatible (i : Input) (r s : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (r.1 < s.1 → r.2.1 < s.2.1) ∧
  (r.2.1 = s.2.2.1 ↔ (0, r.1) = refAt i s.1) ∧
  (r.2.2.1 = s.2.2.1 ↔ refAt i r.1 = refAt i s.1)

private def rowOk (i : Input) (w : Cert) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (r.1 + 1 = w.1 ∨ ∃ s ∈ w.2.2.2.2, r.1 + 1 = s.1) ∧
  (1 ≤ r.2.1 ∧ r.2.1 ≤ i.2.2.2) ∧ (1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ i.2.2.2) ∧
  (∀ l ∈ w.2.2.2.1, ¬ r.2.1 = l ∧ ¬ r.2.2.1 = l) ∧
  ((r.2.2.2 < i.2.2.1 ∧ (r.2.1 + r.2.2.2 = r.2.2.1 ∨ r.2.2.1 + r.2.2.2 = r.2.1)) ∨
    ∃ l ∈ w.2.2.2.1, r.2.1 + 1 = l) ∧
  ∀ s ∈ w.2.2.2.2, compatible i r s

private def valid (i : Input) (w : Cert) : Prop :=
  i.2.1.length = w.1 ∧ w.2.2.2.1.length = w.2.1 ∧
  w.1 + i.1 + w.2.1 + w.2.2.1 = i.2.2.2 ∧
  (∀ l ∈ w.2.2.2.1, l ≤ i.2.2.2) ∧
  (w.1 = 0 ∨ ∃ r ∈ w.2.2.2.2, r.1 = 0) ∧
  (∀ e ∈ i.2.1, (e.1 = 0 ∧ e.2 < w.1) ∨ (e.1 = 1 ∧ e.2 < i.1)) ∧
  0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ ∀ r ∈ w.2.2.2.2, rowOk i w r

/-! ### The verifier on raw bit strings

The first frame of the context holds the instance; its tail holds the certificate. A loop
can pass a smaller context, e.g. just the target list and the current row for `compareRows`.
The projections below decode only natural-number fields and support noncanonical encodings.
-/

private def rowValues (r : Bits) : ℕ × ℕ × ℕ × ℕ :=
  (decodeNat (firstFrame r), decodeNat (firstFrame (afterFrame r)),
    decodeNat (firstFrame (afterFrame (afterFrame r))),
    decodeNat (afterFrame (afterFrame (afterFrame r))))

private theorem rowValues_eq {r : Bits} {a : ℕ × ℕ × ℕ × ℕ} (h : bitDecode r = some a) :
    rowValues r = a := by
  obtain ⟨hk, h'⟩ := decode_pair_fields h
  obtain ⟨hp, h'⟩ := decode_pair_fields h'
  obtain ⟨hq, hd⟩ := decode_pair_fields h'
  exact Prod.ext (Option.some.inj hk) (Prod.ext (Option.some.inj hp)
    (Prod.ext (Option.some.inj hq) (Option.some.inj hd)))

private def targetBits (g r : Bits) : Bits :=
  if frameLt (firstFrame r) g then frameAt (firstFrame r) g else bitEncode ((0, 0) : ℕ × ℕ)

private def targetValues (g r : Bits) : ℕ × ℕ :=
  (decodeNat (firstFrame (targetBits g r)), decodeNat (afterFrame (targetBits g r)))

private theorem targetValues_eq {g : Bits} {i : Input} (hg : bitDecode g = some i.2.1)
    (r : Bits) : targetValues g r = refAt i (rowValues r).1 := by
  have h : bitDecode (targetBits g r) = some (refAt i (rowValues r).1) := by
    simp only [targetBits, refAt, rowValues, frameLt_decode hg, decide_eq_true_eq]
    split
    next h => rw [List.getD_eq_getElem _ _ h]; exact frameAt_decode hg h
    next h => rw [List.getD_eq_default _ _ (not_lt.mp h)]; exact bitDecode_bitEncode _
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

private def compareRows (c s : Bits) : Bool :=
  let r := rowValues (afterFrame c)
  let u := rowValues s
  let a := targetValues (firstFrame c) (afterFrame c)
  let b := targetValues (firstFrame c) s
  (!decide (r.1 < u.1) || decide (r.2.1 < u.2.1)) &&
    (decide (r.2.1 = u.2.2.1) == (decide (0 = b.1) && decide (r.1 = b.2))) &&
    (decide (r.2.2.1 = u.2.2.1) == (decide (a.1 = b.1) && decide (a.2 = b.2)))

private theorem polyCompareRows : IsPolyTime fun s =>
    compareRows (firstFrame s) (afterFrame s) := by
  have g := polyFirstFrame.comp polyFirstFrame
  have r := polyFirstFrame.comp polyAfterFrame
  have u := polyAfterFrame
  have k := r.comp polyFirstFrame
  have j := u.comp polyFirstFrame
  have p := (r.comp polyAfterFrame).comp polyFirstFrame
  have q := ((r.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have v := ((u.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have a := polyIte (polyFrameLt k g) (polyFrameAt k g) (polyConst (bitEncode ((0, 0) : ℕ × ℕ)))
  have b := polyIte (polyFrameLt j g) (polyFrameAt j g) (polyConst (bitEncode ((0, 0) : ℕ × ℕ)))
  have ord := combine Bool.or (polyNotB (polyNatLt k j))
    (polyNatLt p ((u.comp polyAfterFrame).comp polyFirstFrame))
  have inst := combine Bool.and (polyNatEq (polyConst (encodeNat 0)) (b.comp polyFirstFrame))
    (polyNatEq k (b.comp polyAfterFrame))
  have same := combine Bool.and (polyNatEq (a.comp polyFirstFrame) (b.comp polyFirstFrame))
    (polyNatEq (a.comp polyAfterFrame) (b.comp polyAfterFrame))
  exact combine Bool.and (combine Bool.and ord (combine (· == ·) (polyNatEq p v) inst))
    (combine (· == ·) (polyNatEq q v) same)

private theorem compareRows_eq {g r s : Bits} {i : Input} (hg : bitDecode g = some i.2.1) :
    compareRows (delimit g ++ r) s = true ↔ compatible i (rowValues r) (rowValues s) := by
  simp only [compareRows, firstFrame_delimit, afterFrame_delimit, targetValues_eq (i := i) hg,
    compatible, Prod.ext_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not]
  rw [Bool.eq_iff_iff (b := _ && _), Bool.eq_iff_iff (b := _ && _)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, ← imp_iff_not_or]

private def checkRow (c r : Bits) : Bool :=
  let i := firstFrame c
  let w := afterFrame c
  let g := firstFrame (afterFrame i)
  let bm := afterFrame (afterFrame i)
  let M := decodeNat (afterFrame bm)
  let rest := afterFrame (afterFrame (afterFrame w))
  let ls := firstFrame rest
  let rs := afterFrame rest
  let a := rowValues r
  let p := a.2.1
  let q := a.2.2.1
  let d := a.2.2.2
  (decide (a.1 + 1 = decodeNat (firstFrame w)) ||
    anyF (fun k s => decide (decodeNat k + 1 = decodeNat (firstFrame s))) (firstFrame r) rs) &&
  (decide (0 < p) && !decide (M < p)) && (decide (0 < q) && !decide (M < q)) &&
  allF (fun u l => !decide ((rowValues u).2.1 = decodeNat l) &&
    !decide ((rowValues u).2.2.1 = decodeNat l)) r ls &&
  ((decide (d < decodeNat (firstFrame bm)) && (decide (p + d = q) || decide (q + d = p))) ||
    anyF (fun u l => decide (decodeNat u + 1 = decodeNat l)) (firstFrame (afterFrame r)) ls) &&
  allF compareRows (delimit g ++ r) rs

private theorem polyCheckRow : IsPolyTime fun s => checkRow (firstFrame s) (afterFrame s) := by
  have i := polyFirstFrame.comp polyFirstFrame
  have w := polyFirstFrame.comp polyAfterFrame
  have g := (i.comp polyAfterFrame).comp polyFirstFrame
  have bm := (i.comp polyAfterFrame).comp polyAfterFrame
  have m := bm.comp polyAfterFrame
  have rest := ((w.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have ls := rest.comp polyFirstFrame
  have rs := rest.comp polyAfterFrame
  have r := polyAfterFrame
  have k := r.comp polyFirstFrame
  have p := (r.comp polyAfterFrame).comp polyFirstFrame
  have q := ((r.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have d := ((r.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have one := polyConst (encodeNat 1)
  have zero := polyConst (encodeNat 0)
  have next := polyNatEq (polyEncodeAdd polyFirstFrame one) (polyAfterFrame.comp polyFirstFrame)
  have succ := polyNatEq (polyEncodeAdd polyFirstFrame one) polyAfterFrame
  have last := polyNatEq (polyEncodeAdd k one) (w.comp polyFirstFrame)
  have pq := polyNatEq (polyEncodeAdd p d) q
  have qp := polyNatEq (polyEncodeAdd q d) p
  simp only [decode_encodeNat] at next succ last pq qp
  have step := combine Bool.or last (polyAnyF
    (P := fun a b => decide (decodeNat a + 1 = decodeNat (firstFrame b))) next k rs)
  have boundP := combine Bool.and (polyNatLt zero p) (polyNotB (polyNatLt m p))
  have boundQ := combine Bool.and (polyNatLt zero q) (polyNotB (polyNatLt m q))
  have free := polyAllF (P := fun u l => !decide ((rowValues u).2.1 = decodeNat l) &&
    !decide ((rowValues u).2.2.1 = decodeNat l))
    (combine Bool.and (polyNotB (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp
      polyFirstFrame) polyAfterFrame)) (polyNotB (polyNatEq
        (((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
        polyAfterFrame))) r ls
  have span := combine Bool.or (combine Bool.and (polyNatLt d (bm.comp polyFirstFrame))
    (combine Bool.or pq qp)) (polyAnyF (P := fun a b => decide (decodeNat a + 1 = decodeNat b))
      succ p ls)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and step boundP) boundQ) free) span)
    (polyAllF (P := compareRows) polyCompareRows (polyPack g r) rs)

private theorem checkRow_eq {x w r : Bits} {i : Input} {c : Cert} {a : ℕ × ℕ × ℕ × ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) (hr : bitDecode r = some a) :
    checkRow (delimit x ++ w) r = true ↔ rowOk i c a := by
  classical
  obtain ⟨hg, hbm⟩ := decode_pair_fields (decode_pair_fields hx).2
  obtain ⟨hb, hm⟩ := decode_pair_fields hbm
  obtain ⟨hn, hrest⟩ := decode_pair_fields hw
  obtain ⟨hl, hs⟩ := decode_pair_fields (decode_pair_fields (decode_pair_fields hrest).2).2
  have hb' : decodeNat (firstFrame (afterFrame (afterFrame x))) = i.2.2.1 := Option.some.inj hb
  have hm' : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 := Option.some.inj hm
  have hn' : decodeNat (firstFrame w) = c.1 := Option.some.inj hn
  have ha := rowValues_eq hr
  have hk : decodeNat (firstFrame r) = a.1 := congrArg Prod.fst ha
  have hp : decodeNat (firstFrame (afterFrame r)) = a.2.1 := congrArg (·.2.1) ha
  simp only [checkRow, firstFrame_delimit, afterFrame_delimit]
  rw [anyF_decode (Q := fun b => decide (a.1 + 1 = b.1)) hs (by
        intro s b h
        have he : decodeNat (firstFrame s) = b.1 := congrArg Prod.fst (rowValues_eq h)
        simp only [hk, he]),
      allF_decode (Q := fun l => !decide (a.2.1 = l) && !decide (a.2.2.1 = l)) hl (by
        intro u l h
        simp only [ha, show decodeNat u = l from Option.some.inj h]),
      anyF_decode (Q := fun l => decide (a.2.1 + 1 = l)) hl (by
        intro u l h
        simp only [hp, show decodeNat u = l from Option.some.inj h]),
      allF_decode (Q := fun b => decide (compatible i a b)) hs (by
        intro s b h
        rw [Bool.eq_iff_iff, compareRows_eq (i := i) hg, ha, rowValues_eq h, decide_eq_true_eq])]
  simp only [rowOk, ha, hb', hm', hn', Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    and_assoc]
  rfl

private def validTarget (mn e : Bits) : Bool :=
  let tag := decodeNat (firstFrame e)
  let j := decodeNat (afterFrame e)
  (decide (tag = 0) && decide (j < decodeNat (afterFrame mn))) ||
    (decide (tag = 1) && decide (j < decodeNat (firstFrame mn)))

private def checkTable (x w : Bits) : Bool :=
  let m := firstFrame x
  let g := firstFrame (afterFrame x)
  let bm := afterFrame (afterFrame x)
  let M := afterFrame bm
  let n := firstFrame w
  let t := firstFrame (afterFrame w)
  let slack := firstFrame (afterFrame (afterFrame w))
  let rest := afterFrame (afterFrame (afterFrame w))
  let ls := firstFrame rest
  let rs := afterFrame rest
  frameCountEq n g && frameCountEq t ls &&
    decide (decodeNat n + decodeNat m + decodeNat t + decodeNat slack = decodeNat M) &&
    allF (fun b l => !decide (decodeNat b < decodeNat l)) M ls &&
    (decide (decodeNat n = 0) || anyF (fun _ r => decide (decodeNat (firstFrame r) = 0)) [] rs) &&
    allF validTarget (delimit m ++ n) g && decide (0 < decodeNat (firstFrame bm)) &&
    decide (0 < decodeNat M) && allF checkRow (delimit x ++ w) rs

private theorem polyCheckTable {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkTable (X s) (W s) := by
  have m := hx.comp polyFirstFrame
  have g := (hx.comp polyAfterFrame).comp polyFirstFrame
  have bm := (hx.comp polyAfterFrame).comp polyAfterFrame
  have M := bm.comp polyAfterFrame
  have n := hw.comp polyFirstFrame
  have t := (hw.comp polyAfterFrame).comp polyFirstFrame
  have slack := ((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have rest := ((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have ls := rest.comp polyFirstFrame
  have rs := rest.comp polyAfterFrame
  have zero := polyConst (encodeNat 0)
  have count := combine Bool.and (polyFrameCountEq n g) (polyFrameCountEq t ls)
  have cap := polyNatEq (polyEncodeAdd (polyEncodeAdd (polyEncodeAdd n m) t) slack) M
  simp only [decode_encodeNat] at cap
  have room := polyAllF (P := fun b l => !decide (decodeNat b < decodeNat l))
    (polyNotB (polyNatLt polyFirstFrame polyAfterFrame)) M ls
  have tag := polyAfterFrame.comp polyFirstFrame
  have index := polyAfterFrame.comp polyAfterFrame
  have start := combine Bool.or (polyNatEq n zero) (polyAnyF
    (P := fun _ r => decide (decodeNat (firstFrame r) = 0)) (polyNatEq tag zero) (polyConst []) rs)
  have refs := polyAllF (P := validTarget) (combine Bool.or
    (combine Bool.and (polyNatEq tag zero) (polyNatLt index (polyFirstFrame.comp polyAfterFrame)))
    (combine Bool.and (polyNatEq tag (polyConst (encodeNat 1)))
      (polyNatLt index (polyFirstFrame.comp polyFirstFrame)))) (polyPack m n) g
  have head := combine Bool.and (combine Bool.and (combine Bool.and count cap) room) start
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and head refs)
    (polyNatLt zero (bm.comp polyFirstFrame))) (polyNatLt zero M))
    (polyAllF (P := checkRow) polyCheckRow (polyPack hx hw) rs)

private theorem checkTable_eq {x w : Bits} {i : Input} {c : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : checkTable x w = true ↔ valid i c := by
  classical
  obtain ⟨hm, hg'⟩ := decode_pair_fields hx
  obtain ⟨hg, hbm⟩ := decode_pair_fields hg'
  obtain ⟨hb, hM⟩ := decode_pair_fields hbm
  obtain ⟨hn, ht'⟩ := decode_pair_fields hw
  obtain ⟨ht, hd'⟩ := decode_pair_fields ht'
  obtain ⟨hd, hrest⟩ := decode_pair_fields hd'
  obtain ⟨hl, hs⟩ := decode_pair_fields hrest
  have m : decodeNat (firstFrame x) = i.1 := Option.some.inj hm
  have b : decodeNat (firstFrame (afterFrame (afterFrame x))) = i.2.2.1 := Option.some.inj hb
  have M : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 := Option.some.inj hM
  have n : decodeNat (firstFrame w) = c.1 := Option.some.inj hn
  have t : decodeNat (firstFrame (afterFrame w)) = c.2.1 := Option.some.inj ht
  have d : decodeNat (firstFrame (afterFrame (afterFrame w))) = c.2.2.1 := Option.some.inj hd
  unfold checkTable
  dsimp only
  rw [frameCountEq_decode hg, frameCountEq_decode hl,
      allF_decode (Q := fun l => !decide (i.2.2.2 < l)) hl (by
        intro u l hu
        simp only [M, show decodeNat u = l from Option.some.inj hu]),
      anyF_decode (Q := fun a => decide (a.1 = 0)) hs (by
        intro r a hr
        have he : decodeNat (firstFrame r) = a.1 := congrArg Prod.fst (rowValues_eq hr)
        simp only [he]),
      allF_decode (Q := fun e => (decide (e.1 = 0) && decide (e.2 < c.1)) ||
        (decide (e.1 = 1) && decide (e.2 < i.1))) hg (by
        intro v e hv
        obtain ⟨h, k⟩ := decode_pair_fields hv
        simp only [validTarget, firstFrame_delimit, afterFrame_delimit, m, n,
          show decodeNat (firstFrame v) = e.1 from Option.some.inj h,
          show decodeNat (afterFrame v) = e.2 from Option.some.inj k]),
      allF_decode (Q := fun a => decide (rowOk i c a)) hs (by
        intro r a hr
        rw [Bool.eq_iff_iff, checkRow_eq hx hw hr, decide_eq_true_eq])]
  simp only [valid, m, b, M, n, t, d, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    and_assoc]

private def verifyLayout (z : Bits × Bits) : Bool :=
  (bitDecode (α := Input) z.1).isSome && (bitDecode (α := Cert) z.2).isSome && checkTable z.1 z.2

private theorem polyVerifyLayout : IsPolyTime verifyLayout := by
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have inst : PolyDecodable Input :=
    polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list pair) pair)
  have rows := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat pair))
  have cert : PolyDecodable Cert := polyDecodable_prod nat (polyDecodable_prod nat
    (polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list nat) rows)))
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have h := combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) (polyCheckTable x w)
  refine polyFromRaw h fun z => ?_
  rw [show bitEncode z = delimit (bitEncode z.1) ++ bitEncode z.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifyLayout]

/-! ### Extending the locations of the instructions and their targets -/

private abbrev Instr (i : Input) := Fin i.2.1.length
private abbrev Item (i : Input) := Instr i ⊕ Fin i.1

private def key {i : Input} : Item i → ℕ × ℕ
  | .inl k => (0, k.val)
  | .inr j => (1, j.val)

private theorem key_injective (i : Input) : Function.Injective (key (i := i)) := by
  rintro (a | a) (b | b) <;> simp [key, Fin.ext_iff]

private theorem targets {i : Input} (hw : WellFormed i) :
    ∃ t : Instr i → Item i, (∀ k, key (t k) = refAt i k.val) ∧
      ∀ f k, targetLocation i f k = f (t k) := by
  have h : ∀ k : Instr i, ∃ y : Item i, key y = refAt i k.val ∧
      ∀ f, targetLocation i f k = f y := by
    intro k
    unfold refAt
    rw [List.getD_eq_getElem _ _ k.isLt]
    rcases hw.1 _ (List.getElem_mem (l := i.2.1) k.isLt) with ⟨h, hj⟩ | ⟨h, hj⟩
    · exact ⟨.inl ⟨_, hj⟩, Prod.ext h.symm rfl, fun f => by simp [targetLocation, h, hj]⟩
    · exact ⟨.inr ⟨_, hj⟩, Prod.ext h.symm rfl, fun f => by simp [targetLocation, h, hj]⟩
  choose t ht he using h
  exact ⟨t, ht, fun f k => he k f⟩

-- Repeated occurrences of the same item must receive the same byte, and conversely.
private theorem extendLocations {α β ι : Type} [Fintype α] [Fintype β]
    (hcard : Fintype.card α ≤ Fintype.card β) (u : ι → α) (v : ι → β)
    (he : ∀ x y, v x = v y ↔ u x = u y) :
    ∃ f : α ↪ β, ∀ x, f (u x) = v x := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let j : Set.range u → ι := fun z => z.property.choose
  have hj (z : Set.range u) : u (j z) = z.val := z.property.choose_spec
  have hv : Function.Injective (fun z => v (j z)) := by
    intro x y h
    exact Subtype.ext ((hj x).symm.trans (((he _ _).mp h).trans (hj y)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun z : Set.range u => g z.val)
    (fun z => v (j z)) (g.injective.comp Subtype.val_injective) hv
  refine ⟨g.trans σ.toEmbedding, fun x => ?_⟩
  exact (hσ ⟨u x, x, rfl⟩).trans ((he _ _).mpr (hj ⟨u x, x, rfl⟩))

private theorem sound {i : Input} {w : Cert} (h : valid i w) :
    WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFeasible i := by
  classical
  obtain ⟨hn, hl, hsize, hmax, hstart, hg, hb, hm, hr⟩ := h
  have hw : WellFormed i := ⟨by simpa only [hn] using hg, hb, hm⟩
  obtain ⟨t, ht, htloc⟩ := targets hw
  -- Every index is reached, even if the rows are out of order.
  have covers : ∀ k < w.1, ∃ r ∈ w.2.2.2.2, r.1 = k := by
    intro k hk
    induction k with
    | zero => exact hstart.resolve_left (by omega)
    | succ k ih =>
      obtain ⟨r, hmem, he⟩ := ih (by omega)
      obtain ⟨s, hs, hs'⟩ := (hr r hmem).1.resolve_left (by omega)
      exact ⟨s, hs, by omega⟩
  -- Choose one row per instruction. The pairwise checks make the locations of the
  -- instructions and their targets a partial injection.
  choose a ha hk using fun k : Instr i => covers k.val (hn ▸ k.isLt)
  have ok (k : Instr i) := hr _ (ha k)
  let p (k : Instr i) := (a k).2.1
  let q (k : Instr i) := (a k).2.2.1
  have pair (k j : Instr i) : (k < j → p k < p j) ∧
      (p k = q j ↔ Sum.inl k = t j) ∧ (q k = q j ↔ t k = t j) := by
    have hpair := (ok k).2.2.2.2.2 _ (ha j)
    unfold compatible at hpair
    rw [hk k, hk j, ← ht k, ← ht j] at hpair
    have hkey : key (i := i) (.inl k) = key (t j) ↔ Sum.inl k = t j :=
      (key_injective i).eq_iff
    exact ⟨hpair.1, hpair.2.1.trans hkey,
      hpair.2.2.trans (key_injective i).eq_iff⟩
  have hmono : StrictMono p := fun k j hkj => (pair k j).1 hkj
  -- The instruction, variable and reserved byte counts plus slack equal the memory size.
  -- Removing the reserved second bytes leaves enough slots for every instruction and variable.
  let slots := Finset.Icc 1 i.2.2.2 \ w.2.2.2.1.toFinset
  have card : Fintype.card (Item i) ≤ Fintype.card ↥slots := by
    have bound := Finset.le_card_sdiff w.2.2.2.1.toFinset (Finset.Icc 1 i.2.2.2)
    rw [Nat.card_Icc] at bound
    have := w.2.2.2.1.toFinset_card_le
    simp only [Item, Instr, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, slots]
    omega
  have hp (k : Instr i) : p k ∈ slots := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (ok k).2.1, fun hmem => ?_⟩
    exact ((ok k).2.2.2.1 _ (List.mem_toFinset.mp hmem)).1 rfl
  have hq (k : Instr i) : q k ∈ slots := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (ok k).2.2.1, fun hmem => ?_⟩
    exact ((ok k).2.2.2.1 _ (List.mem_toFinset.mp hmem)).2 rfl
  let u : Instr i ⊕ Instr i → Item i := Sum.elim Sum.inl t
  let v : Instr i ⊕ Instr i → ↥slots :=
    Sum.elim (fun k => ⟨p k, hp k⟩) (fun k => ⟨q k, hq k⟩)
  have he : ∀ x y, v x = v y ↔ u x = u y := by
    rintro (k | k) (j | j) <;> rw [Subtype.ext_iff]
    · change p k = p j ↔ (Sum.inl k : Item i) = Sum.inl j
      simp only [hmono.injective.eq_iff, Sum.inl.injEq]
    · exact (pair k j).2.1
    · exact eq_comm.trans ((pair j k).2.1.trans eq_comm)
    · exact (pair k j).2.2
  -- A permutation of the available slots extends the partial injection to all variables.
  obtain ⟨g, hloc⟩ := extendLocations card u v he
  let f : Item i → ℕ := fun x => (g x).val
  have hf (k : Instr i) : f (.inl k) = p k := congrArg Subtype.val (hloc (.inl k))
  have hft (k : Instr i) : targetLocation i f k = q k :=
    (htloc f k).trans (congrArg Subtype.val (hloc (.inr k)))
  refine ⟨hw, f, fun x => Finset.mem_Icc.mp (Finset.mem_sdiff.mp (g x).property).1,
    Subtype.val_injective.comp g.injective, fun k j hkj => ?_, fun k => ?_⟩
  · rw [hf, hf]
    exact hmono hkj
  rw [hf, hft]
  rcases (ok k).2.2.2.2.1 with ⟨hd, hd'⟩ | ⟨l, hl', heq⟩
  · left
    dsimp [p, q]
    omega
  · right
    change p k + 1 = l at heq
    rw [heq]
    refine ⟨hmax _ hl', ?_⟩
    rintro ⟨x, rfl⟩
    exact (Finset.mem_sdiff.mp (g x).property).2 (List.mem_toFinset.mpr hl')

/-! ### Producing a short certificate -/

private theorem rowBound (rs : List (ℕ × ℕ × ℕ × ℕ)) (M : ℕ)
    (h : ∀ r ∈ rs, r.1 ≤ M ∧ r.2.1 ≤ M ∧ r.2.2.1 ≤ M ∧ r.2.2.2 ≤ M) :
    (bitEncode rs).length ≤ rs.length * (14 * M.size + 7) := by
  induction rs with
  | nil => simp [show bitEncode ([] : List (ℕ × ℕ × ℕ × ℕ)) = [] from rfl]
  | cons r rs ih =>
    obtain ⟨ha, hb, hc, hd⟩ := h r List.mem_cons_self
    have htail := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    have hr : bitEncode r = delimit (bitEncode r.1) ++
        (delimit (bitEncode r.2.1) ++ (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2)) := rfl
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    simp only [hr, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons]
    rw [Nat.succ_mul rs.length]
    have := Nat.size_le_size ha
    have := Nat.size_le_size hb
    have := Nat.size_le_size hc
    have := Nat.size_le_size hd
    omega

private theorem certBound {i : Input} {x : Bits} (hx : bitDecode x = some i)
    (n t s : ℕ) (ls : List ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ))
    (hn : n = i.2.1.length) (hl : ls.length ≤ n) (hr : rs.length = n)
    (hc : n + i.1 + t + s = i.2.2.2) (hb : ∀ l ∈ ls, l ≤ i.2.2.2)
    (ha : ∀ r ∈ rs, r.1 ≤ i.2.2.2 ∧ r.2.1 ≤ i.2.2.2 ∧ r.2.2.1 ≤ i.2.2.2 ∧
      r.2.2.2 ≤ i.2.2.2) :
    (bitEncode (n, t, s, ls, rs)).length ≤ 40 * (x.length + 1) ^ 2 := by
  have hlen : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hsize : i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨_, y, rfl, _, hy⟩ := decoded_pair_parts hx
    obtain ⟨_, z, rfl, _, hz⟩ := decoded_pair_parts hy
    obtain ⟨_, p, rfl, _, hp⟩ := decoded_pair_parts hz
    have hm : decodeNat p = i.2.2.2 := Option.some.inj hp
    have hh := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hm,
      BinaryNatEncoding.length_encodeNat] at hh
    simp only [List.length_append]
    omega
  have hls := list_nat_encode_length_le ls i.2.2.2.size (fun a h => Nat.size_le_size (hb a h))
  have hrs := rowBound rs i.2.2.2 ha
  have hns := Nat.size_le_size (show n ≤ i.2.2.2 by omega)
  have hts := Nat.size_le_size (show t ≤ i.2.2.2 by omega)
  have hss := Nat.size_le_size (show s ≤ i.2.2.2 by omega)
  have h₁ := Nat.mul_le_mul (show ls.length ≤ x.length by omega)
    (show 2 * i.2.2.2.size + 1 ≤ 2 * (x.length + 1) + 1 by omega)
  have h₂ := Nat.mul_le_mul (show rs.length ≤ x.length by omega)
    (show 14 * i.2.2.2.size + 7 ≤ 14 * (x.length + 1) + 7 by omega)
  change (delimit (bitEncode n) ++ (delimit (bitEncode t) ++ (delimit (bitEncode s) ++
    (delimit (bitEncode ls) ++ bitEncode rs)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete {i : Input} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CodeGenerationUnfixedVariableLocationsFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 40 * (x.length + 1) ^ 2 ∧ valid i w := by
  classical
  obtain ⟨f, bounds, inj, mono, span⟩ := hf
  obtain ⟨t, ht, htloc⟩ := targets hw
  let p (k : Instr i) := f (.inl k)
  let q (k : Instr i) := f (t k)
  let row (k : Instr i) : ℕ × ℕ × ℕ × ℕ := (k.val, p k, q k, ((p k : ℤ) - q k).natAbs)
  let bytes := Finset.univ.image (fun k : Instr i => p k + 1)
  let free := bytes.filter fun l => l ≤ i.2.2.2 ∧ l ∉ Set.range f
  have hfree (l : ℕ) (hl : l ∈ free.toList) : l ≤ i.2.2.2 ∧ l ∉ Set.range f :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hl)).2
  have hfew : free.card ≤ i.2.1.length := by
    calc
      free.card ≤ bytes.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Instr i)).card := Finset.card_image_le
      _ = i.2.1.length := by simp [Instr]
  have hcap : i.2.1.length + i.1 + free.card ≤ i.2.2.2 := by
    let used := Finset.univ.image f
    have hdis : Disjoint used free := by
      apply Finset.disjoint_left.mpr
      intro l hl hl'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl
      exact (Finset.mem_filter.mp hl').2.2 ⟨k, rfl⟩
    have sub : used ∪ free ⊆ Finset.Icc 1 i.2.2.2 := by
      intro l hl
      apply Finset.mem_Icc.mpr
      rcases Finset.mem_union.mp hl with h | h
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
        exact bounds k
      obtain ⟨hmem, hle, _⟩ := Finset.mem_filter.mp h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨Nat.succ_pos _, hle⟩
    have := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Icc] at this
    simpa [used, Finset.card_image_of_injective _ inj, Item, Instr] using this
  let s := i.2.2.2 - (i.2.1.length + i.1 + free.card)
  have hsum : i.2.1.length + i.1 + free.card + s = i.2.2.2 := Nat.add_sub_of_le hcap
  refine ⟨(i.2.1.length, free.card, s, free.toList, List.ofFn row), ?_, rfl,
    Finset.length_toList _, hsum, fun l hl => (hfree l hl).1, ?_, hw.1, hw.2.1, hw.2.2, ?_⟩
  · refine certBound hx _ _ _ _ _ rfl (by simpa using hfew) List.length_ofFn hsum
      (fun l hl => (hfree l hl).1) ?_
    intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    have hp : p k ≤ i.2.2.2 := (bounds _).2
    have hq : q k ≤ i.2.2.2 := (bounds _).2
    dsimp only [row]
    exact ⟨by omega, hp, hq, by omega⟩
  · by_cases hz : i.2.1.length = 0
    · exact .inl hz
    · let k : Instr i := ⟨0, Nat.pos_of_ne_zero hz⟩
      exact .inr ⟨row k, List.mem_ofFn.mpr ⟨k, rfl⟩, rfl⟩
  · intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨?_, bounds _, bounds _, ?_, ?_, ?_⟩
    · by_cases hk : k.val + 1 = i.2.1.length
      · exact .inl hk
      let j : Instr i := ⟨k.val + 1, by omega⟩
      exact .inr ⟨row j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
    · intro l hl
      exact ⟨fun he => (hfree l hl).2 ⟨.inl k, he⟩, fun he => (hfree l hl).2 ⟨t k, he⟩⟩
    · have hk := span k
      rw [htloc f k] at hk
      rcases hk with hd | hd
      · left
        refine ⟨hd, ?_⟩
        dsimp only [row]
        omega
      · exact .inr ⟨p k + 1, Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hd⟩), rfl⟩
    · intro r hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      dsimp only [compatible, row, p, q]
      rw [← ht k, ← ht j]
      change _ ∧ (_ ↔ key (i := i) (.inl k) = key (t j)) ∧ _
      simp only [inj.eq_iff, (key_injective i).eq_iff, iff_self, and_true]
      exact mono k j

/-- **CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationUnfixedVariableLocations_mem_NP :
    codeGenerationUnfixedVariableLocationsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verifyLayout, polyVerifyLayout, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [codeGenerationUnfixedVariableLocationsDec, hx, verifyLayout]
  | some i =>
    simp only [codeGenerationUnfixedVariableLocationsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hlen, hok⟩ := complete hx hw hf
      refine ⟨bitEncode w, by simpa using hlen, ?_⟩
      simp [verifyLayout, hx, checkTable_eq hx (bitDecode_bitEncode w), hok]
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verifyLayout, hw] at h
      | some c => exact sound ((checkTable_eq hx hw).mp (Bool.and_eq_true_iff.mp h).2)

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations
