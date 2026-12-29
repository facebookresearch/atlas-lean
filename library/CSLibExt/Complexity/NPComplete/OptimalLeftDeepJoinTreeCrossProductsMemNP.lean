/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProductsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

/-!
# OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS belongs to NP

The certificate lists the relation indices in join order. The verifier checks the
permutation, well-formedness and the cost bound using exact binary arithmetic.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MaximumWeightConnectedSubgraph (size_decodeNat_le frames_of_decode)
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Word := List Bool

private theorem polyId : IsPolyTime (id : Word → Word) := polyDecode polyEncode

/-! ### Unreduced fractions -/

private def value (x : Word) : ℚ := (decodeNat (firstFrame x) : ℚ) / decodeNat (afterFrame x)

private def positiveDen (x : Word) : Prop := 0 < decodeNat (afterFrame x)

private def fraction (n d : ℕ) : Word := delimit (encodeNat n) ++ encodeNat d

@[simp] private theorem value_fraction (n d : ℕ) : value (fraction n d) = (n : ℚ) / d := by
  simp [value, fraction]

@[simp] private theorem positiveDen_fraction (n d : ℕ) : positiveDen (fraction n d) ↔ 0 < d := by
  simp [positiveDen, fraction]

private def fracOp (product : Bool) (x y : Word) : Word :=
  let a := decodeNat (firstFrame x)
  let b := decodeNat (afterFrame x)
  let c := decodeNat (firstFrame y)
  let d := decodeNat (afterFrame y)
  fraction (if product then a * c else a * d + c * b) (b * d)

private theorem polyFracOp (product : Bool) {x y : Word → Word}
    (hx : IsPolyTime x) (hy : IsPolyTime y) : IsPolyTime fun s => fracOp product (x s) (y s) := by
  have ha := hx.comp polyFirstFrame
  have hb := hx.comp polyAfterFrame
  have hc := hy.comp polyFirstFrame
  have hd := hy.comp polyAfterFrame
  cases product
  · simpa only [fracOp, fraction, Bool.false_eq_true, ite_false, Function.comp_def,
      decode_encodeNat] using
        polyPack (polyEncodeAdd (polyEncodeMul ha hd) (polyEncodeMul hc hb))
          (polyEncodeMul hb hd)
  · exact polyPack (polyEncodeMul ha hc) (polyEncodeMul hb hd)

private theorem fracOp_spec (product : Bool) {x y : Word}
    (hx : positiveDen x) (hy : positiveDen y) : positiveDen (fracOp product x y) ∧
    value (fracOp product x y) = if product then value x * value y else value x + value y := by
  have hb : (decodeNat (afterFrame x) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hd : (decodeNat (afterFrame y) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hy)
  refine ⟨(positiveDen_fraction _ _).mpr (Nat.mul_pos hx hy), ?_⟩
  cases product
  · simp only [fracOp, Bool.false_eq_true, ite_false, value_fraction, Nat.cast_add, Nat.cast_mul]
    unfold value
    rw [div_add_div _ _ hb hd]
    ac_rfl
  · simp [fracOp, value, fraction, div_mul_div_comm]

private def height (x : Word) : ℕ := max (firstFrame x).length (afterFrame x).length

private theorem height_le (x : Word) : height x ≤ x.length := by
  have := length_frames x
  simp only [height, max_le_iff]
  omega

private theorem height_fracOp (product : Bool) (x y : Word) :
    height (fracOp product x y) ≤ height x + height y + 3 := by
  have hf (w : Word) : decodeNat (firstFrame w) < 2 ^ (height w + 1) :=
    Nat.size_le.mp ((size_decodeNat_le _).trans (Nat.add_le_add_right (le_max_left _ _) _))
  have hd (w : Word) : decodeNat (afterFrame w) < 2 ^ (height w + 1) :=
    Nat.size_le.mp ((size_decodeNat_le _).trans (Nat.add_le_add_right (le_max_right _ _) _))
  let m := height x + height y + 2
  have hm : 2 ^ (height x + 1) * 2 ^ (height y + 1) = 2 ^ m := by
    rw [← pow_add, show height x + 1 + (height y + 1) = m by dsimp [m]; omega]
  have hmul {a b : ℕ} (ha : a < 2 ^ (height x + 1)) (hb : b < 2 ^ (height y + 1)) :
      a * b < 2 ^ m := by
    rw [← hm]
    exact (Nat.mul_le_mul_right b ha.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos _))
  have hden := hmul (hd x) (hd y)
  have hprod := hmul (hf x) (hf y)
  have hl := hmul (hf x) (hd y)
  have hr := hmul (hd x) (hf y)
  have hnum : (if product then decodeNat (firstFrame x) * decodeNat (firstFrame y) else
      decodeNat (firstFrame x) * decodeNat (afterFrame y) +
        decodeNat (firstFrame y) * decodeNat (afterFrame x)) < 2 ^ (m + 1) := by
    rw [pow_succ, Nat.mul_comm (decodeNat (firstFrame y)) (decodeNat (afterFrame x))]
    split <;> omega
  have hden' : decodeNat (afterFrame x) * decodeNat (afterFrame y) < 2 ^ (m + 1) := by
    rw [pow_succ]
    omega
  simp only [height, fracOp, fraction, firstFrame_delimit, afterFrame_delimit,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat, max_le_iff]
  exact ⟨Nat.size_le.mpr hnum, Nat.size_le.mpr hden'⟩

-- The first frame holds the unprocessed list, and the suffix holds the fraction accumulator.
private def fracStep (product : Bool) (s : Word) : Word :=
  let r := firstFrame s
  if r.isEmpty then s else
    delimit (afterFrame r) ++ fracOp product (afterFrame s) (firstFrame r)

-- Dropping a frame pays for its contribution to the accumulator's bit width. The
-- only increase not paid for by the input frame is the constant in `height_fracOp`.
private def tally (s : Word) := (firstFrame s).length + height (afterFrame s)

private theorem tally_le (s : Word) : tally s ≤ s.length := by
  have := length_frames s
  have := height_le (afterFrame s)
  unfold tally
  omega

private theorem fracStep_bound (product : Bool) (s : Word) :
    tally (fracStep product s) ≤ tally s + 3 ∧
      (fracStep product s).length ≤ max s.length (3 * (tally s + 3) + 2) := by
  simp only [fracStep]
  split
  · exact ⟨by omega, le_max_left _ _⟩
  · let r := firstFrame s
    let a := fracOp product (afterFrame s) (firstFrame r)
    have h₀ := length_frames r
    have h₁ := (height_fracOp product (afterFrame s) (firstFrame r)).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (height_le _) _) _)
    have hs : (afterFrame r).length + height a ≤ tally s + 3 := by
      change height a ≤ _ at h₁
      change _ ≤ r.length + height (afterFrame s) + 3
      omega
    constructor
    · simpa [tally, a, r] using hs
    · apply le_max_of_le_right
      change (delimit (afterFrame r) ++ a).length ≤ _
      have ha : a.length ≤ 3 * height a + 1 := by
        simp only [a, fracOp, fraction, height, firstFrame_delimit, afterFrame_delimit,
          List.length_append, length_delimit]
        omega
      simp only [List.length_append, length_delimit]
      omega

private theorem fracIter_bound (product : Bool) (s : Word) (k : ℕ) :
    let t := (fracStep product)^[k] s
    tally t ≤ s.length + 3 * k ∧ t.length ≤ 3 * (s.length + 3 * k) + 2 := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, Nat.mul_zero, Nat.add_zero]
            exact ⟨tally_le _, by omega⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := fracStep_bound product ((fracStep product)^[k] s)
    rcases ih with ⟨hi, hj⟩
    exact ⟨by omega, h.2.trans (max_le (by omega) (by omega))⟩

private def fracFold (product : Bool) (r : Word) : Word :=
  let s := delimit r ++ fraction (if product then 1 else 0) 1
  afterFrame ((fracStep product)^[(bitEncode s).length + 1] s)

private theorem polyFracFold (product : Bool) : IsPolyTime (fracFold product) := by
  have hs : IsPolyTime (fracStep product) := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyAfterFrame)
      (polyFracOp product polyAfterFrame (polyFirstFrame.comp polyFirstFrame)))
  have h := hs.iterate_of_length_bound (Polynomial.C 30 * Polynomial.X + Polynomial.C 33) (by
    intro s k hk
    simp only [length_bitEncode_bits] at hk ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    have := (fracIter_bound product s k).2
    omega)
  exact ((polyPack polyId (polyConst _)).comp h).comp polyAfterFrame

private def framed (ps : List Word) : Word := (ps.map delimit).flatten

@[simp] private theorem framed_nil : framed [] = [] := rfl

@[simp] private theorem framed_cons (p : Word) (ps : List Word) :
    framed (p :: ps) = delimit p ++ framed ps := by simp [framed]

private theorem framed_length (ps : List Word) : ps.length ≤ (framed ps).length := by
  simpa [framed] using length_le_length_flatten_delimit ps

private theorem delimited_nonempty (p r : Word) : (delimit p ++ r).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff]
  intro h
  have := congrArg List.length h
  simp [length_delimit] at this

private theorem fracIter_run (product : Bool) (ps : List Word) (a : Word) (k : ℕ)
    (hk : ps.length ≤ k) :
    afterFrame ((fracStep product)^[k] (delimit (framed ps) ++ a)) =
      ps.foldl (fracOp product) a := by
  induction ps generalizing a k with
  | nil => rw [Function.iterate_fixed (f := fracStep product) (by simp [fracStep])]; simp
  | cons p ps ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, List.foldl_cons]
      simp only [fracStep, framed_cons, firstFrame_delimit, afterFrame_delimit, delimited_nonempty,
        Bool.false_eq_true, ite_false]
      exact ih _ _ (by simpa using hk)

private theorem fracFold_spec (product : Bool) (ps : List Word) (hp : ∀ p ∈ ps, positiveDen p) :
    positiveDen (fracFold product (framed ps)) ∧
      value (fracFold product (framed ps)) =
        if product then (ps.map value).prod else (ps.map value).sum := by
  unfold fracFold
  rw [fracIter_run _ _ _ _ (by
    have := framed_length ps
    simp only [length_bitEncode_bits, List.length_append, length_delimit]
    omega)]
  have hf (a : Word) (ha : positiveDen a) : positiveDen (ps.foldl (fracOp product) a) ∧
      value (ps.foldl (fracOp product) a) =
        if product then value a * (ps.map value).prod else value a + (ps.map value).sum := by
    induction ps generalizing a with
    | nil => simp [ha]
    | cons p ps ih =>
      have h := fracOp_spec product ha (hp p List.mem_cons_self)
      have h' := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) _ h.1
      rw [List.foldl_cons]
      refine ⟨h'.1, ?_⟩
      rw [h'.2, h.2]
      cases product <;> simp [add_assoc, mul_assoc]
  have h := hf (fraction (if product then 1 else 0) 1) (by simp)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  cases product <;> simp

/-! ### Tabulating and searching framed lists -/

private def marksOf : Word → Word := marks [false]

private theorem polyMarksOf : IsPolyTime marksOf := polyBlocks _ _ _

private theorem marks_length {α : Type} [BitstringEncoding α] {r : Word} {as : List α}
    (h : bitDecode r = some as) : (marksOf r).length = as.length := by
  obtain ⟨ps, rfl, hp⟩ := MaximumWeightConnectedSubgraph.frames_of_decode h
  rw [marksOf, marks_frames, ← hp.length_eq]
  simp

private theorem polyEncodeLength : IsPolyTime (fun x : Word => encodeNat x.length) := by
  convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with x
  simpa only [Function.comp_apply, List.append_nil] using
    (firstFrame_delimit (encodeNat x.length) []).symm

private def tab (r : Word) (f : Word → Word) : Word :=
  (List.range (marksOf r).length).flatMap fun j => f (encodeNat j)

private theorem polyTab {r c : Word → Word} (hr : IsPolyTime r) (hc : IsPolyTime c)
    {f : Word → Word → Word} (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s)) :
    IsPolyTime fun s => tab (r s) (fun j => f j (c s)) := by
  have ht := (polyPack (polyFirstFrame.comp polyEncodeLength) polyAfterFrame).comp hf
  simpa only [tab, Function.comp_def, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate] using
    polyTabulate (hr.comp polyMarksOf) hc (f := fun j a => f (encodeNat j.length) a)
      (by simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using ht)

private theorem tab_spec {r : Word} {n : ℕ} (h : (marksOf r).length = n) (f : Word → Word) :
    tab r f = (List.ofFn fun j : Fin n => f (encodeNat j)).flatten := by
  rw [tab, h, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem <;> simp

private theorem tab_framed {r : Word} {n : ℕ} (h : (marksOf r).length = n) (f : Word → Word) :
    tab r (fun j => delimit (f j)) = framed (List.ofFn fun j : Fin n => f (encodeNat j)) := by
  rw [tab_spec h]
  simp [framed, List.map_ofFn, Function.comp_def]

private def seekStep (test : Word → Word → Bool) (s : Word) : Word :=
  let q := firstFrame s
  let r := afterFrame s
  if r.isEmpty || test q (firstFrame r) then s else delimit q ++ afterFrame r

private def seek (test : Word → Word → Bool) (q r : Word) : Word :=
  let s := delimit q ++ r
  afterFrame ((seekStep test)^[(bitEncode s).length + 1] s)

private theorem polySeek {test : Word → Word → Bool}
    (ht : IsPolyTime fun s => test (firstFrame s) (afterFrame s)) {q r : Word → Word}
    (hq : IsPolyTime q) (hr : IsPolyTime r) : IsPolyTime fun s => seek test (q s) (r s) := by
  have hg := (polyPack polyFirstFrame (polyAfterFrame.comp polyFirstFrame)).comp ht
  have hs : IsPolyTime (seekStep test) :=
    polyIte (combine Bool.or (polyAfterFrame.comp polyIsEmpty) (by
      simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hg))
      polyId (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame))
  have hi := hs.iterate 3 fun s => by
    have h₁ := length_frames s
    have h₂ := length_afterFrame_le (afterFrame s)
    simp only [length_bitEncode_bits, seekStep]
    split
    · omega
    · simp only [List.length_append, length_delimit]
      omega
  exact ((polyPack hq hr).comp hi).comp polyAfterFrame

private theorem seek_run (test : Word → Word → Bool) (q : Word) (ps : List Word) (k : ℕ)
    (hk : ps.length ≤ k) :
    afterFrame ((seekStep test)^[k] (delimit q ++ framed ps)) =
      framed (ps.dropWhile fun p => !test q p) := by
  induction ps generalizing k with
  | nil =>
    rw [Function.iterate_fixed (f := seekStep test) (by
      simp only [seekStep, framed_nil, firstFrame_delimit, afterFrame_delimit,
        List.isEmpty_nil, Bool.true_or, ite_true])]
    exact afterFrame_delimit q []
  | cons p ps ih =>
    have he : (framed (p :: ps)).isEmpty = false := by rw [framed_cons, delimited_nonempty]
    cases ht : test q p with
    | true =>
      rw [Function.iterate_fixed (f := seekStep test) (by
        simp only [seekStep, firstFrame_delimit, afterFrame_delimit, he, Bool.false_or]
        rw [framed_cons, firstFrame_delimit, ht]
        rfl)]
      simp [ht]
    | false =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        have hstep : seekStep test (delimit q ++ framed (p :: ps)) = delimit q ++ framed ps := by
          simp only [seekStep, firstFrame_delimit, afterFrame_delimit, he, Bool.false_or]
          rw [framed_cons, firstFrame_delimit, ht, afterFrame_delimit]
          rfl
        rw [hstep, ih _ (by simpa using hk)]
        simp [ht]

private theorem seek_spec (test : Word → Word → Bool) (q : Word) (ps : List Word) :
    seek test q (framed ps) = framed (ps.dropWhile fun p => !test q p) := by
  apply seek_run
  have := framed_length ps
  simp only [length_bitEncode_bits, List.length_append, length_delimit]
  omega

/-! ### Computing the cost on the input frames -/

private abbrev Entry := ℕ × ℕ × ℕ × ℕ
private abbrev Instance := OptimalLeftDeepJoinTreeCrossProductsInstance

private def entries (x : Word) := firstFrame (afterFrame x)
private def bound (x : Word) := afterFrame (afterFrame x)
private def numer (r : Word) := firstFrame (bound r)
private def denom (r : Word) := afterFrame (bound r)

private def entryMatches (q r : Word) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame q)) &&
    decide (decodeNat (entries r) = decodeNat (afterFrame q))

private def endpoints (a b : Word) : Word :=
  if decide (decodeNat a < decodeNat b) then delimit a ++ b else delimit b ++ a

private def selectRaw (es a b : Word) : Word :=
  let r := seek entryMatches (endpoints a b) es
  if r.isEmpty then fraction 1 1 else bound (firstFrame r)

private theorem polySelectRaw {es a b : Word → Word} (he : IsPolyTime es)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s => selectRaw (es s) (a s) (b s) := by
  have hk : IsPolyTime fun s => endpoints (a s) (b s) :=
    polyIte (polyNatLt ha hb) (polyPack ha hb) (polyPack hb ha)
  have ht : IsPolyTime fun s => entryMatches (firstFrame s) (afterFrame s) := by
    have h₀ := polyAfterFrame.comp polyFirstFrame
    have h₁ := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
    have h₂ := polyFirstFrame.comp polyFirstFrame
    have h₃ := polyFirstFrame.comp polyAfterFrame
    convert combine Bool.and (polyNatEq h₀ h₂) (polyNatEq h₁ h₃) using 2 with s
    apply Bool.eq_iff_iff.mpr
    simp only [entryMatches, entries, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right fun _ => decide_eq_true_iff
  have hr := polySeek ht hk he
  exact polyIte (hr.comp polyIsEmpty) (polyConst _)
    (((hr.comp polyFirstFrame).comp polyAfterFrame).comp polyAfterFrame)

private def cardFactor (x w k a : Word) : Word :=
  if decide (decodeNat k < decodeNat a) then fraction 1 1 else
    delimit (frameAt (frameAt a w) (firstFrame x)) ++ encodeNat 1

private def pairFactor (x w k a b : Word) : Word :=
  if decide (decodeNat a < decodeNat b) && !decide (decodeNat k < decodeNat b) then
    selectRaw (entries x) (frameAt a w) (frameAt b w)
  else fraction 1 1

private def cardFactors (x w k : Word) := tab w fun a => delimit (cardFactor x w k a)

private def pairRow (x w k a : Word) := tab w fun b => delimit (pairFactor x w k a b)

private def pairFactors (x w k : Word) := tab w fun a => pairRow x w k a

private theorem polyCardFactors {x w k : Word → Word} (hx : IsPolyTime x)
    (hw : IsPolyTime w) (hk : IsPolyTime k) :
    IsPolyTime fun s => cardFactors (x s) (w s) (k s) := by
  have ht : IsPolyTime fun s => delimit (cardFactor (firstFrame (afterFrame s))
      (entries (afterFrame s)) (bound (afterFrame s)) (firstFrame s)) := by
    have ha := polyFirstFrame
    have hx' := polyAfterFrame.comp polyFirstFrame
    have hw' := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
    have hk' := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
    exact (polyIte (polyNatLt hk' ha) (polyConst _)
      (polyPack (polyFrameAt (polyFrameAt ha hw') (hx'.comp polyFirstFrame)) (polyConst _))).comp
        polyDelimit
  simpa only [cardFactors, firstFrame_delimit, afterFrame_delimit, entries, bound] using
    polyTab hw (polyPack hx (polyPack hw hk))
      (f := fun a c => delimit (cardFactor (firstFrame c) (entries c) (bound c) a)) ht

private theorem polyPairRow {x w k a : Word → Word} (hx : IsPolyTime x)
    (hw : IsPolyTime w) (hk : IsPolyTime k) (ha : IsPolyTime a) :
    IsPolyTime fun s => pairRow (x s) (w s) (k s) (a s) := by
  have ht : IsPolyTime fun s => delimit (pairFactor (firstFrame (afterFrame s))
      (entries (afterFrame s)) (entries (bound s)) (afterFrame (bound (afterFrame s)))
      (firstFrame s)) := by
    have hb := polyFirstFrame
    have hr := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
    have ha' := hr.comp polyAfterFrame
    have hk' := hr.comp polyFirstFrame
    have hx' := polyAfterFrame.comp polyFirstFrame
    have hw' := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
    have hcond := combine Bool.and (polyNatLt ha' hb) (polyNotB (polyNatLt hk' hb))
    have hsel := polySelectRaw ((hx'.comp polyAfterFrame).comp polyFirstFrame)
      (polyFrameAt ha' hw') (polyFrameAt hb hw')
    have h : IsPolyTime fun s => pairFactor (firstFrame (afterFrame s))
        (entries (afterFrame s)) (entries (bound s)) (afterFrame (bound (afterFrame s)))
        (firstFrame s) := by
      exact polyIte hcond hsel (polyConst (fraction 1 1))
    exact h.comp polyDelimit
  simpa only [pairRow, entries, bound, numer, denom, firstFrame_delimit, afterFrame_delimit] using
    polyTab hw (polyPack hx (polyPack hw (polyPack hk ha)))
      (f := fun b c => delimit (pairFactor (firstFrame c) (entries c) (numer c) (denom c) b)) ht

private theorem polyPairFactors {x w k : Word → Word} (hx : IsPolyTime x)
    (hw : IsPolyTime w) (hk : IsPolyTime k) :
    IsPolyTime fun s => pairFactors (x s) (w s) (k s) := by
  have ht := polyPairRow (polyAfterFrame.comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame) polyFirstFrame
  simpa only [pairFactors, entries, bound, firstFrame_delimit, afterFrame_delimit] using
    polyTab hw (polyPack hx (polyPack hw hk))
      (f := fun a c => pairRow (firstFrame c) (entries c) (bound c) a) ht

private def prefixRaw (x w k : Word) : Word :=
  fracOp true (fracFold true (cardFactors x w k)) (fracFold true (pairFactors x w k))

private def costTerm (x w k : Word) : Word :=
  if decide (decodeNat k = 0) then fraction 0 1 else prefixRaw x w k

private def costRaw (x w : Word) : Word := fracFold false (tab w fun k => delimit (costTerm x w k))

private theorem polyCostRaw {x w : Word → Word} (hx : IsPolyTime x)
    (hw : IsPolyTime w) : IsPolyTime fun s => costRaw (x s) (w s) := by
  have hx' := polyAfterFrame.comp polyFirstFrame
  have hw' := polyAfterFrame.comp polyAfterFrame
  have hp := polyFracOp true ((polyCardFactors hx' hw' polyFirstFrame).comp (polyFracFold true))
    ((polyPairFactors hx' hw' polyFirstFrame).comp (polyFracFold true))
  have hzero := polyNatEq polyFirstFrame (polyConst (encodeNat 0))
  have ht := (polyIte (by simpa only [decode_encodeNat] using hzero)
    (polyConst (fraction 0 1)) hp).comp polyDelimit
  have ha := polyTab hw (polyPack hx hw)
    (f := fun k c => delimit (costTerm (firstFrame c) (afterFrame c) k)) ht
  simpa only [costRaw, Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
    ha.comp (polyFracFold false)

/-! ### Relating the computed fractions to the cost model -/

private theorem entry_fields {r : Word} {e : Entry} (h : bitDecode r = some e) :
    decodeNat (firstFrame r) = e.1 ∧ decodeNat (entries r) = e.2.1 ∧
    decodeNat (numer r) = e.2.2.1 ∧ decodeNat (denom r) = e.2.2.2 := by
  obtain ⟨ha, hr⟩ := decode_pair_fields h
  obtain ⟨hb, hs⟩ := decode_pair_fields hr
  obtain ⟨hn, hd⟩ := decode_pair_fields hs
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hn, Option.some.inj hd⟩

private theorem endpoints_spec (a b : Word) :
    decodeNat (firstFrame (endpoints a b)) = min (decodeNat a) (decodeNat b) ∧
    decodeNat (afterFrame (endpoints a b)) = max (decodeNat a) (decodeNat b) := by
  by_cases h : decodeNat a < decodeNat b
  · simp [endpoints, h, min_eq_left h.le, max_eq_right h.le]
  · simp [endpoints, h, min_eq_right (Nat.le_of_not_gt h), max_eq_left (Nat.le_of_not_gt h)]

private theorem selectRaw_spec {es : Word} {xs : List Entry} (he : bitDecode es = some xs)
    (hd : ∀ e ∈ xs, 0 < e.2.2.2) (a b : Word) :
    positiveDen (selectRaw es a b) ∧
    value (selectRaw es a b) =
      match xs.find? (fun e => decide (e.1 = min (decodeNat a) (decodeNat b) ∧
          e.2.1 = max (decodeNat a) (decodeNat b))) with
      | none => 1
      | some e => (e.2.2.1 : ℚ) / e.2.2.2 := by
  obtain ⟨ps, rfl, hf⟩ := MaximumWeightConnectedSubgraph.frames_of_decode he
  let q := endpoints a b
  let test (e : Entry) := decide (e.1 = min (decodeNat a) (decodeNat b) ∧
    e.2.1 = max (decodeNat a) (decodeNat b))
  have hm (p : Word) (e : Entry) (h : bitDecode p = some e) :
      entryMatches q p = test e := by
    rcases entry_fields h with ⟨h₁, h₂, -, -⟩
    rcases endpoints_spec a b with ⟨h₃, h₄⟩
    simp [entryMatches, test, q, h₁, h₂, h₃, h₄]
  let out (ps : List Word) :=
    let r := framed (ps.dropWhile fun p => !entryMatches q p)
    if r.isEmpty then fraction 1 1 else bound (firstFrame r)
  have hout : selectRaw (framed ps) a b = out ps := by simp only [selectRaw, q, seek_spec, out]
  rw [← show framed ps = (ps.map delimit).flatten from rfl, hout]
  change positiveDen (out ps) ∧ value (out ps) = (match xs.find? test with
    | none => 1
    | some e => (e.2.2.1 : ℚ) / e.2.2.2)
  clear he hout
  induction hf with
  | nil => simp [out]
  | @cons p e ps xs h₀ _ ih =>
    cases ht : test e with
    | false =>
      simpa [out, hm _ _ h₀, ht] using
        ih (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    | true =>
      obtain ⟨-, -, hp, hq⟩ := entry_fields h₀
      have he := hd e List.mem_cons_self
      simp only [out, List.dropWhile_cons, hm _ _ h₀, ht, Bool.not_true, Bool.false_eq_true,
        ite_false, framed_cons, delimited_nonempty, firstFrame_delimit, List.find?_cons]
      change (0 < decodeNat (denom p)) ∧
        (decodeNat (numer p) : ℚ) / decodeNat (denom p) = _
      simp [hp, hq, he]

private theorem orderAt {i : Instance} {π : Equiv.Perm (Relation i)} {w : Word}
    (hw : bitDecode w = some (List.ofFn (Fin.val ∘ π))) (a : Relation i) :
    decodeNat (frameAt (encodeNat a.val) w) = (π a).val := by
  have h := frameAt_decode hw (j := encodeNat a.val) (by simp)
  have h' := Option.some.inj h
  simpa [Function.comp_def] using h'

private theorem cardFactor_spec {i : Instance} {π : Equiv.Perm (Relation i)} {x w : Word}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn (Fin.val ∘ π)))
    (k a : Relation i) :
    positiveDen (cardFactor x w (encodeNat k.val) (encodeNat a.val)) ∧
      value (cardFactor x w (encodeNat k.val) (encodeNat a.val)) =
        if a ≤ k then (cardinality i (π a) : ℚ) else 1 := by
  have h := orderAt hw a
  have hc := frameAt_decode (decode_pair_fields hx).1 (j := frameAt (encodeNat a.val) w)
    (by simpa only [h] using (π a).isLt)
  have he : decodeNat (frameAt (frameAt (encodeNat a.val) w) (firstFrame x)) =
      cardinality i (π a) := by simpa [h, cardinality] using Option.some.inj hc
  by_cases hk : a ≤ k
  · have hn : ¬ k.val < a.val := not_lt_of_ge hk
    simp [cardFactor, hn, hk, positiveDen, value, he]
  · have hn : k.val < a.val := Nat.lt_of_not_ge hk
    simp [cardFactor, hn, hk]

private theorem pairFactor_spec {i : Instance} {π : Equiv.Perm (Relation i)} {x w : Word}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn (Fin.val ∘ π)))
    (hi : WellFormed i) (k a b : Relation i) :
    positiveDen (pairFactor x w (encodeNat k.val) (encodeNat a.val) (encodeNat b.val)) ∧
      value (pairFactor x w (encodeNat k.val) (encodeNat a.val) (encodeNat b.val)) =
        if a < b ∧ b ≤ k then selectivity i (π a) (π b) else 1 := by
  have he : bitDecode (entries x) = some i.2.1 := (decode_pair_fields (decode_pair_fields hx).2).1
  have h := selectRaw_spec he (fun e hem =>
    (hi.2.2.1 e hem).2.2.1.trans_le (hi.2.2.1 e hem).2.2.2)
    (frameAt (encodeNat a.val) w) (frameAt (encodeNat b.val) w)
  rw [orderAt hw a, orderAt hw b] at h
  have hb : (decide (a.val < b.val) && !decide (k.val < b.val)) = decide (a < b ∧ b ≤ k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_lt]
    rfl
  simp only [pairFactor, decode_encodeNat, hb, decide_eq_true_eq]
  by_cases hp : a < b ∧ b ≤ k
  · simp only [hp, selectivity]
    refine ⟨h.1, h.2.trans ?_⟩
    cases i.2.1.find? _ <;> rfl
  · simp [hp]

private theorem prefixRaw_spec {i : Instance} {π : Equiv.Perm (Relation i)} {x w : Word}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn (Fin.val ∘ π)))
    (hi : WellFormed i) (k : Relation i) :
    positiveDen (prefixRaw x w (encodeNat k.val)) ∧
      value (prefixRaw x w (encodeNat k.val)) = prefixCardinality i π k := by
  let C (a : Relation i) := cardFactor x w (encodeNat k.val) (encodeNat a.val)
  let E (a b : Relation i) := pairFactor x w (encodeNat k.val) (encodeNat a.val) (encodeNat b.val)
  have hlen : (marksOf w).length = i.1.length := (marks_length hw).trans List.length_ofFn
  have hcard : cardFactors x w (encodeNat k.val) = framed (List.ofFn C) := by
    exact tab_framed hlen (cardFactor x w (encodeNat k.val))
  have hpair : pairFactors x w (encodeNat k.val) =
      framed (List.ofFn fun a => List.ofFn (E a)).flatten := by
    have hrow (a : Relation i) : pairRow x w (encodeNat k.val) (encodeNat a.val) =
        framed (List.ofFn (E a)) := by
      exact tab_framed hlen (pairFactor x w (encodeNat k.val) (encodeNat a.val))
    have hf := tab_spec hlen (pairRow x w (encodeNat k.val))
    simp only [hrow] at hf
    simpa only [pairFactors, framed, List.map_flatten, List.map_ofFn, Function.comp_def,
      List.flatten_flatten] using hf
  have hc := fracFold_spec true (List.ofFn C) (fun p hp => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    exact (cardFactor_spec hx hw k a).1)
  have he := fracFold_spec true (List.ofFn fun a => List.ofFn (E a)).flatten (fun p hp => by
    obtain ⟨row, hrow, hp⟩ := List.mem_flatten.mp hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hp
    exact (pairFactor_spec hx hw hi k a b).1)
  rw [prefixRaw, hcard, hpair]
  obtain ⟨hpos, hval⟩ := fracOp_spec true hc.1 he.1
  refine ⟨hpos, ?_⟩
  simp only [ite_true, hc.2, he.2] at hval
  rw [hval, prefixCardinality, Finset.prod_filter, Finset.prod_filter]
  congr 1
  · simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, C, (cardFactor_spec hx hw k _).2]
  · simp only [List.map_flatten, List.prod_flatten, List.map_ofFn, List.prod_ofFn,
      Function.comp_apply, E]
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ =>
      (pairFactor_spec hx hw hi k a b).2

private theorem costRaw_spec {i : Instance} {π : Equiv.Perm (Relation i)} {x w : Word}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn (Fin.val ∘ π)))
    (hi : WellFormed i) : positiveDen (costRaw x w) ∧ value (costRaw x w) = cOut i π := by
  let T (k : Relation i) := costTerm x w (encodeNat k.val)
  have hT (k : Relation i) : positiveDen (T k) ∧
      value (T k) = if 0 < k.val then prefixCardinality i π k else 0 := by
    by_cases hk : k.val = 0
    · simp [T, costTerm, hk]
    · simpa only [T, costTerm, decode_encodeNat, hk, decide_false, Bool.false_eq_true,
        ite_false, Nat.pos_of_ne_zero hk, ite_true]
        using prefixRaw_spec hx hw hi k
  have hs : tab w (fun k => delimit (costTerm x w k)) = framed (List.ofFn T) := by
    exact tab_framed ((marks_length hw).trans List.length_ofFn) (costTerm x w)
  rw [costRaw, hs]
  obtain ⟨hp, h⟩ := fracFold_spec false (List.ofFn T) (fun p hp => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact (hT k).1)
  refine ⟨hp, ?_⟩
  simpa only [Bool.false_eq_true, ite_false, List.map_ofFn, Function.comp_apply, List.sum_ofFn,
    (hT _).2, cOut, Finset.sum_filter] using h

/-! ### Validating the instance and the order -/

private def positive (r : Word) : Bool := decide (0 < decodeNat r)

private def validEntry (cs r : Word) : Bool :=
  decide (decodeNat (firstFrame r) < decodeNat (entries r)) && frameLt (entries r) cs &&
    positive (numer r) && !decide (decodeNat (denom r) < decodeNat (numer r))

private def keys (es : Word) : Word := tab es fun j =>
  let r := frameAt j es
  delimit (delimit (firstFrame r) ++ entries r)

private def wellFormedRaw (x : Word) : Bool :=
  !(firstFrame x).isEmpty && allF (fun _ r => positive r) [] (firstFrame x) &&
    allF validEntry (firstFrame x) (entries x) && BanksWinner.nodupRaw false (keys (entries x))

private def orderRaw (x w : Word) : Bool :=
  frameCountEq (encodeNat (marksOf (firstFrame x)).length) w &&
    (bitDecode (α := List ℕ) w).any (fun cs => decide cs.Nodup) &&
    allF (fun cs a => frameLt a cs) (firstFrame x) w

private theorem polyWellFormedRaw {x : Word → Word} (hx : IsPolyTime x) :
    IsPolyTime fun s => wellFormedRaw (x s) := by
  have hc := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hp {a : Word → Word} (ha : IsPolyTime a) : IsPolyTime fun s => positive (a s) :=
    polyNatLt (polyConst (encodeNat 0)) ha
  have hf := polyAfterFrame
  have h₀ := hf.comp polyFirstFrame
  have h₁ := (hf.comp polyAfterFrame).comp polyFirstFrame
  have hr := (hf.comp polyAfterFrame).comp polyAfterFrame
  have hn := hr.comp polyFirstFrame
  have hd := hr.comp polyAfterFrame
  have hv : IsPolyTime fun s => validEntry (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt h₀ h₁)
      (polyFrameLt h₁ polyFirstFrame)) (hp hn)) (polyNotB (polyNatLt hd hn))
  have ha := polyFrameAt polyFirstFrame polyAfterFrame
  have ht := polyTab he he (f := fun j es =>
      delimit (delimit (firstFrame (frameAt j es)) ++ entries (frameAt j es)))
    ((polyPack (ha.comp polyFirstFrame) ((ha.comp polyAfterFrame).comp polyFirstFrame)).comp
      polyDelimit)
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyNotB (hc.comp polyIsEmpty))
    (polyAllF (hp polyAfterFrame) (polyConst []) hc)) (polyAllF hv hc he))
    (BanksWinner.polyNodupRaw false ht)

private theorem polyOrderRaw {x w : Word → Word} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => orderRaw (x s) (w s) := by
  have hc := hx.comp polyFirstFrame
  exact combine Bool.and (combine Bool.and
    (polyFrameCountEq ((hc.comp polyMarksOf).comp polyEncodeLength) hw)
    (BanksWinner.polyNodupNat hw)) (polyAllF (P := fun cs a => frameLt a cs)
      (polyFrameLt polyAfterFrame polyFirstFrame) hc hw)

private theorem listDecode_ofFn {α : Type} [BitstringEncoding α] {n : ℕ}
    {f : Fin n → Word} {g : Fin n → α} (h : ∀ j, bitDecode (f j) = some (g j)) :
    bitDecode (framed (List.ofFn f)) = some (List.ofFn g) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [framed, undelimitBlocks_flatten_delimit, Option.bind_some]
  generalize List.finRange n = js
  induction js with
  | nil => rfl
  | cons j js ih => simp [List.mapM_cons, h, ih]

private theorem keys_spec {es : Word} {xs : List Entry} (h : bitDecode es = some xs) :
    bitDecode (keys es) = some (xs.map fun e => (e.1, e.2.1)) := by
  rw [keys, tab_framed (marks_length h), ← List.ofFn_getElem_eq_map]
  apply listDecode_ofFn
  intro j
  have he := frameAt_decode h (j := encodeNat j.val) (by simp)
  have ⟨ha, hr⟩ := decode_pair_fields he
  have hb := (decode_pair_fields hr).1
  simp [bitDecode_prod_eq, entries, ha, hb]

private theorem list_nonempty {α : Type} [BitstringEncoding α] {x : Word} {as : List α}
    (h : bitDecode x = some as) : x.isEmpty = false ↔ as ≠ [] := by
  obtain ⟨ps, rfl, hp⟩ := MaximumWeightConnectedSubgraph.frames_of_decode h
  rw [← List.length_pos_iff, ← hp.length_eq]
  cases ps with
  | nil => simp
  | cons p ps =>
    rw [List.isEmpty_eq_false_iff]
    refine iff_of_true ?_ (by simp)
    intro h
    have hp := framed_length (p :: ps)
    change framed (p :: ps) = [] at h
    simp [h] at hp

private theorem wellFormedRaw_spec {x : Word} {i : Instance} (hx : bitDecode x = some i) :
    wellFormedRaw x ↔ WellFormed i := by
  obtain ⟨hc, hr⟩ := decode_pair_fields hx
  obtain ⟨he, -⟩ := decode_pair_fields hr
  have ha := allF_decode (P := fun _ r => positive r) (c := [])
    (Q := fun c => decide (0 < c)) hc (fun _ _ h => by simp [positive, Option.some.inj h])
  have hv := allF_decode (P := validEntry) (c := firstFrame x)
    (Q := fun (e : Entry) => decide (e.1 < e.2.1 ∧ e.2.1 < i.1.length ∧
      0 < e.2.2.1 ∧ e.2.2.1 ≤ e.2.2.2)) he (fun r e h => by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := entry_fields h
    apply Bool.eq_iff_iff.mpr
    simp only [validEntry, positive, frameLt_decode hc, h₀, h₁, h₂, h₃, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt, and_assoc])
  change allF validEntry (firstFrame x) (entries x) = _ at hv
  have hnodup : BanksWinner.nodupRaw false (keys (entries x)) = _ :=
    BanksWinner.nodupRaw_pair (keys_spec he)
  simp only [wellFormedRaw, Bool.and_eq_true, Bool.not_eq_true', ha, hv, hnodup,
    List.all_eq_true, decide_eq_true_eq, list_nonempty hc, WellFormed, and_assoc]

private def ValidOrder (i : Instance) (cs : List ℕ) : Prop :=
  cs.length = i.1.length ∧ cs.Nodup ∧ ∀ j ∈ cs, j < i.1.length

private theorem orderRaw_spec {x w : Word} {i : Instance} {cs : List ℕ}
    (hx : bitDecode x = some i) (hw : bitDecode w = some cs) :
    orderRaw x w ↔ ValidOrder i cs := by
  have hc := (decode_pair_fields hx).1
  have ha := allF_decode hw (fun r a h => by
    rw [frameLt_decode hc, Option.some.inj h]) (P := fun c r => frameLt r c)
    (c := firstFrame x) (Q := fun a => decide (a < i.1.length))
  simp only [orderRaw, marks_length hc, frameCountEq_decode hw, decode_encodeNat,
    hw, Option.any_some, ha, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, ValidOrder, and_assoc]

private theorem validOrder_perm {i : Instance} {cs : List ℕ} (h : ValidOrder i cs) :
    ∃ π : Equiv.Perm (Relation i), cs = List.ofFn (Fin.val ∘ π) := by
  let atIndex (j : Relation i) : Relation i :=
    ⟨cs[j.val]'(h.1.symm ▸ j.isLt), h.2.2 _ (List.getElem_mem _)⟩
  have hinj : Function.Injective atIndex := by
    intro a b e
    apply Fin.ext
    exact h.2.1.getElem_inj_iff.mp (congrArg Fin.val e)
  refine ⟨Equiv.ofBijective atIndex hinj.bijective_of_finite, ?_⟩
  apply List.ext_getElem (by simpa using h.1)
  intro j hj hj'
  simp [atIndex, Function.comp_def]

private theorem perm_validOrder (i : Instance) (π : Equiv.Perm (Relation i)) :
    ValidOrder i (List.ofFn (Fin.val ∘ π)) := by
  refine ⟨List.length_ofFn, List.nodup_ofFn_ofInjective (Fin.val_injective.comp π.injective), ?_⟩
  intro j hj
  obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hj
  exact (π a).isLt

/-! ### The verifier and its certificate bound -/

private def withinBound (x w : Word) : Bool :=
  let v := costRaw x w
  !decide (decodeNat (bound x) * decodeNat (afterFrame v) < decodeNat (firstFrame v))

private def verify (p : Word × Word) : Bool :=
  (bitDecode (α := Instance) p.1).isSome && wellFormedRaw p.1 &&
    orderRaw p.1 p.2 && withinBound p.1 p.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := (polyFirstFrame : IsPolyTime firstFrame).comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hs := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn
      (polyDecodable_prod hn (polyDecodable_prod hn hn)))) hn)
  have hv := polyCostRaw hx hw
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hb := polyNotB (polyNatLt (polyEncodeMul hk (hv.comp polyAfterFrame))
    (hv.comp polyFirstFrame))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hs _ hx)
    (polyWellFormedRaw hx)) (polyOrderRaw hx hw)) hb
  apply polyFromRaw h
  intro p
  rw [show bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    decode_encodeNat]
  rfl

private theorem withinBound_spec {x w : Word} {i : Instance} {π : Equiv.Perm (Relation i)}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (List.ofFn (Fin.val ∘ π)))
    (hi : WellFormed i) : withinBound x w ↔ cOut i π ≤ i.2.2 := by
  obtain ⟨hp, hv⟩ := costRaw_spec hx hw hi
  have hk : decodeNat (bound x) = i.2.2 :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
  rw [← hv]
  have hq : 0 < (decodeNat (afterFrame (costRaw x w)) : ℚ) := by exact_mod_cast hp
  simp only [withinBound, hk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    value, div_le_iff₀ hq]
  norm_cast

/-- **OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem optimalLeftDeepJoinTreeCrossProducts_mem_NP :
    optimalLeftDeepJoinTreeCrossProductsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [optimalLeftDeepJoinTreeCrossProductsDec, hx, verify]
  | some i =>
    simp only [optimalLeftDeepJoinTreeCrossProductsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, π, hπ⟩
      let cs := List.ofFn (Fin.val ∘ π)
      have hw : bitDecode (bitEncode cs) = some cs := bitDecode_bitEncode cs
      have ho := perm_validOrder i π
      refine ⟨bitEncode cs, ?_, ?_⟩
      · have hn := decoded_fst_list_length_le hx
        have hb := bounded_nat_list_encode_length_le cs x.length (ho.1.le.trans hn)
          (fun j hj => (ho.2.2 j hj).trans_le hn)
        simpa using hb
      · simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and]
        exact ⟨⟨(wellFormedRaw_spec hx).mpr hi, (orderRaw_spec hx hw).mpr ho⟩,
          (withinBound_spec hx hw hi).mpr hπ⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, orderRaw, hw] at hv
      | some cs =>
        simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and] at hv
        have hi := (wellFormedRaw_spec hx).mp hv.1.1
        obtain ⟨π, rfl⟩ := validOrder_perm ((orderRaw_spec hx hw).mp hv.1.2)
        exact ⟨hi, π, (withinBound_spec hx hw hi).mp hv.2⟩

end MetaMathlibExt.Complexity.NPComplete.OptimalLeftDeepJoinTreeCrossProducts
