/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Evolomino.Board
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Cslib.Foundations.Data.List.IsChainFromTo
import Mathlib.Data.List.GetD
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# EVOLOMINO is NP-complete

`evolomino_npComplete` proves both parts for the language of
`CSLibExt.Complexity.NPComplete.EvolominoDefs` on all bit strings.

* Membership. A certificate lists the occupied cells without repetitions and supplies grid
  walks. Each claimed connection has to be a walk in the list of occupied cells. Reflexivity
  and closure under a further step ensure no connection is missed. This gives exactly the
  blocks of `Solves`. To check a translation, choose one matched pair of cells and compare
  the two coordinate sums for every further match. For completeness, one simple path per
  connected ordered pair suffices; `short_cert` bounds the encoded length of the certificate.
* Hardness. Cook–Levin gives hardness of dense SAT. A finite-state scan converts successive
  pairs of bits to a table of slots. Only terminated rows matter, even on inputs ending in
  the middle of a clause. `Layout.correct` in `CSLibExt.Complexity.NPComplete.Evolomino.Board`
  proves the equivalence for the resulting board, which carries one assignment down one
  arrow. This is a different reduction from Nikolaev's.
* Time bounds. `polyTab` concatenates a polynomial-time computation for each index below a
  unary bound. It pays for the growing output using a polynomial reserve, so each iteration
  increases the encoded length by at most a constant. Together with the frame operations
  this supports both the certificate check and construction of the board. `Normal` handles
  the possibility of more than one encoding of a natural number on input.

The unary-to-binary adapter is adapted from `polyFramedLength` in
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`. The addition test uses the
SUBSET-SUM verifier as in `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`.

## References

* [A. V. Nikolaev, *Evolomino is NP-complete* (arXiv:2503.07611v2, §§1–4, Lemma 1 and
  Theorem 1)][nikolaev2025evolomino]. The encoded verifier and reduction are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Evolomino

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Function Cslib.Complexity

/-! ### Tabulation with a unary counter and an output reserve -/

private theorem rawId : IsPolyTime (fun x : Bits => x) := isPolyTime_dup.comp isPolyTime_fst

private def stripStep (x : Bits) :=
  if (firstFrame x).isEmpty then x
  else delimit (firstFrame x).tail ++ (afterFrame x).tail

private theorem strip_run (a b : Bits) (k : ℕ) (h : a.length ≤ k) :
    afterFrame (stripStep^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing k b with
  | nil =>
    rw [iterate_fixed (show stripStep (delimit [] ++ b) = _ by simp [stripStep])]
    simp
  | cons c a ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      rw [iterate_succ_apply, show stripStep (delimit (c :: a) ++ b) = delimit a ++ b.tail by
        simp [stripStep], ih b.tail k (by simpa using h), List.drop_tail, List.length_cons]

private theorem polyStrip {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => (b x).drop (a x).length := by
  have hs : IsPolyTime stripStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) rawId
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hg (x : Bits) : (bitEncode (stripStep x)).length ≤ (bitEncode x).length + 3 := by
    have := length_frames x
    simp only [length_bitEncode_bits, stripStep]
    split
    · omega
    · simp only [List.length_append, List.length_tail, length_delimit]
      omega
  convert ((polyPack ha hb).comp (hs.iterate 3 hg)).comp polyAfterFrame using 2 with x
  dsimp only [comp_apply]
  rw [strip_run]
  simp only [length_bitEncode_bits, List.length_append, length_delimit]
  omega

-- State: descending unary index, original input, remaining output budget, accumulated suffix.
private def collectStep (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let i := firstFrame s
  let x := firstFrame (afterFrame s)
  let r := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let y := f x i.tail.length
  if i.isEmpty then s else
    if decide (y.length ≤ r.length) then
      delimit i.tail ++ (delimit x ++ (delimit (r.drop y.length) ++ (y ++ out)))
    else s

private theorem collect_poly {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (collectStep f) := by
  have hi := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hr := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy : IsPolyTime (fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length) := by
    simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using (polyPack hi hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) rawId
    (polyIte ((polyPair hr hy).comp polyLengthLe)
      (polyPack hi (polyPack hx (polyPack (polyStrip hy hr) (polyAppend hy ho)))) rawId)

private theorem collect_growth (f : Bits → ℕ → Bits) (s : Bits) :
    (bitEncode (collectStep f s)).length ≤ (bitEncode s).length + 9 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  simp only [length_bitEncode_bits, collectStep, decide_eq_true_eq, List.length_tail]
  split_ifs
  · omega
  · simp only [List.length_append, List.length_tail, List.length_drop, length_delimit]
    omega
  · omega

private abbrev unary (n : ℕ) : Bits := List.replicate n false

private def suffix3 (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem collect_run (f : Bits → ℕ → Bits) (x : Bits) (n : ℕ) (r out : Bits)
    (k : ℕ) (hk : n ≤ k) (hr : ((List.range n).flatMap (f x)).length ≤ r.length) :
    suffix3 ((collectStep f)^[k] (delimit (unary n) ++
      (delimit x ++ (delimit r ++ out)))) = (List.range n).flatMap (f x) ++ out := by
  induction n generalizing k r out with
  | zero =>
    rw [iterate_fixed (show collectStep f (delimit (unary 0) ++ (delimit x ++
      (delimit r ++ out))) = _ by simp [collectStep, unary])]
    simp [suffix3]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append] at hr ⊢
      have hl : (f x n).length ≤ r.length := by omega
      rw [iterate_succ_apply]
      simp only [collectStep, firstFrame_delimit, afterFrame_delimit, unary, List.replicate_succ,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_replicate,
        hl, decide_true, List.append_assoc]
      exact ih _ _ k (by omega) (by rw [List.length_drop]; omega)

private theorem polyTab {n : Bits → ℕ} (hn : IsPolyTime fun x => unary (n x))
    {f : Bits → ℕ → Bits} (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (f x) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let p := Polynomial.X * q
  let budget (x : Bits) := unary (p.eval (delimit (unary (n x)) ++ x).length)
  have hb : IsPolyTime budget := (polyPack hn rawId).comp (polySize p)
  have hs : IsPolyTime suffix3 := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hi := polyPack hn (polyPack rawId (polyPack hb (polyConst [])))
  convert (hi.comp ((collect_poly hf).iterate 9 (collect_growth f))).comp hs using 2 with x
  let m := (delimit (unary (n x)) ++ x).length
  have hm : n x ≤ m := by simp only [m, List.length_append, length_delimit, unary,
    List.length_replicate]; omega
  have h : ((List.range (n x)).flatMap (f x)).length ≤ (budget x).length := by
    rw [List.length_flatMap, show (budget x).length = m * q.eval m by
      simp [budget, unary, m, p]]
    refine (List.sum_le_length_nsmul _ (q.eval m) ?_).trans ?_
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at hj
      have hh := hq (delimit (unary j) ++ x)
      simp only [afterFrame_delimit, firstFrame_delimit, unary, List.length_replicate] at hh
      exact hh.trans (TM2Composition.eval_mono q (by
        simp only [m, List.length_append, length_delimit, unary, List.length_replicate]; omega))
    · simpa using Nat.mul_le_mul_right (q.eval m) hm
  dsimp only [comp_apply]
  rw [collect_run _ _ _ _ _ _ _ h, List.append_nil]
  simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
    List.length_replicate]
  omega

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp Turing TM2Program

/-! ### Computations on the canonical encoding

`Word` computes the bit encoding of a value on a raw bit string, `Test` decides a predicate
and `Size` produces a unary counter. Composing with another polynomial-time map (`pull`)
lets a computation refer to the original input inside a loop.
-/

-- The adapter follows `polyFramedLength` in
-- `CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`, using `run_raw` in place of
-- `run_framed` so the result is an unframed binary coordinate.
private theorem polyBinary : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let s := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨v, t, ht, ho, _⟩ := UnaryNat.run_raw x.length [] false s
    (by simp [s, cnt]) (by simp [s]) (by simp [s]) (by simp [s]) (by simp [s])
  exact ⟨v, t, by simpa [s, UnaryNat.component] using ht,
    by change t .O = List.map id _; simpa using ho⟩

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private abbrev Word (x : Bits → A) : Prop := IsPolyTime (fun s => bitEncode (x s))
open Classical in
private abbrev Test (p : Bits → Prop) : Prop := IsPolyTime (fun s => decide (p s))
private abbrev Size (n : Bits → ℕ) : Prop := IsPolyTime (fun s => unary (n s))

private theorem Word.pull {a : Bits → A} (ha : Word a) {g : Bits → Bits} (hg : IsPolyTime g) :
    Word fun s => a (g s) := hg.comp (show IsPolyTime _ from ha)

private theorem Size.pull {n : Bits → ℕ} (hn : Size n) {g : Bits → Bits} (hg : IsPolyTime g) :
    Size fun s => n (g s) := hg.comp (show IsPolyTime _ from hn)

private theorem Word.const (a : A) : Word fun _ => a := polyConst _
private theorem Size.const (n : ℕ) : Size fun _ => n := polyConst _

private theorem Size.word {n : Bits → ℕ} (hn : Size n) : Word n := by
  simpa only [comp_def, unary, List.length_replicate, Word, BinaryNatEncoding.bitEncode_nat]
    using IsPolyTime.comp hn polyBinary

private theorem Size.add {n m : Bits → ℕ} (hn : Size n) (hm : Size m) :
    Size fun s => n s + m s := by
  simpa only [Size, unary, List.replicate_add] using polyAppend hn hm

private theorem Size.sub {n m : Bits → ℕ} (hn : Size n) (hm : Size m) :
    Size fun s => n s - m s := by
  simpa only [Size, unary, List.length_replicate, List.drop_replicate] using polyStrip hm hn

private theorem Size.ofBits {f : Bits → Bits} (hf : IsPolyTime f) : Size fun s => (f s).length := by
  simpa [Size, unary, comp_def] using hf.comp (polySize Polynomial.X)

private theorem Test.and {p q : Bits → Prop} (hp : Test p) (hq : Test q) :
    Test fun s => p s ∧ q s := by
  classical
  simpa [Test] using IsPolyTime.combine Bool.and hp hq

private theorem Test.not {p : Bits → Prop} (hp : Test p) : Test fun s => ¬ p s := by
  classical
  simpa [Test] using polyNotB hp

private theorem Test.or {p q : Bits → Prop} (hp : Test p) (hq : Test q) :
    Test fun s => p s ∨ q s := by
  classical
  simpa [Test] using IsPolyTime.combine Bool.or hp hq

private theorem Test.imp {p q : Bits → Prop} (hp : Test p) (hq : Test q) :
    Test fun s => p s → q s := by
  simp only [imp_iff_not_or]
  exact hp.not.or hq

private theorem Word.eq {n m : Bits → ℕ} (hn : Word n) (hm : Word m) :
    Test fun s => n s = m s := by
  unfold Test
  convert polyNatEq hn hm using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [BinaryNatEncoding.bitEncode_nat]

private theorem Word.lt {n m : Bits → ℕ} (hn : Word n) (hm : Word m) :
    Test fun s => n s < m s := by
  unfold Test
  convert polyNatLt hn hm using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp [BinaryNatEncoding.bitEncode_nat]

private theorem Word.le {n m : Bits → ℕ} (hn : Word n) (hm : Word m) :
    Test fun s => n s ≤ m s := by
  simpa only [not_lt] using (hm.lt hn).not

private theorem Test.ite {p : Bits → Prop} (hp : Test p) {a b : Bits → A} (ha : Word a)
    (hb : Word b) [DecidablePred p] : Word fun s => if p s then a s else b s := by
  convert polyIte hp ha hb using 2 with s
  by_cases h : p s <;> simp [h]

private theorem Word.pair {a : Bits → A} {b : Bits → B} (ha : Word a) (hb : Word b) :
    Word fun s => (a s, b s) := polyPack ha hb

private theorem Word.fst {p : Bits → A × B} (hp : Word p) : Word fun s => (p s).1 := by
  convert IsPolyTime.comp hp polyFirstFrame using 2 with s
  exact (firstFrame_delimit (bitEncode (p s).1) (bitEncode (p s).2)).symm

private theorem Word.snd {p : Bits → A × B} (hp : Word p) : Word fun s => (p s).2 := by
  convert IsPolyTime.comp hp polyAfterFrame using 2 with s
  exact (afterFrame_delimit (bitEncode (p s).1) (bitEncode (p s).2)).symm

private theorem Word.append {l r : Bits → List A} (hl : Word l) (hr : Word r) :
    Word fun s => l s ++ r s := by
  convert polyAppend hl hr using 2 with s
  change (((l s ++ r s).map bitEncode).map delimit).flatten =
    ((l s).map bitEncode |>.map delimit).flatten ++ ((r s).map bitEncode |>.map delimit).flatten
  simp

private theorem Word.single {a : Bits → A} (ha : Word a) : Word fun s => [a s] :=
  polyPack ha (polyConst [])

private theorem marks_size (ps : List Bits) :
    marks [false] (ps.map delimit).flatten = unary ps.length := by
  rw [marks_frames]
  induction ps with
  | nil => rfl
  | cons _ _ _ => simp [unary, List.replicate_succ]

private theorem Word.length {l : Bits → List A} (hl : Word l) : Size fun s => (l s).length := by
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  convert IsPolyTime.comp hl hm using 2 with s
  change unary (l s).length = marks [false] (((l s).map bitEncode).map delimit).flatten
  rw [marks_size, List.length_map]

private theorem Word.get {l : Bits → List A} {j : Bits → ℕ}
    (hl : Word l) (hj : Word j) (d : A) : Word fun s => (l s).getD (j s) d := by
  convert polyIte (polyFrameLt hj hl) (polyFrameAt hj hl) (polyConst (bitEncode d)) using 2 with s
  rw [frameLt_decode (bitDecode_bitEncode (l s)), frameAt]
  change bitEncode _ = if decide _ = true then
    (match undelimitBlocks (((l s).map bitEncode).map delimit).flatten with
    | some bs => bs.getD (decodeNat (bitEncode (j s))) []
    | none => []) else _
  rw [undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]
  by_cases h : j s < (l s).length <;> simp [h, List.getD_eq_getElem?_getD]

private theorem Word.tab {n : Bits → ℕ} (hn : Size n) {f : Bits → ℕ → List A}
    (hf : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (i : Bits → ℕ), Size i →
      Word fun s => f (g s) (i s)) : Word fun s => (List.range (n s)).flatMap (f s) := by
  have h := polyTab (n := n) hn (f := fun s i => bitEncode (f s i))
    (hf _ polyAfterFrame _ (Size.ofBits polyFirstFrame))
  convert h using 2 with s
  dsimp only
  generalize List.range (n s) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih]
    change (((f s i ++ l.flatMap (f s)).map bitEncode).map delimit).flatten =
      ((f s i).map bitEncode |>.map delimit).flatten ++
        ((l.flatMap (f s)).map bitEncode |>.map delimit).flatten
    simp

private theorem Word.range {n : Bits → ℕ} (hn : Size n) : Word fun s => List.range (n s) := by
  simpa using Word.tab hn (f := fun _ i => [i]) (fun _ _ _ h => h.word.single)

private theorem Word.flat {l : Bits → List A} (hl : Word l) (d : A) {f : Bits → A → List B}
    (hf : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (a : Bits → A), Word a →
      Word fun s => f (g s) (a s)) : Word fun s => (l s).flatMap (f s) := by
  have ht := Word.tab hl.length (f := fun s i => f s ((l s).getD i d))
    (fun g hg i hi => hf _ hg _ ((hl.pull hg).get hi.word d))
  convert ht using 2 with s
  rw [← List.flatMap_map (fun i => (l s).getD i d) (f s), EmitClique.map_getD_range]

open Classical in
private noncomputable def select (l : List A) (p : A → Prop) := l.filter fun a => decide (p a)

private theorem Word.keep {l : Bits → List A} (hl : Word l) (d : A) {p : Bits → A → Prop}
    (hp : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (a : Bits → A), Word a →
      Test fun s => p (g s) (a s)) : Word fun s => select (l s) (p s) := by
  classical
  have ht := hl.flat d (f := fun s a => if p s a then [a] else [])
    (fun g hg a ha => (hp g hg a ha).ite ha.single (Word.const []))
  have he (s : Bits) (t : List A) :
      select t (p s) = t.flatMap (fun a => if p s a then [a] else []) := by
    induction t with
    | nil => rfl
    | cons b t ih =>
      unfold select at *
      by_cases h : p s b <;> simp [h, ih]
  simp_rw [he]
  exact ht

private theorem Test.all {l : Bits → List A} (hl : Word l) (d : A) {p : Bits → A → Prop}
    (hp : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (a : Bits → A), Word a →
      Test fun s => p (g s) (a s)) : Test fun s => ∀ a ∈ l s, p s a := by
  have ht := hl.keep d (p := fun s a => ¬ p s a) (fun g hg a ha => (hp g hg a ha).not)
  simpa [select, List.filter_eq_nil_iff] using ht.length.word.eq (Word.const 0)

private theorem Test.some {l : Bits → List A} (hl : Word l) (d : A) {p : Bits → A → Prop}
    (hp : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (a : Bits → A), Word a →
      Test fun s => p (g s) (a s)) : Test fun s => ∃ a ∈ l s, p s a := by
  have ht := Test.all hl d (p := fun s a => ¬ p s a) (fun g hg a ha => (hp g hg a ha).not)
  simpa using ht.not

private theorem Test.upto {n : Bits → ℕ} (hn : Size n) {p : Bits → ℕ → Prop}
    (hp : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (i : Bits → ℕ), Word i →
      Test fun s => p (g s) (i s)) : Test fun s => ∀ i < n s, p s i := by
  simpa using Test.all (Word.range hn) 0 hp

private theorem Test.chain {l : Bits → List A} (hl : Word l) (d : A) {p : Bits → A → A → Prop}
    (hp : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (a b : Bits → A), Word a → Word b →
      Test fun s => p (g s) (a s) (b s)) : Test fun s => (l s).IsChain (p s) := by
  classical
  have ht := Word.tab (hl.length.sub (Size.const 1))
    (f := fun s i => if p s ((l s).getD i d) ((l s).getD (i + 1) d) then [] else [(0 : ℕ)])
    (fun g hg i hi => (hp _ hg _ _ ((hl.pull hg).get hi.word d)
      ((hl.pull hg).get (hi.add (Size.const 1)).word d)).ite (Word.const []) (Word.const [0]))
  have he (s : Bits) : (l s).IsChain (p s) ↔ ((List.range ((l s).length - 1)).flatMap fun i =>
      if p s ((l s).getD i d) ((l s).getD (i + 1) d) then [] else [(0 : ℕ)]).length = 0 := by
    rw [List.isChain_iff_getElem, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    simp only [List.mem_range, Nat.lt_sub_iff_add_lt]
    exact forall_congr' fun i => forall_congr' fun h => by
      simp [List.getD_eq_getElem?_getD, h, Nat.lt_of_succ_lt h]
  simp_rw [he]
  exact ht.length.word.eq (Word.const 0)

/-! ### Canonicalizing the results of successful decodings -/

private def Normal (A : Type) [BitstringEncoding A] : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ (s : Bits) (a : A), bitDecode s = some a → f s = bitEncode a

private theorem Normal.nat : Normal ℕ := by
  refine ⟨_, FramedCNF.NormalizeMachine.isPolyTime_normalizeNat, fun s a h => ?_⟩
  change some (decodeNat s) = some a at h
  rw [FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj h, BinaryNatEncoding.bitEncode_nat]

private theorem Normal.pair (ha : Normal A) (hb : Normal B) : Normal (A × B) := by
  obtain ⟨f, hf, ef⟩ := ha
  obtain ⟨g, hg, eg⟩ := hb
  refine ⟨_, polyPack (polyFirstFrame.comp hf) (polyAfterFrame.comp hg), ?_⟩
  rintro s ⟨a, b⟩ h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  dsimp only [comp_apply]
  rw [ef _ _ h₁, eg _ _ h₂]
  rfl

private theorem Normal.list (ha : Normal A) : Normal (List A) := by
  obtain ⟨f, hf, ef⟩ := ha
  have hm : IsPolyTime (marks [false]) := polyBlocks _ _ _
  have htab := polyTab (Size.ofBits hm) (f := fun s i => delimit (f (frameAt (encodeNat i) s)))
    (((polyFrameAt (polyFirstFrame.comp polyBinary) polyAfterFrame).comp hf).comp polyDelimit)
  refine ⟨_, htab, ?_⟩
  intro s l h
  obtain ⟨bs, hb, hl⟩ := Option.bind_eq_some_iff.mp
    (show (undelimitBlocks s).bind (List.mapM bitDecode) = some l from h)
  have hs := blocks_decode_sound hb
  have ha := List.mapM_eq_some_iff_forall₂.mp hl
  have he : bs.map f = l.map bitEncode := by
    clear h hb hs hl
    induction ha with
    | nil => rfl
    | cons h _ ih => simp [ef _ _ h, ih]
  have hlen : (marks [false] s).length = bs.length := by
    rw [hs, marks_size, unary, List.length_replicate]
  rw [hlen]
  simp only [frameAt, hb, decode_encodeNat]
  change _ = ((l.map bitEncode).map delimit).flatten
  rw [← he, List.map_map, ← List.flatMap_def]
  conv_rhs =>
    arg 2
    rw [← EmitClique.map_getD_range bs []]
  rw [List.flatMap_map]
  rfl

private theorem Normal.default (ha : Normal A) (hd : PolyDecodable A) (d : A)
    {s : Bits → Bits} (hs : IsPolyTime s) : Word fun x => (bitDecode (s x)).getD d := by
  obtain ⟨f, hf, he⟩ := ha
  convert polyIte (hd _ hs) (hs.comp hf) (polyConst (bitEncode d)) using 2 with x
  cases hx : bitDecode (α := A) (s x) with
  | none => simp [hx]
  | some a => simp [comp_apply, hx, he _ _ hx]

/-! ### The certificate and its polynomial-time check -/

open BkVPGRecognition (GridAdj IsGridPath)

private abbrev Pt := ℕ × ℕ
private abbrev Cert := List Pt × List (List Pt)
private abbrev origin : Pt := (0, 0)

private def walkStep (v : List Pt) (a b : Pt) : Prop := a ∈ v ∧ b ∈ v ∧ GridAdj a b

private def reaches (c : Cert) (a b : Pt) : Prop :=
  ∃ t ∈ c.2, t.IsChainFromTo (walkStep c.1) a b

private def closed (c : Cert) : Prop :=
  ∀ p ∈ c.1, reaches c p p ∧
    ∀ a ∈ c.1, reaches c p a → ∀ b ∈ c.1, GridAdj a b → reaches c p b

private noncomputable def compAt (c : Cert) (a : Pt) := select c.1 (reaches c a)

private def shifted (k a b x y : ℕ) : Prop :=
  ∃ z ∈ List.range (k + k + 1), x + b = z ∧ y + a = z

private def extendsOne (k : ℕ) (v w : List Pt) : Prop :=
  w.length = v.length + 1 ∧ ∃ a ∈ v, ∃ b ∈ w, ∀ x ∈ v, ∃ y ∈ w,
    shifted k a.1 b.1 x.1 y.1 ∧ shifted k a.2 b.2 x.2 y.2

private def width (i : EvolominoInstance) := (i.1.getD 0 []).length
private def side (i : EvolominoInstance) := i.1.length + width i

private def check (i : EvolominoInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.1.Nodup ∧ closed c ∧ (∀ p ∈ c.1, kind i p ≠ 1) ∧
  (∀ r < i.1.length, ∀ j < width i, kind i (r, j) = 2 → (r, j) ∈ c.1) ∧
  (∀ p ∈ c.1, (select (compAt c p) fun q => ∃ A ∈ i.2, q ∈ A).length = 1) ∧
  (∀ A ∈ i.2, 2 ≤ (select A (· ∈ c.1)).length) ∧
    ∀ A ∈ i.2, (select A (· ∈ c.1)).IsChain
      (fun p q => extendsOne (side i) (compAt c p) (compAt c q))

-- A two-element instance of the SUBSET-SUM verifier checks an addition, as in
-- `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`.
private theorem Word.sumEq {a b t : Bits → ℕ} (ha : Word a) (hb : Word b) (ht : Word t) :
    Test fun s => a s + b s = t s := by
  have hl := ht.pair (ha.single.append hb.single)
  convert (polyPair hl (polyConst [true, true])).comp isPolyTime_ssCheck using 2 with s
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change a s + b s = t s ↔ SSVerify.ssCheck (encodeSS [a s, b s] (t s)) [true, true] = true
  rw [SSVerify.ssCheck_encode]
  simp [SSVerify.pick]

private theorem Word.same {a b : Bits → Pt} (ha : Word a) (hb : Word b) :
    Test fun s => a s = b s := by
  simp only [Prod.ext_iff]
  exact (ha.fst.eq hb.fst).and (ha.snd.eq hb.snd)

private theorem Word.adj {a b : Bits → Pt} (ha : Word a) (hb : Word b) :
    Test fun s => GridAdj (a s) (b s) := by
  have ho := Word.const (1 : ℕ)
  exact ((ha.fst.eq hb.fst).and ((ha.snd.sumEq ho hb.snd).or (hb.snd.sumEq ho ha.snd))).or
    ((ha.snd.eq hb.snd).and ((ha.fst.sumEq ho hb.fst).or (hb.fst.sumEq ho ha.fst)))

private theorem Word.mem {a : Bits → Pt} {l : Bits → List Pt} (ha : Word a) (hl : Word l) :
    Test fun s => a s ∈ l s := by
  simpa using Test.some hl origin (p := fun s b => b = a s)
    (fun _ hg _ hb => hb.same (ha.pull hg))

private theorem Word.distinct {l : Bits → List Pt} (hl : Word l) :
    Test fun s => (l s).Nodup := by
  have he (v : List Pt) : v.Nodup ↔ ∀ i < v.length, ∀ j < v.length,
      i < j → v.getD i origin ≠ v.getD j origin := by
    simp only [List.Nodup, List.pairwise_iff_getElem]
    constructor
    · intro h i hi j hj hij
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact h i j hi hj hij
    · intro h i j hi hj hij
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using h i hi j hj hij
  simp_rw [he]
  apply Test.upto hl.length
  intro g hg i hi
  apply Test.upto (hl.pull hg).length
  intro k hk j hj
  have hv := (hl.pull hg).pull hk
  exact ((hi.pull hk).lt hj).imp ((hv.get (hi.pull hk) origin).same (hv.get hj origin)).not

private theorem Word.route {l : Bits → List Pt} (hl : Word l) :
    Test fun s => IsGridPath (l s) := by
  simp only [IsGridPath, ← List.length_pos_iff]
  refine ((Word.const 0).lt hl.length.word).and (hl.distinct.and ?_)
  exact Test.chain hl origin (p := fun _ => GridAdj) (fun _ _ _ _ a b => a.adj b)

private theorem Word.cell {i : Bits → EvolominoInstance} {p : Bits → Pt}
    (hi : Word i) (hp : Word p) : Word fun s => kind (i s) (p s) :=
  (hi.fst.get hp.fst []).get hp.snd 1

private theorem Word.widthSize {i : Bits → EvolominoInstance} (hi : Word i) :
    Size fun s => width (i s) := (hi.fst.get (Word.const 0) []).length

private theorem Word.wf {i : Bits → EvolominoInstance} (hi : Word i) :
    Test fun s => WellFormed (i s) := by
  have hf : Word (fun s => (i s).2.flatten) := by
    simpa using hi.snd.flat [] (f := fun _ a => a) (fun _ _ _ h => h)
  have hw (a : EvolominoInstance) : (a.1.headD []).length = width a := by
    unfold width
    cases a.1 <;> rfl
  simp only [WellFormed, hw]
  refine ((Word.const 0).lt hi.fst.length.word).and (((Word.const 0).lt hi.widthSize.word).and
    (Test.and ?_ (Test.and ?_ (Test.and ?_ hf.distinct))))
  · apply Test.all hi.fst []
    intro g hg r hr
    exact hr.length.word.eq (hi.pull hg).widthSize.word
  · apply Test.all hi.fst []
    intro g hg r hr
    apply Test.all hr 0
    intro k hk e he
    exact he.le (Word.const 2)
  · apply Test.all hi.snd []
    intro g hg A hA
    refine hA.route.and (((Word.const 2).le hA.length.word).and ?_)
    apply Test.all hA origin
    intro k hk p hp
    exact (((hi.pull hg).pull hk |>.cell hp).eq (Word.const 1)).not

private theorem Word.reach {c : Bits → Cert} {a b : Bits → Pt} (hc : Word c)
    (ha : Word a) (hb : Word b) : Test fun s => reaches (c s) (a s) (b s) := by
  have he (l : List Pt) (v : List Pt) (p q : Pt) :
      l.IsChainFromTo (walkStep v) p q ↔ l.IsChain (walkStep v) ∧ 0 < l.length ∧
        l.getD 0 origin = p ∧ l.getD (l.length - 1) origin = q := by
    constructor
    · intro h
      have h₀ := h.length_pos
      rw [List.getD_eq_getElem _ _ h₀, List.getD_eq_getElem _ _ (by omega)]
      exact ⟨h.isChain, h₀, h.getElem_zero, h.getElem_length_sub_one⟩
    · rintro ⟨h, hl, hp, hq⟩
      rw [List.getD_eq_getElem _ _ hl, List.getElem_zero] at hp
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_length_sub_one_eq_getLast] at hq
      exact ⟨h, List.length_pos_iff.mp hl, hp, hq⟩
  simp only [reaches, he]
  apply Test.some hc.snd []
  intro g hg t ht
  refine Test.and ?_ (((Word.const 0).lt ht.length.word).and
    (((ht.get (Word.const 0) origin).same (ha.pull hg)).and
      ((ht.get (ht.length.sub (Size.const 1)).word origin).same (hb.pull hg))))
  apply Test.chain ht origin
  intro k hk x y hx hy
  have hv := ((hc.pull hg).pull hk).fst
  exact (hx.mem hv).and ((hy.mem hv).and (hx.adj hy))

private theorem Word.isClosed {c : Bits → Cert} (hc : Word c) : Test fun s => closed (c s) := by
  unfold closed
  apply Test.all hc.fst origin
  intro g hg p hp
  have hc₁ := hc.pull hg
  refine (hc₁.reach hp hp).and ?_
  apply Test.all hc₁.fst origin
  intro k hk a ha
  have hc₂ := hc₁.pull hk
  refine (hc₂.reach (hp.pull hk) ha).imp ?_
  apply Test.all hc₂.fst origin
  intro u hu b hb
  exact ((ha.pull hu).adj hb).imp ((hc₂.pull hu).reach ((hp.pull hk).pull hu) hb)

private theorem Word.component {c : Bits → Cert} {a : Bits → Pt} (hc : Word c) (ha : Word a) :
    Word fun s => compAt (c s) (a s) := by
  unfold compAt
  apply Word.keep hc.fst origin
  intro g hg b hb
  exact (hc.pull hg).reach (ha.pull hg) hb

private theorem Word.shiftCheck {k a b x y : Bits → ℕ} (hk : Size k) (ha : Word a)
    (hb : Word b) (hx : Word x) (hy : Word y) :
    Test fun s => shifted (k s) (a s) (b s) (x s) (y s) := by
  unfold shifted
  apply Test.some (Word.range ((hk.add hk).add (Size.const 1))) 0
  intro g hg z hz
  exact ((hx.pull hg).sumEq (hb.pull hg) hz).and ((hy.pull hg).sumEq (ha.pull hg) hz)

private theorem Word.growth {k : Bits → ℕ} {v w : Bits → List Pt} (hk : Size k)
    (hv : Word v) (hw : Word w) : Test fun s => extendsOne (k s) (v s) (w s) := by
  unfold extendsOne
  refine (hw.length.word.eq (hv.length.add (Size.const 1)).word).and ?_
  apply Test.some hv origin
  intro g hg a ha
  apply Test.some (hw.pull hg) origin
  intro h hh b hb
  apply Test.all ((hv.pull hg).pull hh) origin
  intro u hu x hx
  apply Test.some (((hw.pull hg).pull hh).pull hu) origin
  intro t ht y hy
  have hK := (((hk.pull hg).pull hh).pull hu).pull ht
  have hA := ((ha.pull hh).pull hu).pull ht
  have hB := (hb.pull hu).pull ht
  exact (Word.shiftCheck hK hA.fst hB.fst (hx.pull ht).fst hy.fst).and
    (Word.shiftCheck hK hA.snd hB.snd (hx.pull ht).snd hy.snd)

private theorem Word.marked {l : Bits → List Pt} {c : Bits → Cert} (hl : Word l) (hc : Word c) :
    Word fun s => select (l s) (· ∈ (c s).1) := by
  apply Word.keep hl origin
  intro g hg a ha
  exact ha.mem (hc.pull hg).fst

private theorem Word.verify {i : Bits → EvolominoInstance} {c : Bits → Cert}
    (hi : Word i) (hc : Word c) : Test fun s => check (i s) (c s) := by
  unfold check
  refine hi.wf.and (hc.fst.distinct.and (hc.isClosed.and
    (Test.and ?_ (Test.and ?_ (Test.and ?_ (Test.and ?_ ?_))))))
  · apply Test.all hc.fst origin
    intro g hg p hp
    exact (((hi.pull hg).cell hp).eq (Word.const 1)).not
  · apply Test.upto hi.fst.length
    intro g hg r hr
    apply Test.upto (hi.pull hg).widthSize
    intro u hu j hj
    have hp := (hr.pull hu).pair hj
    exact ((((hi.pull hg).pull hu).cell hp).eq (Word.const 2)).imp
      (hp.mem ((hc.pull hg).pull hu).fst)
  · apply Test.all hc.fst origin
    intro g hg p hp
    apply Word.eq _ (Word.const 1)
    apply Size.word
    apply Word.length
    apply Word.keep ((hc.pull hg).component hp) origin
    intro u hu q hq
    apply Test.some ((hi.pull hg).pull hu).snd []
    intro t ht A hA
    exact (hq.pull ht).mem hA
  · apply Test.all hi.snd []
    intro g hg A hA
    exact (Word.const 2).le (hA.marked (hc.pull hg)).length.word
  · apply Test.all hi.snd []
    intro g hg A hA
    apply Test.chain (hA.marked (hc.pull hg)) origin
    intro u hu p q hp hq
    have h := (hc.pull hg).pull hu
    exact Word.growth (((hi.fst.length.add hi.widthSize).pull hg).pull hu)
      (h.component hp) (h.component hq)

/-! ### Exactness of the proposed blocks and translations -/

private theorem row_head (i : EvolominoInstance) : (i.1.headD []).length = width i := by
  unfold width
  cases i.1 <;> rfl

private theorem inside {i : EvolominoInstance} (hw : WellFormed i) {p : Pt} (hp : kind i p ≠ 1) :
    p.1 < i.1.length ∧ p.2 < width i := by
  unfold kind at hp
  by_cases h : p.1 < i.1.length
  · rw [List.getD_eq_getElem _ _ h] at hp
    have hrow := hw.2.2.1 _ (List.getElem_mem h)
    rw [row_head] at hrow
    refine ⟨h, ?_⟩
    by_contra! hn
    exact hp (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
  · have he : i.1.getD p.1 [] = [] := by simp [List.getD_eq_getElem?_getD, h]
    rw [he] at hp
    exact (hp rfl).elim

private theorem reached_iff {c : Cert} (hc : closed c) (p : Pt) (hp : p ∈ c.1) (q : Pt) :
    reaches c p q ↔ Linked c.1.toFinset p q := by
  have e : walkStep c.1 = fun a b => a ∈ c.1.toFinset ∧ b ∈ c.1.toFinset ∧ GridAdj a b := by
    funext a b
    simp [walkStep]
  unfold Linked
  rw [← e]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ht.reflTransGen
  · intro h
    induction h with
    | refl => exact (hc _ hp).1
    | tail _ h ih => exact (hc _ hp).2 _ h.1 ih _ h.2.1 h.2.2

private theorem comp_eq {c : Cert} (hc : closed c) {p : Pt} (hp : p ∈ c.1) :
    (compAt c p).toFinset = block c.1.toFinset p := by
  ext q
  simp [compAt, select, block, reached_iff hc p hp]

private theorem extend_iff {k : ℕ} {v w : List Pt} (hv : v.Nodup) (hw : w.Nodup)
    (hn : v ≠ []) (hb : ∀ a ∈ v, a.1 ≤ k ∧ a.2 ≤ k) (hc : ∀ b ∈ w, b.1 ≤ k ∧ b.2 ≤ k) :
    extendsOne k v w ↔ Evolves v.toFinset w.toFinset := by
  simp only [extendsOne, Evolves, List.toFinset_card_of_nodup hv,
    List.toFinset_card_of_nodup hw, List.mem_toFinset]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, _, b, _, h⟩
    refine ⟨(b.1 : ℤ) - a.1, (b.2 : ℤ) - a.2, ?_⟩
    intro x hx
    obtain ⟨y, hy, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := h x hx
    exact ⟨y, hy, by omega, by omega⟩
  · rintro ⟨r, s, h⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨b, hbw, h₁, h₂⟩ := h a ha
    refine ⟨a, ha, b, hbw, ?_⟩
    intro x hx
    obtain ⟨y, hy, h₃, h₄⟩ := h x hx
    have := hb _ hx
    have := hc _ hbw
    refine ⟨y, hy, ⟨x.1 + b.1, List.mem_range.mpr (by omega), rfl, by omega⟩,
      ⟨x.2 + b.2, List.mem_range.mpr (by omega), rfl, by omega⟩⟩

private theorem check_iff {i : EvolominoInstance} {c : Cert} (hw : WellFormed i)
    (hd : c.1.Nodup) (hc : closed c) (hv : ∀ p ∈ c.1, kind i p ≠ 1) :
    check i c ↔ Solves i c.1.toFinset := by
  have pre : (∀ r < i.1.length, ∀ j < width i, kind i (r, j) = 2 → (r, j) ∈ c.1) ↔
      (∀ p, kind i p = 2 → p ∈ c.1.toFinset) := by
    constructor
    · intro h p hp
      have hh := inside hw (p := p) (by omega)
      exact List.mem_toFinset.mpr (h _ hh.1 _ hh.2 hp)
    · intro h r _ j _ hj
      exact List.mem_toFinset.mp (h _ hj)
  have one (p : Pt) (hp : p ∈ c.1) : (select (compAt c p) fun q => ∃ A ∈ i.2, q ∈ A).length =
      ((block c.1.toFinset p).filter fun q => ∃ A ∈ i.2, q ∈ A).card := by
    have hnd : (compAt c p).Nodup := hd.filter _
    rw [← comp_eq hc hp]
    unfold select
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext q
    simp
  have hits (l : List Pt) : select l (· ∈ c.1) = l.filter (· ∈ c.1.toFinset) := by
    unfold select
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp
  have chain (l : List Pt) :
      (select l (· ∈ c.1)).IsChain (fun p q => extendsOne (side i) (compAt c p) (compAt c q)) ↔
      ((l.filter (· ∈ c.1.toFinset)).map (block c.1.toFinset)).IsChain Evolves := by
    rw [← hits, List.isChain_map]
    apply List.IsChain.iff_of_mem_imp
    intro p q hp hq
    have h₁ := (show p ∈ c.1 from by simpa [select] using (List.mem_filter.mp hp).2)
    have h₂ := (show q ∈ c.1 from by simpa [select] using (List.mem_filter.mp hq).2)
    have bd (x : Pt) : ∀ a ∈ compAt c x, a.1 ≤ side i ∧ a.2 ≤ side i := by
      intro a ha
      have hm : a ∈ c.1 := (List.mem_filter.mp ha).1
      have := inside hw (hv _ hm)
      unfold side
      omega
    have hn : compAt c p ≠ [] := by
      have hm : p ∈ compAt c p := by simp [compAt, select, h₁, (hc p h₁).1]
      exact List.ne_nil_of_mem hm
    rw [← comp_eq hc h₁, ← comp_eq hc h₂]
    exact extend_iff (hd.filter _) (hd.filter _) hn (bd _) (bd _)
  simp only [check, Solves, hw, hd, hc, true_and, pre, chain]
  simp only [hits, List.mem_toFinset]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun p => forall_congr' fun h => by rw [one p h]

/-! ### A polynomial bound on certificates -/

private theorem short_walk {v : List Pt} {a b : Pt} (ha : a ∈ v)
    (h : Relation.ReflTransGen (walkStep v) a b) :
    ∃ t : List Pt, t.IsChainFromTo (walkStep v) a b ∧ t.length ≤ v.length ∧ ∀ p ∈ t, p ∈ v := by
  have he : ∃ t : List Pt, t.IsChainFromTo (walkStep v) a b := by
    induction h with
    | refl => exact ⟨_, List.isChainFromTo_singleton⟩
    | tail _ h ih => obtain ⟨t, ht⟩ := ih; exact ⟨_, ht.snoc h⟩
  obtain ⟨t, ht⟩ := he
  obtain ⟨w, hw, hn⟩ := ht.exists_nodup
  have hs : ∀ p ∈ w, p ∈ v := by
    intro p hp
    have aux {q : Pt} (h : Relation.ReflTransGen (walkStep v) a q) : q ∈ v := by
      cases h with
      | refl => exact ha
      | tail _ h => exact h.2.1
    exact aux (hw.reflTransGen_of_mem hp)
  exact ⟨w, hw, hn.length_le_of_subset hs, hs⟩

private theorem cert_exists (v : List Pt) : ∃ paths : List (List Pt),
    closed (v, paths) ∧ paths.length ≤ v.length * v.length ∧
      ∀ t ∈ paths, t.length ≤ v.length ∧ ∀ p ∈ t, p ∈ v := by
  have h (e : Pt × Pt) : ∃ t : List Pt,
      (e.1 ∈ v → Relation.ReflTransGen (walkStep v) e.1 e.2 →
        t.IsChainFromTo (walkStep v) e.1 e.2) ∧
      t.length ≤ v.length ∧ ∀ p ∈ t, p ∈ v := by
    by_cases hh : e.1 ∈ v ∧ Relation.ReflTransGen (walkStep v) e.1 e.2
    · obtain ⟨t, ht, hw⟩ := short_walk hh.1 hh.2
      exact ⟨t, fun _ _ => ht, hw⟩
    · exact ⟨[], fun ha hb => (hh ⟨ha, hb⟩).elim, by simp⟩
  choose f hf using h
  let c : Cert := (v, (v.product v).map f)
  have hr {p q : Pt} (hp : p ∈ v) (hq : q ∈ v) (h : Relation.ReflTransGen (walkStep v) p q) :
      reaches c p q := ⟨_, List.mem_map.mpr ⟨(p, q), List.mem_product.mpr ⟨hp, hq⟩, rfl⟩,
        (hf (p, q)).1 hp h⟩
  refine ⟨c.2, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hr hp hp .refl, ?_⟩
    rintro a ha ⟨t, _, ht⟩ b hb hab
    exact hr hp hb (ht.reflTransGen.tail ⟨ha, hb, hab⟩)
  · change ((v ×ˢ v).map f).length ≤ _
    rw [List.length_map, List.length_product]
  · intro t ht
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
    exact (hf e).2

private theorem code_bound (l : List A) {n m : ℕ} (hn : l.length ≤ n)
    (hm : ∀ a ∈ l, (bitEncode a).length ≤ m) : (bitEncode l).length ≤ n * (2 * m + 1) := by
  change (((l.map bitEncode).map delimit).flatten).length ≤ _
  rw [List.length_flatten]
  refine (List.sum_le_length_nsmul _ (2 * m + 1) ?_).trans ?_
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩ := hx
    rw [length_delimit]
    have := hm a ha
    omega
  · simpa using Nat.mul_le_mul_right (2 * m + 1) hn

private noncomputable def limit : Polynomial ℕ :=
  let n := Polynomial.X
  let m := n * n
  let w := m * (Polynomial.C 2 * (Polynomial.C 4 * n + 1) + 1)
  Polynomial.C 2 * w + 1 + m * m * (Polynomial.C 2 * w + 1)

private theorem short_cert {x : Bits} {i : EvolominoInstance} (hd : bitDecode x = some i)
    (hw : WellFormed i) {S : Finset Pt} (h : Solves i S) :
    ∃ c : Cert, (bitEncode c).length ≤ limit.eval x.length ∧ check i c := by
  have hr : i.1.length ≤ x.length := decoded_fst_list_length_le hd
  have hj : width i ≤ x.length := by
    obtain ⟨u, v, he, hu, _⟩ := decoded_pair_parts hd
    have ht := sum_le_of_decode List.length (fun _ _ hd => decoded_list_length_le hd) hu
    have hw' : width i ≤ (i.1.map List.length).sum := by
      unfold width
      cases i.1 with
      | nil => exact Nat.zero_le _
      | cons a t => simp
    rw [he, List.length_append, length_delimit]
    omega
  have hin {p : Pt} (hp : p ∈ S) : p.1 < x.length ∧ p.2 < x.length := by
    have := inside hw (h.1 _ hp)
    omega
  let m := x.length * x.length
  have hc : S.toList.length ≤ m := by
    rw [Finset.length_toList]
    have hm : S ⊆ Finset.range x.length ×ˢ Finset.range x.length := by
      intro p hp
      simpa using hin hp
    simpa [m] using Finset.card_le_card hm
  obtain ⟨ts, hts, hlen, ht⟩ := cert_exists S.toList
  refine ⟨(S.toList, ts), ?_, (check_iff hw S.nodup_toList hts ?_).mpr ?_⟩
  · have hb (p : Pt) (hp : p ∈ S.toList) : (bitEncode p).length ≤ 4 * x.length + 1 := by
      obtain ⟨h₁, h₂⟩ := hin (Finset.mem_toList.mp hp)
      have h₃ := Nat.size_le.mpr (h₁.trans (Nat.lt_two_pow_self))
      have h₄ := Nat.size_le.mpr (h₂.trans (Nat.lt_two_pow_self))
      exact (BinaryNatEncoding.bitEncode_pair_nat_length_le p).trans (by omega)
    have hv := code_bound _ hc hb
    have ht' := code_bound ts (hlen.trans (Nat.mul_le_mul hc hc))
      (fun t h => code_bound t ((ht t h).1.trans hc) (fun p hp => hb p ((ht t h).2 p hp)))
    change (delimit (bitEncode S.toList) ++ bitEncode ts).length ≤ _
    simp only [List.length_append, length_delimit, limit, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _) ht'
  · simpa using h.1
  · simpa using h

/-! ### Membership on arbitrary bit strings -/

private def accepts (x w : Bits) : Prop :=
  (bitDecode (α := EvolominoInstance) x).isSome = true ∧
    (bitDecode (α := Cert) w).isSome = true ∧
    check ((bitDecode x).getD ([], [])) ((bitDecode w).getD ([], []))

private theorem test_decode {s : Bits → Bits} (hs : IsPolyTime s) (hd : PolyDecodable A) :
    Test fun x => (bitDecode (α := A) (s x)).isSome = true := by
  convert hd s hs using 2 with x
  apply Bool.eq_iff_iff.mpr
  simp

open Classical in
private noncomputable def verifier (a : Bits × Bits) : Bool := decide (accepts a.1 a.2)

private theorem verifier_poly : IsPolyTime verifier := by
  classical
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hpt := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hd := polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (polyDecodable_list hpt)
  have he := polyDecodable_prod hpt (polyDecodable_list hpt)
  have nt := (Normal.nat.pair Normal.nat).list
  have hi := (Normal.nat.list.list.pair nt.list).default hd ([], []) hx
  have hc := (nt.pair nt.list).default he ([], []) hw
  have h : Test fun x => accepts (unframeBits (firstFrame x)) (unframeBits (afterFrame x)) :=
    (test_decode hx hd).and ((test_decode hw he).and (hi.verify hc))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  change decide (accepts (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))) = verifier (x, w)
  simp [unframeBits_encode, verifier]

private theorem membership : evolominoDec ∈ NP := by
  refine ⟨limit, verifier, verifier_poly, fun x => ?_⟩
  simp only [evolominoDec, verifier, decide_eq_true_eq]
  unfold accepts
  cases hd : bitDecode (α := EvolominoInstance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.isSome_some, true_and, Option.getD_some]
    constructor
    · rintro ⟨hw, S, h⟩
      obtain ⟨c, hb, hc⟩ := short_cert hd hw h
      exact ⟨bitEncode c, hb, by simp [hc]⟩
    · rintro ⟨w, _, hw, h⟩
      obtain ⟨c, he⟩ := Option.isSome_iff_exists.mp hw
      rw [he, Option.getD_some] at h
      exact ⟨h.1, c.1.toFinset, (check_iff h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h⟩

/-! ### Converting dense SAT, including a final unfinished clause -/

open DenseSAT (Clause decodeAux decodeCNF)
open DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap delimit_eq)

private def label : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2

private def dataBits (l : Bits) := l.flatMap fun b => [true, b]
private def chunk (c : Clause) := dataBits (bitEncode (c.reverse.map label))
private def fieldCode (v : Option Bool) := dataBits (delimit (bitEncode (label v)))

private def readPair : Option Bool → Bool → Option Bool × Bits
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, fieldCode none)
  | some true, b => (none, fieldCode (some (!b)))

-- Always emit one final row, then ignore it. This also ignores an unmatched last bit.
private def rowsRaw (x : Bits) := scan readPair (fun _ => [false]) none x

private theorem chunk_cons (c : Clause) (v : Option Bool) :
    chunk (v :: c) = chunk c ++ fieldCode v := by
  simp only [chunk, dataBits, fieldCode, List.reverse_cons, List.map_append, List.map_cons,
    List.map_nil, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

private theorem chunk_finish (c : Clause) (s : Bits) :
    chunk c ++ (false :: s) = delimit (bitEncode (c.reverse.map label)) ++ s := by
  rw [delimit_eq, List.append_assoc]
  rfl

private theorem parse_acc (x : Bits) (c : Clause) : ∃ t : List ℕ,
    chunk c ++ rowsRaw x = bitEncode (((decodeAux x c).map (List.map label)) ++ [t]) := by
  induction x, c using decodeAux.induct with
  | case1 r c ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    change chunk c ++ (false :: rowsRaw r) = _
    rw [chunk_finish, decodeAux, List.map_cons, List.cons_append, bitEncode_cons, ← ht]
    rfl
  | case2 r c ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    change chunk c ++ (fieldCode none ++ rowsRaw r) = _
    rw [← List.append_assoc, ← chunk_cons, decodeAux]
    exact ht
  | case3 b r c ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    change chunk c ++ (fieldCode (some (!b)) ++ rowsRaw r) = _
    rw [← List.append_assoc, ← chunk_cons, decodeAux]
    exact ht
  | case4 r c h₁ h₂ h₃ =>
    refine ⟨c.reverse.map label, ?_⟩
    have h : rowsRaw r = [false] := by
      rcases r with _ | ⟨b, _ | ⟨a, r⟩⟩
      · rfl
      · rfl
      · cases b <;> cases a <;> grind
    rw [h, chunk_finish, decodeAux.eq_4 _ _ h₁ h₂ h₃, List.map_nil, List.nil_append,
      bitEncode_cons]
    rfl

private def table (x : Bits) : List (List ℕ) := (bitDecode (rowsRaw x)).getD []

private theorem table_spec (x : Bits) :
    ∃ t, table x = (decodeCNF x).map (List.map label) ++ [t] ∧ bitEncode (table x) = rowsRaw x := by
  obtain ⟨t, h⟩ := parse_acc x []
  change rowsRaw x = bitEncode ((decodeCNF x).map (List.map label) ++ [t]) at h
  exact ⟨t, by simp [table, h]⟩

private def translate (x : Bits) : Layout.Formula where
  n := x.length
  m := (table x).length - 1
  has i j b := ((table x).getD i []).getD j 0 = label (some b)

private theorem row_count (x : Bits) : (translate x).m = (decodeCNF x).length := by
  obtain ⟨t, h, _⟩ := table_spec x
  simp [translate, h]

private theorem has_iff (x : Bits) {i : ℕ} (hi : i < (decodeCNF x).length) (j : ℕ) (b : Bool) :
    (translate x).has i j b ↔ (decodeCNF x)[i][j]? = some (some b) := by
  obtain ⟨t, h, _⟩ := table_spec x
  have h₁ : i < ((decodeCNF x).map (List.map label)).length := by simpa using hi
  simp only [translate, h, List.getD_append _ _ _ _ h₁, List.getD_eq_getElem _ _ h₁,
    List.getElem_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases (decodeCNF x)[i][j]? with _ | (_ | (_ | _)) <;> cases b <;> decide

private theorem translate_sat (x : Bits) : Layout.sat (translate x) ↔ DenseSAT.SAT x := by
  unfold Layout.sat
  rw [row_count]
  constructor
  · rintro ⟨a, h⟩
    refine ⟨(List.range x.length).map a, ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hb⟩ := h i hi
    change j < x.length at hj
    exact ⟨j, a j, (has_iff x hi j _).mp hb, by rw [List.getElem?_map, List.getElem?_range hj]; rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, ?_⟩
    intro i hi
    obtain ⟨j, b, hj, hb⟩ := ha _ (List.getElem_mem hi)
    have hl := DenseSAT.length_le_of_mem_decodeAux x [] _ (List.getElem_mem hi)
    have hm := (List.getElem?_eq_some_iff.mp hj).1
    change (decodeCNF x)[i].length ≤ 0 + x.length at hl
    refine ⟨j, show j < x.length by omega, (has_iff x hi _ _).mpr ?_⟩
    simpa [List.getD_eq_getElem?_getD, hb] using hj

private theorem table_word {x : Bits → Bits} (hx : IsPolyTime x) : Word fun s => table (x s) := by
  have h : IsPolyTime rowsRaw := polyScan _ _ _
  convert hx.comp h using 2 with s
  obtain ⟨_, _, he⟩ := table_spec (x s)
  exact he

/-! ### Polynomial-time board generation -/

private theorem Size.mul {n : Bits → ℕ} (h : Size n) (k : ℕ) : Size fun s => k * n s := by
  induction k with
  | zero => simpa using Size.const 0
  | succ k ih => simpa only [Nat.succ_mul] using ih.add h

private theorem Test.bounded {n : Bits → ℕ} (hn : Size n) {p : Bits → ℕ → Prop}
    (hp : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (i : Bits → ℕ), Size i →
      Test fun s => p (g s) (i s)) : Test fun s => ∃ i < n s, p s i := by
  classical
  have ht := Word.tab hn (f := fun s i => if p s i then [(0 : ℕ)] else [])
    (fun g hg i hi => (hp _ hg _ hi).ite (Word.const [0]) (Word.const []))
  have he (s : Bits) : (∃ i < n s, p s i) ↔
      ¬ ((List.range (n s)).flatMap fun i => if p s i then [(0 : ℕ)] else []).length = 0 := by
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    simp
  simp_rw [he]
  exact (ht.length.word.eq (Word.const 0)).not

private theorem Word.build {n : Bits → ℕ} (hn : Size n) {f : Bits → ℕ → A}
    (hf : ∀ (g : Bits → Bits), IsPolyTime g → ∀ (i : Bits → ℕ), Size i →
      Word fun s => f (g s) (i s)) : Word fun s => (List.range (n s)).map (f s) := by
  simpa only [← List.map_eq_flatMap] using
    Word.tab hn (f := fun s i => [f s i]) (fun _ hg _ hi => (hf _ hg _ hi).single)

private theorem var_size {x : Bits → Bits} (hx : IsPolyTime x) :
    Size fun s => (translate (x s)).n := Size.ofBits hx

private theorem clause_size {x : Bits → Bits} (hx : IsPolyTime x) :
    Size fun s => (translate (x s)).m := (table_word hx).length.sub (Size.const 1)

private theorem span_size {x : Bits → Bits} (hx : IsPolyTime x) :
    Size fun s => Layout.w (translate (x s)) :=
  (((var_size hx).mul 4).add (clause_size hx)).add (Size.const 8)

private theorem fork_test {x : Bits → Bits} (hx : IsPolyTime x) {u : Bits → ℕ} (hu : Word u) :
    Test fun s => Layout.fork (translate (x s)) (u s) := by
  unfold Layout.fork
  apply Test.bounded (var_size hx)
  intro g hg j hj
  exact ((hu.pull hg).eq ((hj.mul 4).add (Size.const 2)).word).or
    ((hu.pull hg).eq ((hj.mul 4).add (Size.const 4)).word)

private theorem middle_test {x : Bits → Bits} (hx : IsPolyTime x) {u : Bits → ℕ} (hu : Word u) :
    Test fun s => Layout.middle (translate (x s)) (u s) := by
  unfold Layout.middle
  apply Test.bounded (var_size hx)
  intro g hg j hj
  exact (hu.pull hg).eq ((hj.mul 4).add (Size.const 3)).word

private theorem gate_test {x : Bits → Bits} (hx : IsPolyTime x) {i u : Bits → ℕ}
    (hi : Word i) (hu : Word u) : Test fun s => Layout.gate (translate (x s)) (i s) (u s) := by
  unfold Layout.gate
  apply Test.bounded (var_size hx)
  intro g hg j hj
  have hl := (((table_word hx).pull hg).get (hi.pull hg) []).get hj.word 0
  exact (((hu.pull hg).eq ((hj.mul 4).add (Size.const 2)).word).and
    (hl.eq (Word.const (label (some true))))).or
      (((hu.pull hg).eq ((hj.mul 4).add (Size.const 4)).word).and
        (hl.eq (Word.const (label (some false)))))

private theorem clue_test {x : Bits → Bits} (hx : IsPolyTime x) {p : Bits → Pt} (hp : Word p) :
    Test fun s => Layout.clue (translate (x s)) (p s) := by
  unfold Layout.clue
  apply Test.or
  · apply Test.bounded ((clause_size hx).add (Size.const 2))
    intro g hg i hi
    have h := hp.pull hg
    have ht := hi.mul 6
    exact ((h.fst.eq ht.word).and (h.snd.le (span_size (hg.comp hx)).word)).or
      (((h.fst.eq (ht.add (Size.const 1)).word).and (fork_test (hg.comp hx) h.snd)).or
        ((h.fst.eq (ht.add (Size.const 2)).word).and (middle_test (hg.comp hx) h.snd)))
  · apply Test.bounded (clause_size hx)
    intro g hg i hi
    have h := hp.pull hg
    have ht := hi.mul 6
    exact ((ht.add (Size.const 3)).word.le h.fst).and
      ((h.fst.le (ht.add (Size.const 5)).word).and
        (h.snd.eq ((span_size (hg.comp hx)).add (Size.const 2)).word))

private theorem free_test {x : Bits → Bits} (hx : IsPolyTime x) {p : Bits → Pt} (hp : Word p) :
    Test fun s => Layout.free (translate (x s)) (p s) := by
  have hm := clause_size hx
  unfold Layout.free
  refine ((hp.fst.le ((hm.add (Size.const 1)).mul 6).word).and (hp.snd.eq (Word.const 0))).or
    (Test.or ?_ (Test.or ?_ ?_))
  · apply Test.bounded hm
    intro g hg i hi
    have h := hp.pull hg
    exact (h.fst.eq ((hi.mul 6).add (Size.const 4)).word).and
      (((Word.const 2).le h.snd).and (h.snd.le ((span_size (hg.comp hx)).add (Size.const 2)).word))
  · apply Test.bounded (hm.add (Size.const 2))
    intro g hg i hi
    have h := hp.pull hg
    have hpad := ((var_size (hg.comp hx)).mul 4).add (Size.const 5)
    exact ((h.fst.eq ((hi.mul 6).add (Size.const 1)).word).and
      ((hpad.word.le h.snd).and (h.snd.lt (hpad.add ((hm.pull hg).add (Size.const 1))).word))).or
      ((h.fst.eq ((hi.mul 6).add (Size.const 2)).word).and (fork_test (hg.comp hx) h.snd))
  · apply Test.bounded hm
    intro g hg i hi
    have h := hp.pull hg
    exact (h.fst.eq ((hi.mul 6).add (Size.const 3)).word).and (gate_test (hg.comp hx) hi.word h.snd)

private theorem ink_word {x : Bits → Bits} (hx : IsPolyTime x) {p : Bits → Pt} (hp : Word p) :
    Word fun s => Layout.ink (translate (x s)) (p s) := by
  classical
  unfold Layout.ink
  exact (clue_test hx hp).ite (Word.const 2)
    ((free_test hx hp).ite (Word.const 0) (Word.const 1))

private theorem board_word : Word fun x => Layout.board (translate x) := by
  have h := clause_size rawId
  have h₁ : Word fun x => Layout.spineArrow (translate x) := by
    unfold Layout.spineArrow
    apply Word.build (((h.add (Size.const 1)).mul 6).add (Size.const 1))
    intro g hg i hi
    exact hi.word.pair (Word.const 0)
  have h₂ : Word fun x => (List.range (translate x).m).map (Layout.crossArrow (translate x)) := by
    apply Word.build h
    intro g hg i hi
    unfold Layout.crossArrow
    apply Word.build ((span_size hg).add (Size.const 1))
    intro u hu j hj
    exact (((hi.pull hu).mul 6).add (Size.const 4)).word.pair (hj.add (Size.const 2)).word
  have h₃ : Word fun x => (Layout.board (translate x)).1 := by
    unfold Layout.board
    apply Word.build ((h.add (Size.const 2)).mul 6)
    intro g hg i hi
    apply Word.build ((span_size hg).add (Size.const 3))
    intro u hu j hj
    exact ink_word (hu.comp hg) ((hi.pull hu).word.pair hj.word)
  exact h₃.pair (h₁.single.append h₂)

/-! ### Assembly -/

private theorem reduction : PolyManyOneRed DenseSAT.denseSatDec evolominoDec := by
  refine ⟨_, board_word, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [DenseSAT.denseSatDec, evolominoDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ((Layout.correct _).trans (translate_sat x)).symm

/-- **EVOLOMINO is NP-complete.** Source: Nikolaev (2025). -/
public theorem evolomino_npComplete :
    evolominoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L evolominoDec :=
  ⟨membership, NPHard.of_polyManyOneRed CookLevin.Hardness.denseSatDec_npHard reduction⟩

end MetaMathlibExt.Complexity.NPComplete.Evolomino
