/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The iteration proof adapts MathlibExt.Computability.TuringMachine.Iteration.
Copyright 2026 Joshua Tan. Licensed under the Apache License, Version 2.0.
Authors: Joshua Tan, Adam Kiezun.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.InducedPlanarSubgraphDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import all MathlibExt.Combinatorics.Graph.FiveColorTheorem
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to INDUCED PLANAR SUBGRAPH

`satDec_polyManyOneRed_inducedPlanarSubgraph` expands the complement of the CLIQUE
instance into blocks of independent copies. Two blocks with at least six retained
vertices each cannot be completely joined in a planar drawing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.InducedPlanarSubgraph

open Cslib.Complexity.Karp BitstringEncoding

section Helpers

-- The bounded iteration and word operations adapt the polynomial-time construction
-- for MPM flow shop with two machines and unit chains (Meta Platforms, Apache 2.0).
open ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Word := List Bool

open Turing Function TM2Composition TM2Iteration

-- Iterate with a polynomial bound on intermediate words, allowing a whole
-- row of the output to be written in a single iteration.
private theorem polyLoop {f : Word → Word} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hp : ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ p.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  let time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp p + Polynomial.C 4 * p + Polynomial.C 3)
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := time
            outputsFun := ?_ }⟩
  intro b
  apply Classical.choice
  let N := (bitEncode b).length
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N, bitEncode]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h (p.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (hp b)
  refine ⟨⟨⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) +
    (2 * (inp h b).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_]
      (some (initList (iterTM h.tm φ) (inp h b))) =
      some (haltList (iterTM h.tm φ) (out h (f^[N + 1] b)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃
  · change _ ≤ time.eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN,
      time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    omega

private theorem polySelf : IsPolyTime (id : Word → Word) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, ← ih]

private def pack (x y : Word) := delimit x ++ y

private def nextArg (s : Word) :=
  pack (firstFrame s).tail (firstFrame (afterFrame s))

private def step (g : Word → Word) (s : Word) :=
  if (firstFrame s).isEmpty then s else
    pack (firstFrame s).tail (pack (firstFrame (afterFrame s))
      (g (nextArg s) ++ afterFrame (afterFrame s)))

private theorem polyStep {g : Word → Word} (hg : IsPolyTime g) :
    IsPolyTime (step g) := by
  have a := polyFirstFrame.comp polyTail
  have b := polyAfterFrame.comp polyFirstFrame
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack a (polyPack b (polyAppend ((polyPack a b).comp hg)
      (polyAfterFrame.comp polyAfterFrame))))

private theorem polyRun {g : Word → Word} (hg : IsPolyTime g) :
    IsPolyTime (fun b => (step g)^[(bitEncode b).length + 1] b) := by
  obtain ⟨q, hq⟩ := hg.length_bound
  open Polynomial in
    refine polyLoop (polyStep hg)
      (C 3 * (Polynomial.X + (Polynomial.X + 1) * (q.comp (Polynomial.X + 1) + C 2))) ?_
  intro b i hi
  let n := (bitEncode b).length
  have bound (j : ℕ) :
      (nextArg ((step g)^[j] b)).length ≤ n + 1 ∧
      ((step g)^[j] b).length ≤ n + j * (q.eval (n + 1) + 2) := by
    induction j with
    | zero =>
      have hb := length_frames b
      have := length_frames (afterFrame b)
      simp [n, nextArg, pack, length_bitEncode_bits]
      omega
    | succ j ih =>
      rw [iterate_succ_apply', Nat.succ_mul]
      generalize (step g)^[j] b = s at *
      have h := (hq (nextArg s)).trans (eval_mono q ih.1)
      have hs := length_frames s
      have := length_frames (afterFrame s)
      unfold step
      split
      · exact ⟨ih.1, by omega⟩
      · constructor
        · have hh := ih.1
          simp [nextArg, pack] at hh ⊢
          omega
        · simp only [pack, List.length_append, length_delimit, List.length_tail]
          omega
  rw [length_bitEncode_bits]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_comp]
  exact Nat.mul_le_mul_left 3 ((bound i).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))

private def unary (n : ℕ) := List.replicate n true

private theorem run_eq (g : Word → Word) (x : Word) (n t : ℕ) (ht : n ≤ t) (a : Word) :
    afterFrame (afterFrame ((step g)^[t] (pack (unary n) (pack x a)))) =
      (List.range n).flatMap (fun i => g (pack (unary i) x)) ++ a := by
  induction n generalizing t a with
  | zero =>
    rw [iterate_fixed (show step g (pack (unary 0) (pack x a)) = _ from
      show step g (pack (unary 0) (pack x a)) = pack (unary 0) (pack x a) by
        simp [step, pack, unary])]
    simp [pack]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [iterate_succ_apply, show step g (pack (unary (n + 1)) (pack x a)) =
          pack (unary n) (pack x (g (pack (unary n) x) ++ a)) by
            simp [step, nextArg, pack, unary, List.replicate_succ],
        ih t (by omega), List.range_succ]
      simp

variable {A : Type} {e : A → List Bool}

private def WordMap {β : Type} [BitstringEncoding β] (enc : A → Word) (f : A → β) :=
  ∃ g : Word → β, IsPolyTime g ∧ ∀ x, g (enc x) = f x

private def NumP (enc : A → Word) (n : A → ℕ) := WordMap enc (fun x => unary (n x))

private def ext (enc : A → Word) (p : A × ℕ) := pack (unary p.2) (enc p.1)

private theorem WordMap.map {f : A → Word} (h : WordMap e f)
    {β : Type} [BitstringEncoding β] {g : Word → β} (hg : IsPolyTime g) :
    WordMap e (fun x => g (f x)) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨_, hu.comp hg, fun x => by simp [he]⟩

private theorem WordMap.up {β : Type} [BitstringEncoding β] {f : A → β}
    (h : WordMap e f) : WordMap (ext e) (fun x => f x.1) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hu, fun x => by simp [ext, pack, he]⟩

private theorem NumP.up {n : A → ℕ} (h : NumP e n) :
    NumP (ext e) (fun x => n x.1) := WordMap.up h

private theorem indexP (enc : A → Word) : NumP (ext enc) Prod.snd :=
  ⟨_, polyFirstFrame, fun x => by simp [ext, pack]⟩

private theorem constP (enc : A → Word) (w : Word) : WordMap enc (fun _ => w) :=
  ⟨_, polyConst w, fun _ => rfl⟩

private theorem numConst (enc : A → Word) (n : ℕ) : NumP enc (fun _ => n) :=
  constP enc (unary n)

private theorem WordMap.app {f g : A → Word} (hf : WordMap e f) (hg : WordMap e g) :
    WordMap e (fun x => f x ++ g x) := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, h'⟩ := hg
  exact ⟨_, polyAppend hu hv, fun x => by rw [h, h']⟩

private theorem WordMap.frame {f : A → Word} (hf : WordMap e f) :
    WordMap e (fun x => delimit (f x)) := hf.map polyDelimit

private theorem WordMap.cond {b : A → Bool} {f g : A → Word} (hb : WordMap e b)
    (hf : WordMap e f) (hg : WordMap e g) :
    WordMap e (fun x => if b x then f x else g x) := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, h'⟩ := hg
  obtain ⟨_, hw, h''⟩ := hb
  exact ⟨_, polyIte hw hu hv, fun x => by rw [h, h', h'']⟩

private theorem NumP.loop {n : A → ℕ} (hn : NumP e n) {f : A × ℕ → Word}
    (hf : WordMap (ext e) f) :
    WordMap e (fun x => (List.range (n x)).flatMap fun i => f (x, i)) := by
  obtain ⟨u, hu, h⟩ := hn
  obtain ⟨g, hg, he⟩ := hf
  have hi := polyPack hu (polyPack polySelf (polyConst []))
  refine ⟨_, ((hi.comp (polyRun hg)).comp polyAfterFrame).comp polyAfterFrame, ?_⟩
  intro x
  simp only [comp_apply, h, id_eq]
  have hh (i : ℕ) : g (pack (unary i) (e x)) = f (x, i) := he (x, i)
  change afterFrame (afterFrame ((step g)^[_] (pack (unary (n x)) (pack (e x) [])))) = _
  rw [run_eq _ _ _ _ (by simp [length_bitEncode_bits, unary]; omega)]
  simp [hh]

open Computability TM2Program Cslib.Complexity in
private theorem polyBinary : IsPolyTime (fun x : Word => encodeNat x.length) := by
  apply Host.isPolyTime_reduction (c := PolynomialEncoding.UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, U, by simpa [S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

open Computability

variable {m n : A → ℕ}

private theorem NumP.bin (h : NumP e n) :
    WordMap e (fun x => encodeNat (n x)) := by
  simpa [unary] using WordMap.map h polyBinary

private theorem NumP.lt (h : NumP e n) (k : NumP e m) :
    WordMap e (fun x => decide (n x < m x)) := by
  obtain ⟨_, hu, u⟩ := h.bin
  obtain ⟨_, hv, v⟩ := k.bin
  exact ⟨_, polyNatLt hu hv, fun x => by rw [u, v, decode_encodeNat, decode_encodeNat]⟩

private theorem NumP.add (h : NumP e n) (k : NumP e m) :
    NumP e (fun x => n x + m x) := by
  unfold NumP unary at *
  simpa only [List.replicate_add] using WordMap.app h k

private theorem NumP.mul (h : NumP e n) (k : NumP e m) :
    NumP e (fun x => n x * m x) := by
  have he (a b : ℕ) : (List.range a).flatMap (fun _ => unary b) = unary (a * b) := by
    induction a with
    | zero => simp [unary]
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unary,
        List.replicate_add]
  change WordMap e (fun x => unary (n x * m x))
  simpa only [he] using h.loop (f := fun x => unary (m x.1)) k.up

private theorem NumP.sub (h : NumP e n) (k : NumP e m) :
    NumP e (fun x => n x - m x) := by
  have he (a b : ℕ) :
      (List.range a).flatMap (fun i => if decide (i < b) then ([] : Word) else [true]) =
        unary (a - b) := by
    induction a with
    | zero => simp [unary]
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      by_cases hab : a < b
      · simp [hab, Nat.sub_eq_zero_of_le hab.le, Nat.sub_eq_zero_of_le hab]
      · rw [show a + 1 - b = a - b + 1 by omega]
        simp [hab, unary, List.replicate_add]
  change WordMap e (fun x => unary (n x - m x))
  simpa only [he] using h.loop (((indexP e).lt k.up).cond (constP _ []) (constP _ [true]))

private theorem codeFlat {α : Type} [BitstringEncoding α] (r : List ℕ) (f : ℕ → List α) :
    bitEncode (r.flatMap f) = r.flatMap fun i => bitEncode (f i) := by
  change (((r.flatMap f).map bitEncode).map delimit).flatten = _
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.flatten_append, ih,
      List.flatMap_cons]
    rfl

private theorem codeMap {α : Type} [BitstringEncoding α] (r : List ℕ) (f : ℕ → α) :
    bitEncode (r.map f) = r.flatMap fun i => delimit (bitEncode (f i)) := by
  change (((r.map f).map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

-- Unary endpoint frames let the emitter compute copy numbers before binary encoding.
private def pairCode (p : ℕ × ℕ) := pack (unary p.1) (unary p.2)

private def pairStream (a : ℕ) := ((pairs a).map pairCode).flatMap delimit

private theorem codePairs (a : ℕ) :
    pairStream a = (List.range a).flatMap fun i =>
      (List.range a).flatMap fun j =>
        if decide (i < a - 1 - j) then delimit (pack (unary i) (unary (a - 1 - j)))
        else [] := by
  have hr : (List.range a).reverse = (List.range a).map (fun j => a - 1 - j) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_reverse]
  simp only [pairStream, pairs, List.map_flatMap, List.flatMap_assoc]
  refine congrArg (List.flatMap · (List.range a)) ?_
  funext i
  have he (l : List ℕ) :
      (((l.filter (i < ·)).map (i, ·)).map pairCode).flatMap delimit =
        l.flatMap (fun j => if decide (i < j) then
          delimit (pack (unary i) (unary j)) else []) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases h : i < j <;> simp only [List.filter_cons, h, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatMap_cons, ih] <;> rfl
  rw [he, hr, List.flatMap_map]

private theorem NumP.pairsCode (h : NumP e n) :
    WordMap e (fun x => pairStream (n x)) := by
  simp only [codePairs]
  have j := ((h.up.up.sub (numConst _ 1)).sub (indexP (ext e)))
  have i := (indexP e).up
  exact h.loop (h.up.loop ((i.lt j).cond
    (WordMap.frame ((WordMap.frame i).app j)) (constP _ [])))

private def readPart (left : Bool) := scan (fun (q b : Bool) =>
  (q && b, if (if left then q && b else !q) then [b] else [])) (fun _ => []) true

private theorem readPart_eq (l : Bool) (a : ℕ) (r : Word) :
    readPart l (unary a ++ false :: r) = if l then unary a else r := by
  have rest (w : Word) : scan (fun (q b : Bool) =>
      (q && b, if (if l then q && b else !q) then [b] else [])) (fun _ => []) false w =
        if l then [] else w := by
    induction w with
    | nil => cases l <;> rfl
    | cons b w ih => cases l <;> simp [scan] at ih ⊢ <;> simp [ih]
  unfold readPart
  induction a with
  | zero => simpa only [unary, List.replicate_zero, List.nil_append, scan, Bool.and_false,
      Bool.not_true, ite_self, Bool.false_eq_true, ite_false, List.nil_append] using rest r
  | succ a ih =>
    rw [show unary (a + 1) = true :: unary a by simp [unary, List.replicate_succ],
      List.cons_append, scan]
    cases l <;> simp_all

private theorem polyPart (b : Bool) : IsPolyTime (readPart b) := polyScan _ _ _

private theorem polyBits : IsPolyTime (fun x : Word => bitEncode x) := by
  have h := polyScan (fun (_ : Unit) b => ((), delimit [b])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih =>
    change delimit [b] ++ bitEncode x = _
    rw [ih, scan]

private theorem polySize : IsPolyTime (fun x : Word => unary x.length) := by
  have h := polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, ← ih, unary, List.replicate_succ]

private theorem WordMap.atIndex {f : A → Word} (h : WordMap e f) (i : NumP e n) :
    WordMap e (fun x => frameAt (encodeNat (n x)) (f x)) := by
  obtain ⟨_, hu, u⟩ := h
  obtain ⟨_, hv, v⟩ := i.bin
  exact ⟨_, polyFrameAt hv hu, fun x => by rw [u, v]⟩

private def pairAt (a r : ℕ) := (pairs a).getD r (0, 0)

private theorem atStream (a r : ℕ) :
    let w := frameAt (encodeNat r) (pairStream a)
    firstFrame w = unary (pairAt a r).1 ∧ afterFrame w = unary (pairAt a r).2 := by
  simp only [frameAt, pairStream, List.flatMap_def, undelimitBlocks_flatten_delimit,
    decode_encodeNat, List.getD, List.getElem?_map, pairAt]
  cases (pairs a)[r]? <;> simp [pairCode, pack, unary]

private theorem atBit (b : Word) (r : ℕ) :
    (frameAt (encodeNat r) (bitEncode b)).headD false = b.getD r false := by
  change (frameAt _ (((b.map bitEncode).map delimit).flatten)).headD false = _
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat, List.getD,
    List.getElem?_map]
  cases b[r]? <;> rfl

-- All blocks with at most five retained copies together contribute less than one block.
private def width (a : ℕ) := 5 * a + 1

private def block (w : ℕ) (p : ℕ × ℕ) :=
  (List.range w).flatMap fun s =>
    (List.range w).map fun t => (s + w * p.1, t + w * p.2)

private def edges (a : ℕ) (b : Word) :=
  (List.range b.length).flatMap fun r =>
    if b.getD r false then [] else block (width a) (pairAt a r)

private theorem polyBlock {w i j : A → ℕ} (hw : NumP e w) (hi : NumP e i) (hj : NumP e j) :
    WordMap e (fun x => bitEncode (block (w x) (i x, j x))) := by
  simp only [block, codeFlat, codeMap]
  have s := ((indexP e).add (hw.mul hi).up).up
  have t := (indexP (ext e)).add (hw.mul hj).up.up
  exact hw.loop (hw.up.loop (s.bin.frame.app t.bin).frame)

private theorem polyEdges {b : A → Word} (ha : NumP e n) (hb : WordMap e b) :
    WordMap e (fun x => bitEncode (edges (n x) (b x))) := by
  have size : NumP e (fun x => (b x).length) := hb.map polySize
  have w := ((numConst e 5).mul ha).add (numConst _ 1)
  have p := ha.pairsCode.up.atIndex (indexP e)
  have i := p.map polyFirstFrame
  have j := p.map polyAfterFrame
  simp only [(atStream _ _).1, (atStream _ _).2] at i j
  have edge := ((hb.map polyBits).up.atIndex (indexP e)).map (polyHead polySelf)
  simp only [id_eq, atBit] at edge
  simp only [edges, codeFlat, apply_ite bitEncode]
  exact size.loop (edge.cond (constP _ []) (polyBlock w.up i j))

open InducedSubgraphWithPropertyPi

private def instanceOf (k a : ℕ) (b : Word) : InducedSubgraphWithPropertyPiInstance :=
  if decide (k < 1) then (1, [], 1) else (a * width a, edges a b, k * width a)

-- Only the outputs of the SAT-to-CLIQUE machine need to satisfy the encoding equation.
private theorem polyInstance :
    WordMap (fun p : ℕ × ℕ × Word => encodeKG p.1 p.2.1 p.2.2)
      (fun p => bitEncode (instanceOf p.1 p.2.1 p.2.2)) := by
  let enc := fun p : ℕ × ℕ × Word => encodeKG p.1 p.2.1 p.2.2
  have h (p : ℕ × ℕ × Word) : enc p = unary p.1 ++ false :: (unary p.2.1 ++ false :: p.2.2) :=
    rfl
  have hk : NumP enc Prod.fst :=
    ⟨_, polyPart true, fun p => by rw [h, readPart_eq]; rfl⟩
  have ha : NumP enc (fun p => p.2.1) :=
    ⟨_, (polyPart false).comp (polyPart true), fun p => by simp [h, readPart_eq]⟩
  have hb : WordMap enc (fun p => p.2.2) :=
    ⟨_, (polyPart false).comp (polyPart false), fun p => by simp [h, readPart_eq]⟩
  have w := ((numConst enc 5).mul ha).add (numConst _ 1)
  simp only [instanceOf, apply_ite bitEncode]
  exact (hk.lt (numConst _ 1)).cond (constP enc _)
    ((ha.mul w).bin.frame.app ((polyEdges ha hb).frame.app (hk.mul w).bin))

variable {a k w : ℕ} {b : List Bool}

private theorem memBlock {p z : ℕ × ℕ} :
    z ∈ block w p ↔ ∃ s < w, ∃ t < w, (s + w * p.1, t + w * p.2) = z := by
  simp [block]

private theorem divCopy {s : ℕ} (hs : s < w) (i : ℕ) : (s + w * i) / w = i := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]

private theorem blockDiv {p z : ℕ × ℕ} (hz : z ∈ block w p) :
    (z.1 / w, z.2 / w) = p := by
  obtain ⟨s, hs, t, ht, rfl⟩ := memBlock.mp hz
  simp only [divCopy hs, divCopy ht]

private theorem blockNodup (w : ℕ) (p : ℕ × ℕ) : (block w p).Nodup := by
  rw [block, List.nodup_flatMap]
  constructor
  · intro s _
    exact List.nodup_range.map (by intro i j h; exact Nat.add_right_cancel (congrArg Prod.snd h))
  · apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := w))
    intro i j _ _ hij z hi hj
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨t, _, he⟩ := List.mem_map.mp hj
    exact hij (Nat.add_right_cancel (congrArg Prod.fst he.symm))

private theorem pairAt_spec (h : b.length = (pairs a).length) {r : ℕ}
    (hr : r < b.length) :
    (pairAt a r).1 < (pairAt a r).2 ∧ (pairAt a r).2 < a ∧
      (pairs a).idxOf (pairAt a r) = r := by
  have hp : r < (pairs a).length := by omega
  simp only [pairAt, List.getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have hm := mem_pairs.mp (List.getElem_mem hp)
  exact ⟨hm.1, hm.2, (pairs_nodup a).idxOf_getElem r hp⟩

private theorem edgesNodup (h : b.length = (pairs a).length) : (edges a b).Nodup := by
  rw [edges, List.nodup_flatMap]
  constructor
  · intro r _
    split
    · exact List.nodup_nil
    · exact blockNodup _ _
  · apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := b.length))
    intro i j hi hj hij z h₁ h₂
    dsimp only at h₁ h₂
    split at h₁
    · contradiction
    split at h₂
    · contradiction
    have he := (blockDiv h₁).symm.trans (blockDiv h₂)
    have hidx := congrArg (pairs a).idxOf he
    rw [(pairAt_spec h (List.mem_range.mp hi)).2.2,
      (pairAt_spec h (List.mem_range.mp hj)).2.2] at hidx
    exact hij hidx

private theorem edgeInfo (h : b.length = (pairs a).length) {z : ℕ × ℕ}
    (hz : z ∈ edges a b) :
    z.1 / width a < z.2 / width a ∧ z.2 / width a < a ∧
      adjBits a b (z.1 / width a) (z.2 / width a) = false := by
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  have hr' := List.mem_range.mp hr
  split at hz
  · contradiction
  rename_i hb
  obtain ⟨hl, hu, hi⟩ := pairAt_spec h hr'
  rw [← blockDiv hz] at hl hu hi
  refine ⟨hl, hu, ?_⟩
  rw [adjBits_eq_getElem h hl hu]
  simp only [List.getD, List.getElem?_eq_getElem hr', Option.getD_some] at hb
  simpa [hi] using hb

private theorem simpleEdges (h : b.length = (pairs a).length) :
    SimpleEdgeList (a * width a) (edges a b) := by
  refine ⟨edgesNodup h, fun z hz => ?_⟩
  obtain ⟨hl, hu, _⟩ := edgeInfo h hz
  have hw : 0 < width a := Nat.succ_pos _
  refine ⟨(Nat.div_lt_iff_lt_mul hw).mp (hl.trans hu),
    (Nat.div_lt_iff_lt_mul hw).mp hu, fun he => hl.ne (congrArg (· / width a) he), ?_⟩
  intro hr
  exact hl.not_ge (edgeInfo h hr).1.le

private def proj (v : Fin (a * width a)) : Fin a :=
  ⟨v.val / width a, (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr v.isLt⟩

private theorem projCopy (v : Fin a × Fin (width a)) :
    proj (finProdFinEquiv v) = v.1 := by
  apply Fin.ext
  exact divCopy v.2.isLt v.1.val

private theorem edgeOfLt (h : b.length = (pairs a).length)
    (x y : Fin (a * width a)) (hl : proj x < proj y)
    (hn : adjBits a b (proj x) (proj y) = false) : (x.val, y.val) ∈ edges a b := by
  have hm := mem_pairs.mpr ⟨hl, (proj y).isLt⟩
  have hp := List.idxOf_lt_length_of_mem hm
  let r := (pairs a).idxOf ((proj x).val, (proj y).val)
  have hr : r < b.length := by rw [h]; exact hp
  have he : pairAt a r = ((proj x).val, (proj y).val) := by
    simp only [pairAt, r, List.getD, List.getElem?_eq_getElem hp, Option.getD_some,
      List.getElem_idxOf hp]
  rw [adjBits_eq_getElem h hl (proj y).isLt] at hn
  have hf : b.getD r false = false := by
    simp only [List.getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact hn
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
  rw [hf, ite_eq_right (by decide : ¬false = true), he]
  have hw : 0 < width a := Nat.succ_pos _
  exact memBlock.mpr ⟨_, Nat.mod_lt x.val hw, _, Nat.mod_lt y.val hw,
    Prod.ext (Nat.mod_add_div _ _) (Nat.mod_add_div _ _)⟩

private theorem adj_iff (h : b.length = (pairs a).length) (x y : Fin (a * width a)) :
    (edgeGraph _ (edges a b)).Adj x y ↔
      proj x ≠ proj y ∧ adjBits a b (proj x) (proj y) = false := by
  rw [edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, he | he⟩
    · have hi := edgeInfo h he
      exact ⟨ne_of_lt (show proj x < proj y from hi.1), hi.2.2⟩
    · have hi := edgeInfo h he
      rw [adjBits_comm]
      exact ⟨ne_of_gt (show proj y < proj x from hi.1), hi.2.2⟩
  · rintro ⟨hne, hn⟩
    refine ⟨fun he => hne (congrArg proj he), ?_⟩
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact Or.inl (edgeOfLt h x y hl hn)
    · rw [adjBits_comm] at hn
      exact Or.inr (edgeOfLt h y x hl hn)

-- Restrict a drawing to the union of two completely joined vertex sets.
private theorem smallSide {V : Type} {G : SimpleGraph V} (hp : G.IsPlanar)
    (s t : Finset V) (hs : 6 ≤ s.card) (ht : 6 ≤ t.card)
    (join : ∀ x ∈ s, ∀ y ∈ t, G.Adj x y) : False := by
  classical
  let u := s ∪ t
  let H := G.comap (Subtype.val : ↥u → V)
  have hp' : H.IsPlanar := FiveColor.planar_of_injective_hom hp
    ⟨Subtype.val, fun h => h⟩ Subtype.val_injective
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let : Nonempty ↥u := ⟨⟨x, Finset.mem_union_left _ hx⟩⟩
  obtain ⟨v, hv⟩ := FiveColor.exists_small_degree H hp'
  have bound (r : Finset V) (hr : r ⊆ u) (hadj : ∀ y ∈ r, G.Adj v.val y) :
      r.card ≤ 5 := by
    let i : ↥r → H.neighborSet v := fun y => ⟨⟨y, hr y.property⟩, hadj y y.property⟩
    have hi : Injective i := fun y z he =>
      Subtype.ext (congrArg (fun w : H.neighborSet v => w.val.val) he)
    simpa using (Nat.card_le_card_of_injective i hi).trans hv
  rcases Finset.mem_union.mp v.property with h | h
  · have := bound t Finset.subset_union_right (join v h)
    omega
  · have := bound s Finset.subset_union_left (fun y hy => (join y hy v h).symm)
    omega

private theorem emptyDrawing {l : ℕ} {G : SimpleGraph (Fin l)}
    (h : ∀ x y, ¬G.Adj x y) : G.IsPlanar := by
  refine Or.inr ⟨fun x => (x.val, 0), ?_, fun x y he => (h x y he).elim,
    fun x y _ _ he => (h x y he).elim⟩
  intro x y he
  have he' : (x.val : ℝ) = y.val := congrArg Prod.fst he
  exact Fin.ext (by exact_mod_cast he')

private theorem liftClique (h : b.length = (pairs a).length) {s : Finset (Fin a)}
    (hs : (toGraph a b).IsNClique k s) :
    InducedSubgraphWithPropertyPiFeasible planarProperty
      (a * width a, edges a b, k * width a) := by
  classical
  let e : Fin (k * width a) ≃ ↥s × Fin (width a) :=
    (Fintype.equivFinOfCardEq (by simp [hs.card_eq])).symm
  let f : Fin (k * width a) → Fin (a * width a) :=
    fun x => finProdFinEquiv ((e x).1.val, (e x).2)
  have hf : Injective f := by
    intro x y he
    have hh := finProdFinEquiv.injective he
    exact e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Prod.mk.inj hh).2)
  have hm (x) : proj (f x) ∈ s := by
    rw [show f x = finProdFinEquiv ((e x).1.val, (e x).2) from rfl, projCopy]
    exact (e x).1.property
  refine ⟨_, le_rfl, ⟨f, hf⟩, emptyDrawing ?_⟩
  intro x y he
  obtain ⟨hne, hn⟩ := (adj_iff h (f x) (f y)).mp he
  have ht : adjBits a b (proj (f x)) (proj (f y)) = true :=
    (hs.isClique (hm x) (hm y) hne).2
  exact Bool.false_ne_true (hn.symm.trans ht)

private theorem extractClique (h : b.length = (pairs a).length)
    (hp : InducedSubgraphWithPropertyPiFeasible planarProperty
      (a * width a, edges a b, k * width a)) :
    ∃ s, (toGraph a b).IsNClique k s := by
  classical
  obtain ⟨l, hl, f, hp⟩ := hp
  change k * width a ≤ l at hl
  let g : Fin l → Fin a := fun x => proj (f x)
  let fiber (i : Fin a) := Finset.univ.filter fun x => g x = i
  let heavy := Finset.univ.filter fun i => 6 ≤ (fiber i).card
  have clique : (toGraph a b).IsClique (heavy : Set (Fin a)) := by
    intro i hi j hj hne
    refine ⟨hne, ?_⟩
    by_contra! hn
    apply smallSide (G := (edgeGraph _ (edges a b)).comap f) hp (fiber i) (fiber j)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    intro x hx y hy
    apply (adj_iff h (f x) (f y)).mpr
    change g x ≠ g y ∧ adjBits a b (g x) (g y) = false
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    exact ⟨hne, by simpa using hn⟩
  have cap (i : Fin a) : (fiber i).card ≤ width a := by
    let e : Fin l → Fin a × Fin (width a) := fun x => finProdFinEquiv.symm (f x)
    have he (x : Fin l) : (e x).1 = g x := by
      rw [← projCopy, show finProdFinEquiv (e x) = f x from Equiv.apply_symm_apply _ _]
    have hi : Injective (fun x : ↥(fiber i) => (e x).2) := by
      intro x y hxy
      apply Subtype.ext
      apply f.injective
      apply finProdFinEquiv.symm.injective
      refine Prod.ext ?_ hxy
      exact (he x).trans (((Finset.mem_filter.mp x.property).2.trans
        (Finset.mem_filter.mp y.property).2.symm).trans (he y).symm)
    simpa using Fintype.card_le_of_injective _ hi
  have size : k ≤ heavy.card := by
    have count : l = ∑ i, (fiber i).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := g) (fun x _ => Finset.mem_univ _))
    have bound : l ≤ heavy.card * width a + a * 5 := by
      rw [count]
      calc
        _ ≤ ∑ i : Fin a, ((if i ∈ heavy then width a else 0) + 5) := by
          apply Finset.sum_le_sum
          intro i _
          split
          · exact (cap i).trans (Nat.le_add_right _ _)
          · rename_i hn
            simp [heavy] at hn
            omega
        _ = _ := by simp [Finset.sum_add_distrib]
    by_contra! hn
    have hmul := (Nat.mul_le_mul_right (width a) (show heavy.card + 1 ≤ k from hn)).trans hl
    rw [Nat.add_mul, one_mul] at hmul
    unfold width at hmul bound
    omega
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq size
  exact ⟨s, ⟨fun _ hx _ hy hxy => clique (hs hx) (hs hy) hxy, hc⟩⟩

private theorem instance_correct (k : ℕ) (h : b.length = (pairs a).length) :
    cliqueDec (encodeKG k a b) = inducedPlanarSubgraphDec (bitEncode (instanceOf k a b)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  unfold cliqueDec inducedPlanarSubgraphDec inducedSubgraphWithPropertyPiDec
  rw [kgDec_encodeKG_eq_true, bitDecode_bitEncode]
  simp only [h, true_and, decide_eq_true_eq]
  cases k with
  | zero =>
    rw [show instanceOf 0 a b = (1, [], 1) from rfl]
    constructor
    · intro _
      refine ⟨⟨⟨List.nodup_nil, by simp⟩, Nat.zero_lt_one, le_rfl⟩, 1, le_rfl,
        Function.Embedding.refl _, emptyDrawing ?_⟩
      exact fun x y he => he.ne (Subsingleton.elim _ _)
    · intro _
      exact ⟨∅, ⟨by simp [SimpleGraph.IsClique], rfl⟩⟩
  | succ k =>
    have hi : instanceOf (k + 1) a b = (a * width a, edges a b, (k + 1) * width a) := by
      simp [instanceOf]
    rw [hi]
    constructor
    · rintro ⟨s, hs⟩
      have hk : k + 1 ≤ a := by simpa [hs.card_eq] using s.card_le_univ
      exact ⟨⟨simpleEdges h, Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _),
        Nat.mul_le_mul_right _ hk⟩, liftClique h hs⟩
    · exact fun hp => extractClique h hp.2

end Helpers

/-- **SAT reduces to INDUCED PLANAR SUBGRAPH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT27], comment; Krishnamoorthy
and Deo (1979); Yannakakis (1978). -/
public theorem satDec_polyManyOneRed_inducedPlanarSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec inducedPlanarSubgraphDec
    := by
  obtain ⟨g, hg, he⟩ := polyInstance
  refine ⟨_, isPolyTime_reduceClique.comp hg, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply]
  have valid (k a : ℕ) (b : List Bool) (h : b.length = (pairs a).length) :
      cliqueDec (encodeKG k a b) = inducedPlanarSubgraphDec (g (encodeKG k a b)) := by
    have hg' : g (encodeKG k a b) = bitEncode (instanceOf k a b) := he (k, a, b)
    rw [hg']
    exact instance_correct k h
  unfold reduceClique
  split
  · exact valid _ _ _ (by simp [cliqueBits])
  · exact valid 1 0 [] rfl

end MetaMathlibExt.Complexity.NPComplete.InducedPlanarSubgraph
