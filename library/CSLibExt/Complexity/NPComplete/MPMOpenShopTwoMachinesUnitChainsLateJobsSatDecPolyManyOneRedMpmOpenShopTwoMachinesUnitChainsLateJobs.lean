/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The iteration proof adapts MathlibExt.Computability.TuringMachine.Iteration.
Copyright 2026 Joshua Tan. Licensed under the Apache License, Version 2.0.
Authors: Joshua Tan and Adam Kiezun.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobsDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT and the two-machine MPM open shop with unit chains and late jobs

`satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsLateJobs` reduces SAT to MPM OPEN SHOP
`OMPM2|chains;p_ij=1|ΣU_i`, through Karp's reduction to CLIQUE.

The instances produced have a single stage with machine set `{M_1}`, so a schedule is a
one-machine sequence of unit jobs. For a graph on `n` vertices with `m` vertex pairs and a target
`k` (with `2 ≤ k ≤ n`), every vertex gets a chain of `m + 2` unit jobs, linked by arcs between
consecutive jobs. The first job of each chain is due at `1`; job `j ≥ 1` is due at `(j + 1) k`,
tightened to `j k + 1` when `j ≥ 2` and the vertex lies on the non-adjacent pair number `j - 2`.
At most `n (m + 2) - k (m + 1) - 1` jobs may be late. A counting argument shows that a good
schedule keeps exactly `k` chains on time and packs their jobs without gaps, so two tightened jobs
of one level cannot both be on time; the on-time chains therefore form a clique. The small cases
`k < 2` and `k > n` map to fixed instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs

open F3UnitChainsLateJobs (ChainsWellFormed)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)

section Helpers

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MultipurposeFlowShopPrecedenceMakespan (Prec)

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

private theorem codePairs (a : ℕ) :
    bitEncode (pairs a) = (List.range a).flatMap fun i =>
      (List.range a).flatMap fun j =>
        if decide (i < a - 1 - j) then delimit (delimit (encodeNat i) ++ encodeNat (a - 1 - j))
        else [] := by
  have hr : (List.range a).reverse = (List.range a).map (fun j => a - 1 - j) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_reverse]
  rw [pairs, codeFlat]
  refine congrArg (List.flatMap · (List.range a)) ?_
  funext i
  rw [codeMap]
  have he (l : List ℕ) :
      (l.filter (i < ·)).flatMap (fun j => delimit (bitEncode (i, j))) =
        l.flatMap (fun j => if decide (i < j) then
          delimit (delimit (encodeNat i) ++ encodeNat j) else []) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases h : i < j <;> simp [h, ih]
      rfl
  rw [he, hr, List.flatMap_map]

private theorem NumP.pairsCode (h : NumP e n) :
    WordMap e (fun x => bitEncode (pairs (n x))) := by
  simp only [codePairs]
  have j := ((h.up.up.sub (numConst _ 1)).sub (indexP (ext e)))
  have i := (indexP e).up
  exact h.loop (h.up.loop ((i.lt j).cond (i.bin.frame.app j.bin).frame (constP _ [])))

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

private theorem WordMap.natEq {f : A → Word} (h : WordMap e f) (i : NumP e n) :
    WordMap e (fun x => decide (decodeNat (f x) = n x)) := by
  obtain ⟨_, hu, u⟩ := h
  obtain ⟨_, hv, v⟩ := i.bin
  exact ⟨_, polyNatEq hu hv, fun x => by rw [u, v, decode_encodeNat]⟩

private theorem WordMap.combine {f g : A → Bool} (h : WordMap e f) (k : WordMap e g)
    (op : Bool → Bool → Bool) : WordMap e (fun x => op (f x) (g x)) := by
  obtain ⟨_, hu, u⟩ := h
  obtain ⟨_, hv, v⟩ := k
  exact ⟨_, IsPolyTime.combine op hu hv, fun x => by rw [u, v]⟩

private def urgent (a : ℕ) (bits : Word) (i j : ℕ) :=
  let p := frameAt (encodeNat (j - 1)) (bitEncode (pairs a))
  let edge := (frameAt (encodeNat (j - 1)) (bitEncode bits)).headD false
  !edge && (decide (decodeNat (firstFrame p) = i) || decide (decodeNat (afterFrame p) = i))

private def hot (a : ℕ) (bits : Word) (i j : ℕ) :=
  decide (1 < j) && urgent a bits i (j - 1)

private def due (k a : ℕ) (bits : Word) (i j : ℕ) :=
  if decide (j < 1) then 1 else
    j * k + (if hot a bits i j then 1 else k)

private def arcs (a d : ℕ) :=
  (List.range a).flatMap fun i => (List.range (d - 1)).map fun j => (i * d + j, i * d + j + 1)

private def build (k a : ℕ) (bits : Word) : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  let d := bits.length + 2
  ([[0]], (List.range a).flatMap fun i => (List.range d).map (due k a bits i),
    arcs a d, a * d - (k * (d - 1) + 1))

private theorem polyUrgent {i j : A → ℕ} {b : A → Word} (ha : NumP e n)
    (hb : WordMap e b) (hi : NumP e i) (hj : NumP e j) :
    WordMap e (fun x => urgent (n x) (b x) (i x) (j x)) := by
  have t := hj.sub (numConst e 1)
  have p := ha.pairsCode.atIndex t
  have same := ((p.map polyFirstFrame).natEq hi).combine
    ((p.map polyAfterFrame).natEq hi) (· || ·)
  have edge := ((hb.map polyBits).atIndex t).map (polyHead polySelf)
  exact edge.combine same (fun z w => !z && w)

private theorem polyDue {k i j : A → ℕ} {b : A → Word} (hk : NumP e k) (ha : NumP e n)
    (hb : WordMap e b) (hi : NumP e i) (hj : NumP e j) :
    NumP e (fun x => due (k x) (n x) (b x) (i x) (j x)) := by
  have one := numConst e 1
  have test := (one.lt hj).combine (polyUrgent ha hb hi (hj.sub one)) (· && ·)
  have extra : NumP e (fun x => if hot (n x) (b x) (i x) (j x) then 1 else k x) := by
    have h2 := test.cond one hk
    simp only [← apply_ite unary] at h2
    exact h2
  simpa only [NumP, due, apply_ite unary] using
    (hj.lt one).cond one ((hj.mul hk).add extra)

private theorem polyArcs (ha : NumP e n) (hd : NumP e m) :
    WordMap e (fun x => bitEncode (arcs (n x) (m x))) := by
  have base := ((indexP e).mul hd.up).up
  have j := indexP (ext e)
  have p := base.add j
  have out := (p.bin.frame.app (p.add (numConst _ 1)).bin).frame
  simp only [arcs, codeFlat, codeMap]
  exact ha.loop ((hd.sub (numConst _ 1)).up.loop out)

private theorem polyBuild {k : A → ℕ} {b : A → Word} (hk : NumP e k)
    (ha : NumP e n) (hb : WordMap e b) :
    WordMap e (fun x => bitEncode (build (k x) (n x) (b x))) := by
  have size : NumP e (fun x => (b x).length) := hb.map polySize
  have d := size.add (numConst _ 2)
  have t := polyDue hk.up.up ha.up.up hb.up.up (indexP e).up (indexP (ext e))
  have bound := (ha.mul d).sub ((hk.mul (d.sub (numConst _ 1))).add (numConst _ 1))
  have deadlines : WordMap e (fun x => bitEncode (build (k x) (n x) (b x)).2.1) := by
    simp only [build, codeFlat, codeMap]
    exact ha.loop (d.up.loop t.bin.frame)
  exact (constP e (delimit (bitEncode ([[0]] : List (List ℕ))))).app
    (deadlines.frame.app ((polyArcs ha d).frame.app bound.bin))

private theorem bitAt {α : Type} [BitstringEncoding α] (xs : List α) (r : ℕ) :
    frameAt (encodeNat r) (bitEncode xs) = (xs.map bitEncode).getD r [] := by
  change frameAt _ (((xs.map bitEncode).map delimit).flatten) = _
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem urgent_at {a : ℕ} {b : Word} (h : b.length = (pairs a).length)
    (i r : ℕ) (hr : r < b.length) :
    urgent a b i (r + 1) = true ↔ b[r] = false ∧
      ((pairs a)[r]'(by omega) |>.1) = i ∨
      b[r] = false ∧ ((pairs a)[r]'(by omega) |>.2) = i := by
  have hp : r < (pairs a).length := by omega
  simp only [urgent, Nat.add_sub_cancel, bitAt, List.getD, List.getElem?_map,
    List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]
  generalize (pairs a)[r] = p
  change ((!([b[r]] : Word).headD false && (decide
    (decodeNat (firstFrame (delimit (encodeNat p.1) ++ encodeNat p.2)) = i) ||
    decide (decodeNat (afterFrame (delimit (encodeNat p.1) ++ encodeNat p.2)) = i))) = true) ↔ _
  simp [decode_encodeNat, and_or_left]

private abbrev Job (a : ℕ) (b : Word) := Fin a × Fin (b.length + 2)

private theorem rows_length (a d : ℕ) (f : ℕ → ℕ → ℕ) :
    ((List.range a).flatMap fun i => (List.range d).map (f i)).length = a * d := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

private theorem rows_get (a d : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ) (hi : i < a) (hj : j < d) :
    ((List.range a).flatMap fun v => (List.range d).map (f v))[i * d + j]? = some (f i j) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i = a
    · subst i
      rw [List.getElem?_append_right (by rw [rows_length]; omega), rows_length]
      simp [hj]
    · rw [List.getElem?_append_left, ih (by omega)]
      rw [rows_length]
      have := Nat.mul_le_mul_right d (show i + 1 ≤ a by omega)
      rw [Nat.succ_mul] at this
      omega

variable {a k : ℕ} {b : List Bool}

private theorem total (k a : ℕ) (b : Word) :
    (build k a b).2.1.length = a * (b.length + 2) := rows_length _ _ _

private theorem blockLt {i j d a : ℕ} (hi : i < a) (hj : j < d) :
    i * d + j < a * d := by
  have h := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at h
  omega

private def task (k : ℕ) (p : Job a b) : Fin (build k a b).2.1.length :=
  ⟨p.1.val * (b.length + 2) + p.2.val, by rw [total]; exact blockLt p.1.isLt p.2.isLt⟩

private theorem uniqueBlock {i j u v d : ℕ} (hj : j < d) (hv : v < d)
    (h : i * d + j = u * d + v) : i = u ∧ j = v := by
  rcases lt_trichotomy i u with h' | rfl | h'
  · have := blockLt h' hj
    omega
  · exact ⟨rfl, by omega⟩
  · have := blockLt h' hv
    omega

private noncomputable def jobs (k a : ℕ) (b : Word) : Job a b ≃ Fin (build k a b).2.1.length :=
  Equiv.ofBijective (task k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro p q h
      obtain ⟨h₁, h₂⟩ := uniqueBlock p.2.isLt q.2.isLt (congrArg Fin.val h)
      exact Prod.ext (Fin.ext h₁) (Fin.ext h₂), by simp [Job, total]⟩)

private theorem jobDue (p : Job a b) :
    (build k a b).2.1.get (jobs k a b p) = due k a b p.1 p.2 := by
  apply Option.some.inj
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem]
  exact rows_get _ _ _ _ _ p.1.isLt p.2.isLt

private theorem jobDue' (p : Job a b) :
    (build k a b).2.1[((jobs k a b p) : ℕ)]'(jobs k a b p).isLt = due k a b p.1 p.2 :=
  jobDue p

private theorem mem_arcs {d x y : ℕ} :
    (x, y) ∈ arcs a d ↔ ∃ i < a, ∃ j, j + 1 < d ∧ x = i * d + j ∧ y = i * d + j + 1 := by
  simp only [arcs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, h₁, h₂⟩
    exact ⟨i, hi, j, by omega, h₁.symm, h₂.symm⟩
  · rintro ⟨i, hi, j, hj, h₁, h₂⟩
    exact ⟨i, hi, j, by omega, h₁.symm, h₂.symm⟩

private theorem jobPrec (p q : Job a b) :
    Prec (build k a b).2.2.1 (jobs k a b p) (jobs k a b q) ↔
      p.1 = q.1 ∧ q.2.val = p.2.val + 1 := by
  change (_, _) ∈ arcs a (b.length + 2) ↔ _
  rw [mem_arcs]
  constructor
  · rintro ⟨i, _, j, hj, hp, hq⟩
    obtain ⟨h₁, h₂⟩ := uniqueBlock p.2.isLt (show j < b.length + 2 by omega) hp
    have hq' : q.1.val * (b.length + 2) + q.2.val = i * (b.length + 2) + (j + 1) := by
      rw [← Nat.add_assoc]
      exact hq
    obtain ⟨h₃, h₄⟩ := uniqueBlock q.2.isLt hj hq'
    exact ⟨Fin.ext (h₁.trans h₃.symm), by omega⟩
  · rintro ⟨h, lt⟩
    refine ⟨p.1, p.1.isLt, p.2, by omega, rfl, ?_⟩
    change q.1.val * _ + q.2.val = _
    rw [h, lt, Nat.add_assoc]

private theorem arc_step {d : ℕ} {x : ℕ × ℕ} (h : x ∈ arcs a d) : x.2 = x.1 + 1 := by
  obtain ⟨u, v⟩ := x
  obtain ⟨i, _, j, _, rfl, rfl⟩ := mem_arcs.mp h
  rfl

private theorem arcs_nodup (d : ℕ) : (arcs a d).Nodup := by
  have pw : (arcs a d).Pairwise (fun x y => x.1 < y.1) := by
    unfold arcs
    rw [List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => by dsimp only; omega
    · refine List.pairwise_lt_range.imp ?_
      intro i₁ i₂ hlt x hx y hy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨j₁, hj₁, rfl⟩ := hx
      obtain ⟨j₂, hj₂, rfl⟩ := hy
      have := blockLt hlt (show j₁ < d by omega)
      dsimp only
      omega
  exact pw.imp fun h e => by rw [e] at h; exact lt_irrefl _ h

private theorem formed (k a : ℕ) (b : Word) : WellFormed (build k a b) := by
  refine ⟨⟨by simp [build], by simp [build], by simp [build]⟩, by simp [build], ?_⟩
  change ChainsWellFormed (build k a b).2.1.length (arcs a (b.length + 2))
  refine ⟨arcs_nodup _, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ h
    rw [total]
    obtain ⟨i, hi, j, hj, rfl, rfl⟩ := mem_arcs.mp h
    exact ⟨blockLt hi (by omega), blockLt hi hj⟩
  · intro x hx y hy h
    exact Prod.ext h (by rw [arc_step hx, arc_step hy, h])
  · intro x hx y hy h
    rw [arc_step hx, arc_step hy] at h
    have he := Nat.add_right_cancel h
    exact Prod.ext he (by rw [arc_step hx, arc_step hy, he])
  · have inc {i j} (h : Relation.TransGen (fun i j => (i, j) ∈ arcs a (b.length + 2)) i j) :
        i < j := by
      induction h with
      | single h => have := arc_step h; dsimp at this; omega
      | tail _ h ih => exact lt_trans ih (by have := arc_step h; dsimp at this; omega)
    exact fun i h => (lt_irrefl i) (inc h)

open Finset

private def zero (k a : ℕ) (b : Word) : Fin (build k a b).1.length := ⟨0, Nat.zero_lt_one⟩

private theorem zero_eq (s : Fin (build k a b).1.length) : s = zero k a b :=
  Fin.ext (Nat.lt_one_iff.mp s.isLt)

private theorem finish (σ : Fin (build k a b).2.1.length → Fin (build k a b).1.length → ℕ)
    (j : Fin (build k a b).2.1.length) :
    completionTime (fun _ _ => 1) σ j = σ j (zero k a b) + 1 := by
  unfold completionTime
  apply le_antisymm
  · refine Finset.sup_le fun s _ => ?_
    rw [zero_eq s]
  · exact Finset.le_sup (f := fun s => σ j s + 1) (Finset.mem_univ _)

private def good (k : ℕ) (σ : Job a b → ℕ) :=
  univ.filter fun p => σ p < due k a b p.1 p.2

private theorem countGood (σ : Fin (build k a b).2.1.length → Fin (build k a b).1.length → ℕ)
    (τ : Job a b → ℕ) (hτ : ∀ p, σ (jobs k a b p) (zero k a b) = τ p) :
    (good k τ).card + (univ.filter fun t =>
      (build k a b).2.1.get t < completionTime (fun _ _ => 1) σ t).card =
        a * (b.length + 2) := by
  have he : good k τ = (univ.filter fun t =>
      ¬(build k a b).2.1.get t < completionTime (fun _ _ => 1) σ t).map
        (jobs k a b).symm.toEmbedding := by
    ext p
    simp [good, jobDue', finish, hτ]
  rw [he, card_map, add_comm, card_filter_add_card_filter_not, card_univ]
  simp [total]

private def Works (k : ℕ) (σ : Job a b → ℕ) :=
  Injective σ ∧ (∀ p q : Job a b, p.1 = q.1 → p.2 < q.2 → σ p < σ q) ∧
    k * (b.length + 1) + 1 ≤ (good k σ).card

private theorem works_iff (b : Word) (hk : 2 ≤ k) (ha : k ≤ a) :
    MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible (build k a b) ↔
      ∃ σ : Job a b → ℕ, Works k σ := by
  have h := Nat.mul_le_mul_right (b.length + 2) ha
  rw [Nat.mul_succ k] at h
  constructor
  · rintro ⟨σ, m, ⟨⟨hm, -, hdis⟩, hp⟩, bound⟩
    have inj : Injective fun t => σ t (zero k a b) := by
      intro t t' heq
      have heq : σ t (zero k a b) = σ t' (zero k a b) := heq
      by_contra hne
      have same : m t (zero k a b) = m t' (zero k a b) :=
        Fin.ext ((List.mem_singleton.mp (hm t _)).trans (List.mem_singleton.mp (hm t' _)).symm)
      have hbad := hdis t _ t' _ (fun h' => hne (Prod.mk.inj h').1) same
      exact disjoint_left.mp hbad (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self _⟩)
        (mem_Ico.mpr ⟨heq.ge, Nat.lt_succ_of_le heq.le⟩)
    refine ⟨fun p => σ (jobs k a b p) (zero k a b), inj.comp (jobs k a b).injective, ?_, ?_⟩
    · have mono (v : Fin a) :
          StrictMono fun t : Fin (b.length + 2) => σ (jobs k a b (v, t)) (zero k a b) := by
        apply Fin.strictMono_iff_lt_succ.mpr
        intro t
        have hh := hp _ _ ((jobPrec (v, t.castSucc) (v, t.succ)).mpr ⟨rfl, by simp⟩)
          (zero k a b)
        rw [finish] at hh
        exact hh
      rintro ⟨v, s⟩ ⟨w, t⟩ hvw hst
      obtain rfl : v = w := hvw
      exact mono v hst
    · have := countGood σ _ fun _ => rfl
      change _ ≤ a * (b.length + 2) - (k * (b.length + 1) + 1) at bound
      omega
  · rintro ⟨σ, inj, prec, bound⟩
    refine ⟨fun t _ => σ ((jobs k a b).symm t), fun _ _ => 0,
      ⟨⟨fun t s => ?_, fun _ s s' hs => (hs ((zero_eq s).trans (zero_eq s').symm)).elim, ?_⟩,
        ?_⟩, ?_⟩
    · obtain rfl := zero_eq s
      exact List.mem_singleton.mpr rfl
    · intro i s j r hne _
      apply disjoint_left.mpr
      intro x hx hy
      have hx' := mem_Ico.mp hx
      have hy' := mem_Ico.mp hy
      dsimp only at hx' hy'
      apply hne
      refine Prod.ext ((jobs k a b).symm.injective (inj ?_)) ((zero_eq s).trans (zero_eq r).symm)
      change σ ((jobs k a b).symm i) = σ ((jobs k a b).symm j)
      omega
    · intro i j hij s
      obtain ⟨p, rfl⟩ := (jobs k a b).surjective i
      obtain ⟨q, rfl⟩ := (jobs k a b).surjective j
      rw [jobPrec] at hij
      rw [finish]
      simp only [Equiv.symm_apply_apply]
      exact prec p q hij.1 (by rw [Fin.lt_def]; omega)
    · have hc := countGood (fun t (_ : Fin (build k a b).1.length) => σ ((jobs k a b).symm t)) σ
        (fun p => by simp)
      change _ ≤ a * (b.length + 2) - (k * (b.length + 1) + 1)
      omega

private theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) {x y : α} :
    (if c then x else y) = x := by
  simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) {x y : α} :
    (if c then x else y) = y := by
  simp [h]

private theorem dite_t {α : Type} {c : Prop} [Decidable c] (h : c) {x : c → α} {y : ¬c → α} :
    dite c x y = x h := by
  simp [h]

private theorem dite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) {x : c → α} {y : ¬c → α} :
    dite c x y = y h := by
  simp [h]

private theorem due_zero (i : ℕ) : due k a b i 0 = 1 := by
  simp [due]

private theorem due_pos {i j : ℕ} (hj : 0 < j) :
    due k a b i j = j * k + if hot a b i j then 1 else k := by
  rw [due, ite_f (by simp; omega)]

private theorem due_le (hk : 1 ≤ k) (i j : ℕ) : due k a b i j ≤ (j + 1) * k := by
  unfold due
  simp only [Nat.add_mul, Nat.one_mul]
  split_ifs <;> omega

private theorem hot_two {i j : ℕ} (h : hot a b i j = true) : 1 < j := by
  simp only [hot, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem due_hot {i j : ℕ} (h : hot a b i j = true) : due k a b i j = j * k + 1 := by
  rw [due_pos (by have := hot_two h; omega), ite_t h]

private theorem hot_iff (h : b.length = (pairs a).length) (i r : ℕ) (hr : r < b.length) :
    hot a b i (r + 2) = true ↔ b[r] = false ∧
      (((pairs a)[r]'(by omega)).1 = i ∨ ((pairs a)[r]'(by omega)).2 = i) := by
  rw [hot, Bool.and_eq_true, decide_eq_true_eq, show r + 2 - 1 = r + 1 by omega,
    urgent_at h i r hr]
  simp [and_or_left]

private theorem adj_false_of_pair (h : b.length = (pairs a).length) {r : ℕ}
    (hr : r < b.length) (hb : b[r] = false) :
    adjBits a b ((pairs a)[r]'(by omega)).1 ((pairs a)[r]'(by omega)).2 = false := by
  have hp : r < (pairs a).length := by omega
  have hm : ((pairs a)[r].1, (pairs a)[r].2) ∈ pairs a := List.getElem_mem hp
  have hm' := mem_pairs.mp hm
  have hidx : (pairs a).idxOf (pairs a)[r] = r := (pairs_nodup a).idxOf_getElem r hp
  rw [adjBits_eq_getElem h hm'.1 hm'.2]
  simp only [Prod.mk.eta, hidx, hb]

private theorem pair_of_nonadj (h : b.length = (pairs a).length) {i i' : ℕ} (hii : i < i')
    (hi' : i' < a) (hadj : adjBits a b i i' = false) :
    ∃ r, ∃ hr : r < b.length, b[r] = false ∧ ((pairs a)[r]'(by omega)) = (i, i') := by
  have hm : (i, i') ∈ pairs a := mem_pairs.mpr ⟨hii, hi'⟩
  have hl := List.idxOf_lt_length_of_mem hm
  refine ⟨(pairs a).idxOf (i, i'), by omega, ?_, List.getElem_idxOf hl⟩
  rw [adjBits_eq_getElem h hii hi'] at hadj
  exact hadj

private theorem hot_of_nonadj (h : b.length = (pairs a).length) {i i' : Fin a} (hne : i ≠ i')
    (hadj : ¬(toGraph a b).Adj i i') :
    ∃ r < b.length, hot a b i (r + 2) = true ∧ hot a b i' (r + 2) = true := by
  have hf : adjBits a b i i' = false := by
    by_contra hc
    exact hadj ⟨hne, by simpa using hc⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with lt | gt
  · obtain ⟨r, hr, hb, hp⟩ := pair_of_nonadj h lt i'.isLt hf
    exact ⟨r, hr, (hot_iff h _ r hr).mpr ⟨hb, by simp [hp]⟩,
      (hot_iff h _ r hr).mpr ⟨hb, by simp [hp]⟩⟩
  · rw [adjBits_comm] at hf
    obtain ⟨r, hr, hb, hp⟩ := pair_of_nonadj h gt i.isLt hf
    exact ⟨r, hr, (hot_iff h _ r hr).mpr ⟨hb, by simp [hp]⟩,
      (hot_iff h _ r hr).mpr ⟨hb, by simp [hp]⟩⟩

private theorem adj_of_hot (h : b.length = (pairs a).length) {i i' j : ℕ}
    (hj : j < b.length + 2) (hi : hot a b i j = true) (hi' : hot a b i' j = true)
    (hne : i ≠ i') : adjBits a b i i' = false := by
  have h2 := hot_two hi
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  have hr : r < b.length := by omega
  rw [hot_iff h i r hr] at hi
  rw [hot_iff h i' r hr] at hi'
  have hf := adj_false_of_pair h hr hi.1
  rcases hi.2 with e1 | e1 <;> rcases hi'.2 with e2 | e2
  · exact absurd (e1.symm.trans e2) hne
  · rw [← e1, ← e2]
    exact hf
  · rw [← e1, ← e2, adjBits_comm]
    exact hf
  · exact absurd (e1.symm.trans e2) hne

private theorem works_of_clique (h : b.length = (pairs a).length) (hk : 2 ≤ k)
    {s : Finset (Fin a)} (hs : (toGraph a b).IsNClique k s) :
    ∃ σ : Job a b → ℕ, Works k σ := by
  classical
  let e : Fin k ≃ s := (s.equivFinOfCardEq hs.card_eq).symm
  let z : Fin k := ⟨0, by omega⟩
  let L : ℕ → Fin k := fun j =>
    if hx : ∃ c, hot a b (e c : Fin a) j = true then hx.choose else z
  have hL : ∀ c j, j < b.length + 2 → hot a b (e c : Fin a) j = true → L j = c := by
    intro c j hj hc
    have hx : ∃ c, hot a b (e c : Fin a) j = true := ⟨c, hc⟩
    simp only [L, dite_t hx]
    by_contra hne
    have hne' : ((e hx.choose : Fin a) : ℕ) ≠ (e c : Fin a) := by
      intro heq
      exact hne (e.injective (Subtype.ext (Fin.ext heq)))
    have hf := adj_of_hot h hj hx.choose_spec hc hne'
    have hadj := hs.isClique (Finset.mem_coe.2 (e hx.choose).2) (Finset.mem_coe.2 (e c).2)
      (fun heq => hne' (congrArg Fin.val heq))
    have h2 : adjBits a b (e hx.choose : Fin a) (e c : Fin a) = true := hadj.2
    rw [hf] at h2
    exact Bool.false_ne_true h2
  have hL0 : L 0 = z := by
    simp [L, hot]
  let σ : Job a b → ℕ := fun p =>
    if hp : p.1 ∈ s then p.2.val * k + (Equiv.swap z (L p.2) (e.symm ⟨p.1, hp⟩)).val
    else (b.length + 2) * k + p.1.val * (b.length + 2) + p.2.val
  have pos_lt : ∀ c j, (Equiv.swap z (L j) c).val < k := fun c j => (Equiv.swap z (L j) c).isLt
  have hsel : ∀ p : Job a b, ∀ hp : p.1 ∈ s,
      σ p = p.2.val * k + (Equiv.swap z (L p.2) (e.symm ⟨p.1, hp⟩)).val := by
    intro p hp
    simp only [σ, dite_t hp]
  have hns : ∀ p : Job a b, p.1 ∉ s →
      σ p = (b.length + 2) * k + p.1.val * (b.length + 2) + p.2.val := by
    intro p hp
    simp only [σ, dite_f hp]
  have sel_lt : ∀ p : Job a b, p.1 ∈ s → σ p < (p.2.val + 1) * k := by
    intro p hp
    rw [hsel p hp, Nat.add_mul, Nat.one_mul]
    have := pos_lt (e.symm ⟨p.1, hp⟩) p.2
    omega
  have sel_ge : ∀ p : Job a b, p.1 ∈ s → p.2.val * k ≤ σ p := by
    intro p hp
    rw [hsel p hp]
    omega
  have bound : ∀ p : Job a b, p.1 ∈ s → σ p < (b.length + 2) * k := fun p hp =>
    (sel_lt p hp).trans_le (Nat.mul_le_mul_right _ p.2.isLt)
  have hpos : ∀ c (j : Fin (b.length + 2)),
      σ ((e c : Fin a), j) = j.val * k + (Equiv.swap z (L j) c).val := by
    intro c j
    rw [hsel ((e c : Fin a), j) (e c).2]
    simp
  have inj : Injective σ := by
    intro p q hpq
    by_cases hp : p.1 ∈ s <;> by_cases hq : q.1 ∈ s
    · rw [hsel p hp, hsel q hq] at hpq
      obtain ⟨h1, h2⟩ := uniqueBlock (pos_lt _ _) (pos_lt _ _) hpq
      have h1' : p.2 = q.2 := Fin.ext h1
      rw [h1'] at h2
      have h3 := (Equiv.swap z (L q.2)).injective (Fin.ext h2)
      have h4 := congrArg Subtype.val (e.symm.injective h3)
      exact Prod.ext h4 h1'
    · have := bound p hp
      rw [hns q hq] at hpq
      omega
    · have := bound q hq
      rw [hns p hp] at hpq
      omega
    · rw [hns p hp, hns q hq] at hpq
      obtain ⟨h1, h2⟩ := uniqueBlock p.2.isLt q.2.isLt (by omega :
        p.1.val * (b.length + 2) + p.2.val = q.1.val * (b.length + 2) + q.2.val)
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have mono : ∀ p q : Job a b, p.1 = q.1 → p.2 < q.2 → σ p < σ q := by
    intro p q h12 hlt
    by_cases hp : p.1 ∈ s
    · have hq : q.1 ∈ s := h12 ▸ hp
      have := sel_lt p hp
      have := sel_ge q hq
      have : (p.2.val + 1) * k ≤ q.2.val * k := Nat.mul_le_mul_right _ (Fin.lt_def.mp hlt)
      omega
    · have hq : q.1 ∉ s := h12 ▸ hp
      rw [hns p hp, hns q hq, h12]
      have : p.2.val < q.2.val := hlt
      omega
  refine ⟨σ, inj, mono, ?_⟩
  let f : Option (Fin k × Fin (b.length + 1)) → Job a b := fun o =>
    o.elim ((e z : Fin a), ⟨0, by omega⟩) fun cj => ((e cj.1 : Fin a), ⟨cj.2.val + 1, by omega⟩)
  have hcard : (univ : Finset (Option (Fin k × Fin (b.length + 1)))).card =
      k * (b.length + 1) + 1 := by
    simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f
  · intro o _
    simp only [good, Finset.mem_coe, mem_filter, mem_univ, true_and]
    rcases o with _ | ⟨c, j⟩
    · change σ ((e z : Fin a), ⟨0, by omega⟩) < due k a b ((e z : Fin a) : ℕ) 0
      rw [hpos, due_zero]
      simp [hL0, z]
    · change σ ((e c : Fin a), ⟨j.val + 1, by omega⟩) < due k a b ((e c : Fin a) : ℕ) (j.val + 1)
      rw [hpos, due_pos (by omega)]
      by_cases hh : hot a b (e c : Fin a) (j.val + 1) = true
      · rw [ite_t hh, hL c _ (by omega) hh, Equiv.swap_apply_right]
        simp [z]
      · rw [ite_f hh]
        exact Nat.add_lt_add_left (pos_lt _ _) _
  · intro o1 _ o2 _ heq
    rcases o1 with _ | ⟨c, j⟩ <;> rcases o2 with _ | ⟨c', j'⟩
    · rfl
    · have := congrArg (fun p : Job a b => p.2.val) heq
      simp [f] at this
    · have := congrArg (fun p : Job a b => p.2.val) heq
      simp [f] at this
    · have h1 : (e c : Fin a) = e c' := congrArg Prod.fst heq
      have h2 : j.val + 1 = j'.val + 1 := congrArg (fun p : Job a b => p.2.val) heq
      have hc : c = c' := e.injective (Subtype.ext h1)
      rw [hc, show j = j' from Fin.ext (by omega)]

private theorem clique_of_works (h : b.length = (pairs a).length) (hk : 2 ≤ k)
    {σ : Job a b → ℕ} (hw : Works k σ) : ∃ s, (toGraph a b).IsNClique k s := by
  classical
  obtain ⟨inj, mono, hG⟩ := hw
  have hk1 : 1 ≤ k := by omega
  have gdue : ∀ p, p ∈ good k σ ↔ σ p < due k a b p.1 p.2 := by
    intro p
    simp [good]
  have gb : ∀ p ∈ good k σ, σ p < (b.length + 2) * k := by
    intro p hp
    exact ((gdue p).mp hp).trans_le ((due_le hk1 _ _).trans (Nat.mul_le_mul_right _ p.2.isLt))
  have g0 : ∀ p ∈ good k σ, p.2.val = 0 → σ p = 0 := by
    intro p hp h0
    have := (gdue p).mp hp
    rw [h0, due_zero] at this
    omega
  let X : Finset (Fin a) :=
    univ.filter fun i => ∃ j : Fin (b.length + 2), 0 < j.val ∧ (i, j) ∈ good k σ
  let G0 := (good k σ).filter fun p => p.2.val = 0
  have hG0 : G0.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    simp only [G0, mem_filter] at hp hq
    exact inj ((g0 p hp.1 hp.2).trans (g0 q hq.1 hq.2).symm)
  let S : Finset (Fin (b.length + 2)) := univ.map (Fin.succEmb (b.length + 1))
  have memS : ∀ j, j ∈ S ↔ 0 < j.val := by
    intro j
    simp only [S, Finset.mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      simp
    · intro hj
      exact ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
  have cardS : S.card = b.length + 1 := by simp [S]
  have cover : good k σ ⊆ G0 ∪ X ×ˢ S := by
    intro p hp
    rcases Nat.eq_zero_or_pos p.2.val with h0 | h0
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h0⟩)
    · refine mem_union_right _ (mem_product.mpr ⟨?_, (memS _).mpr h0⟩)
      simp only [X, mem_filter, mem_univ, true_and]
      exact ⟨p.2, h0, hp⟩
  have up : (good k σ).card ≤ 1 + X.card * (b.length + 1) := by
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [card_product, cardS] at this
    omega
  let Z := X.map ⟨fun i => (i, (⟨0, by omega⟩ : Fin (b.length + 2))), fun i j hij => by
    simpa using hij⟩
  let W := (univ : Finset (Job a b)).filter fun p => σ p < (b.length + 2) * k
  have hW : W.card ≤ (b.length + 2) * k := by
    have := Finset.card_le_card_of_injOn σ (t := range ((b.length + 2) * k)) (s := W)
      (fun p hp => by simpa [W] using hp) (fun p _ q _ hpq => inj hpq)
    simpa using this
  have hsub : good k σ ∪ Z ⊆ W := by
    intro p hp
    simp only [W, mem_filter, mem_univ, true_and]
    rcases mem_union.mp hp with hp | hp
    · exact gb p hp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
      simp only [X, mem_filter, mem_univ, true_and] at hi
      obtain ⟨j, hj, hg⟩ := hi
      exact (mono (i, ⟨0, by omega⟩) (i, j) rfl (Fin.lt_def.mpr hj)).trans (gb _ hg)
  have hinter : (good k σ ∩ Z).card ≤ 1 := by
    refine (card_le_card ?_).trans hG0
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_inter.mp hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp2
    exact mem_filter.mpr ⟨hp1, rfl⟩
  have low : (good k σ).card + X.card ≤ (b.length + 2) * k + 1 := by
    have h1 := card_union_add_card_inter (good k σ) Z
    have h2 := card_le_card hsub
    have h3 : Z.card = X.card := card_map _
    omega
  have hm : (b.length + 2) * k = k * (b.length + 1) + k := by ring
  have hXk : X.card = k := by
    have le : X.card ≤ k := by omega
    have : k * (b.length + 1) ≤ X.card * (b.length + 1) := by omega
    have := Nat.le_of_mul_le_mul_right this (by omega)
    omega
  have full : ∀ i ∈ X, ∀ j : Fin (b.length + 2), 0 < j.val → (i, j) ∈ good k σ := by
    intro i hi j hj
    by_contra hn
    have cover' : good k σ ⊆ G0 ∪ (X ×ˢ S).erase (i, j) := by
      intro p hp
      rcases mem_union.mp (cover hp) with h1 | h1
      · exact mem_union_left _ h1
      · refine mem_union_right _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl
        exact hn hp
    have hmem : (i, j) ∈ X ×ˢ S := mem_product.mpr ⟨hi, (memS j).mpr hj⟩
    have := (card_le_card cover').trans (card_union_le _ _)
    rw [card_erase_of_mem hmem, card_product, cardS, hXk] at this
    have : 1 ≤ k * (b.length + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  refine ⟨X, ⟨?_, hXk⟩⟩
  intro i hi i' hi' hne
  by_contra hadj
  obtain ⟨r, hr, h1, h2⟩ := hot_of_nonadj h hne hadj
  have hi0 : i ∈ X := Finset.mem_coe.mp hi
  have hi0' : i' ∈ X := Finset.mem_coe.mp hi'
  let J : Fin (b.length + 2) := ⟨r + 2, by omega⟩
  let T : Finset (Fin (b.length + 2)) :=
    univ.map (Fin.castLEEmb (show r + 2 ≤ b.length + 2 by omega))
  have memT : ∀ j, j ∈ T ↔ j.val < r + 2 := by
    intro j
    simp only [T, Finset.mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      simp
    · intro hj
      exact ⟨⟨j.val, hj⟩, Fin.ext (by simp)⟩
  have cardT : T.card = r + 2 := by simp [T]
  let Y := X ×ˢ T ∪ {(i, J), (i', J)}
  have hdisj : Disjoint (X ×ˢ T) {(i, J), (i', J)} := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have := (memT p.2).mp (mem_product.mp hp).2
    rcases Finset.mem_insert.mp hp' with rfl | hp'
    · simp [J] at this
    · rw [Finset.mem_singleton.mp hp'] at this
      simp [J] at this
  have hpair : ({(i, J), (i', J)} : Finset (Job a b)).card = 2 := by
    rw [card_pair]
    intro heq
    exact hne (congrArg Prod.fst heq)
  have hY : Y.card = k * (r + 2) + 2 := by
    rw [card_union_of_disjoint hdisj, card_product, cardT, hpair, hXk]
  have hlate : ∀ p ∈ Y, σ p < (r + 2) * k + 1 := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      have hlt := (memT p.2).mp hp2
      rcases Nat.eq_zero_or_pos p.2.val with h0 | h0
      · let q : Job a b := (p.1, ⟨1, by omega⟩)
        have hq := (gdue q).mp (full p.1 hp1 _ (by simp))
        have hpq : σ p < σ q := mono p q rfl (Fin.lt_def.mpr (show p.2.val < 1 by omega))
        have := due_le (a := a) (b := b) hk1 (p.1 : ℕ) 1
        have : 2 * k ≤ (r + 2) * k := Nat.mul_le_mul_right _ (by omega)
        change σ q < due k a b p.1 1 at hq
        omega
      · have hq := (gdue p).mp (full p.1 hp1 p.2 h0)
        have := due_le (a := a) (b := b) hk1 (p.1 : ℕ) p.2
        have : (p.2.val + 1) * k ≤ (r + 2) * k := Nat.mul_le_mul_right _ (by omega)
        omega
    · have key : ∀ i0 ∈ X, hot a b (i0 : ℕ) (r + 2) = true → σ (i0, J) < (r + 2) * k + 1 := by
        intro i0 hx hh
        have hq := (gdue (i0, J)).mp (full i0 hx J (by simp [J]))
        rw [show ((J : Fin (b.length + 2)) : ℕ) = r + 2 from rfl, due_hot hh] at hq
        exact hq
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact key i hi0 h1
      · rw [Finset.mem_singleton.mp hp]
        exact key i' hi0' h2
  have := Finset.card_le_card_of_injOn σ (t := range ((r + 2) * k + 1)) (s := Y)
    (fun p hp => by simpa using hlate p hp) (fun p _ q _ hpq => inj hpq)
  rw [card_range, hY, Nat.mul_comm] at this
  omega

private theorem clique_iff_works (h : b.length = (pairs a).length) (hk : 2 ≤ k) :
    (∃ s, (toGraph a b).IsNClique k s) ↔ ∃ σ : Job a b → ℕ, Works k σ :=
  ⟨fun ⟨_, hs⟩ => works_of_clique h hk hs, fun ⟨_, hw⟩ => clique_of_works h hk hw⟩


private def yesI : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance := ([[0]], [], [], 0)

private def noI : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance := ([], [], [], 0)

private def inst (k n : ℕ) (bits : Word) : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance :=
  if decide (n < k) then noI else if decide (k < 2) then yesI else build k n bits

private theorem noI_false :
    ¬(WellFormed noI ∧ MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible noI) :=
  fun h => h.1.1.1 rfl

private theorem yesI_true :
    WellFormed yesI ∧ MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible yesI := by
  refine ⟨⟨⟨by simp [yesI], by simp [yesI], by simp [yesI]⟩, by simp [yesI],
    ⟨List.nodup_nil, by simp [yesI], by simp [yesI], by simp [yesI], fun i h => ?_⟩⟩,
    fun i => i.elim0, fun i => i.elim0,
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩,
    (card_le_univ _).trans (Fintype.card_fin _).le⟩
  rcases h with h | ⟨-, h⟩ <;> simp [yesI] at h

private theorem decide_inst (i : MPMOpenShopTwoMachinesUnitChainsLateJobsInstance) :
    mpmOpenShopTwoMachinesUnitChainsLateJobsDec (bitEncode i) = true ↔
      WellFormed i ∧ MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible i := by
  simp [mpmOpenShopTwoMachinesUnitChainsLateJobsDec, BitstringEncoding.bitDecode_bitEncode]

private theorem inst_correct {k n : ℕ} {bits : Word} (h : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNClique k s) ↔
      WellFormed (inst k n bits) ∧
        MPMOpenShopTwoMachinesUnitChainsLateJobsFeasible (inst k n bits) := by
  unfold inst
  by_cases hnk : n < k
  · rw [ite_t (by simpa using hnk)]
    refine ⟨fun ⟨s, hs⟩ => ?_, fun hh => (noI_false hh).elim⟩
    have := card_le_univ s
    rw [hs.card_eq, Fintype.card_fin] at this
    omega
  rw [ite_f (by simpa using hnk)]
  by_cases hk2 : k < 2
  · rw [ite_t (by simpa using hk2)]
    refine ⟨fun _ => yesI_true, fun _ => ?_⟩
    rcases Nat.lt_or_ge k 1 with hk0 | hk1
    · exact ⟨∅, by simp; omega⟩
    · have hk : k = 1 := by omega
      subst hk
      exact ⟨{⟨0, by omega⟩}, by simp⟩
  · rw [ite_f (by simpa using hk2)]
    have hk : 2 ≤ k := by omega
    have ha : k ≤ n := by omega
    rw [clique_iff_works h hk, works_iff bits hk ha]
    exact ⟨fun hh => ⟨formed k n bits, hh⟩, fun hh => hh.2⟩

private theorem polyFalses : IsPolyTime (fun x : Word => unary (x.count false)) := by
  have h := polyScan (fun (_ : Unit) b => ((), if b then [] else [true])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons c x ih => cases c <;> simp [scan, ← ih, unary, List.replicate_succ]

private theorem split_false (x : Word) (h : 1 ≤ x.count false) :
    ∃ k r, x = unary k ++ false :: r ∧ r.count false + 1 = x.count false := by
  induction x with
  | nil => simp at h
  | cons c x ih =>
    cases c with
    | false => exact ⟨0, x, by simp [unary], by simp⟩
    | true =>
      obtain ⟨k, r, rfl, hr⟩ := ih (by simpa using h)
      exact ⟨k + 1, r, by simp [unary, List.replicate_succ], by simpa using hr⟩

private theorem parse (x : Word) (h : 1 < x.count false) :
    ∃ k n bits, x = unary k ++ false :: (unary n ++ false :: bits) := by
  obtain ⟨k, r, rfl, hr⟩ := split_false x (by omega)
  obtain ⟨n, bits, rfl, _⟩ := split_false r (by omega)
  exact ⟨k, n, bits, rfl⟩

private def kPart (x : Word) := readPart true x

private def nPart (x : Word) := readPart true (readPart false x)

private def bPart (x : Word) := readPart false (readPart false x)

private def valid (x : Word) : Bool :=
  decide (1 < x.count false) &&
    !decide (2 * (bPart x).length < (nPart x).length * ((nPart x).length - 1)) &&
    !decide ((nPart x).length * ((nPart x).length - 1) < 2 * (bPart x).length)

private def reduce (x : Word) : Word :=
  if valid x then bitEncode (inst (kPart x).length (nPart x).length (bPart x))
  else bitEncode noI

private theorem polyReduce : IsPolyTime reduce := by
  have kW : WordMap (id : Word → Word) kPart := ⟨_, polyPart true, fun _ => rfl⟩
  have nW : WordMap (id : Word → Word) nPart :=
    ⟨_, (polyPart false).comp (polyPart true), fun _ => rfl⟩
  have bW : WordMap (id : Word → Word) bPart :=
    ⟨_, (polyPart false).comp (polyPart false), fun _ => rfl⟩
  have kP : NumP id (fun x => (kPart x).length) := kW.map polySize
  have nP : NumP id (fun x => (nPart x).length) := nW.map polySize
  have bP : NumP id (fun x => (bPart x).length) := bW.map polySize
  have cP : NumP id (fun x : Word => x.count false) := ⟨_, polyFalses, fun _ => rfl⟩
  have lhs := (numConst id 2).mul bP
  have rhs := nP.mul (nP.sub (numConst id 1))
  have vW : WordMap id valid :=
    (((numConst id 1).lt cP).combine (lhs.lt rhs) (fun z w => z && !w)).combine
      (rhs.lt lhs) (fun z w => z && !w)
  have iW : WordMap id (fun x => bitEncode (inst (kPart x).length (nPart x).length (bPart x))) := by
    simp only [inst, apply_ite bitEncode]
    exact (nP.lt kP).cond (constP _ _) ((kP.lt (numConst _ 2)).cond (constP _ _)
      (polyBuild kP nP bW))
  obtain ⟨g, hg, he⟩ := vW.cond iW (constP id (bitEncode noI))
  have : g = reduce := funext fun x => he x
  exact this ▸ hg

private theorem count_enc (k n : ℕ) (bits : Word) :
    (encodeKG k n bits).count false = bits.count false + 2 := by
  simp [encodeKG, List.count_append, List.count_replicate]

private theorem len_unary (n : ℕ) : (unary n).length = n := by
  simp [unary]

private theorem kPart_enc (k n : ℕ) (bits : Word) : kPart (encodeKG k n bits) = unary k := by
  change readPart true (unary k ++ false :: (unary n ++ false :: bits)) = _
  rw [readPart_eq, ite_t rfl]

private theorem nPart_enc (k n : ℕ) (bits : Word) : nPart (encodeKG k n bits) = unary n := by
  change readPart true (readPart false (unary k ++ false :: (unary n ++ false :: bits))) = _
  rw [readPart_eq, ite_f Bool.false_ne_true, readPart_eq, ite_t rfl]

private theorem bPart_enc (k n : ℕ) (bits : Word) : bPart (encodeKG k n bits) = bits := by
  change readPart false (readPart false (unary k ++ false :: (unary n ++ false :: bits))) = _
  rw [readPart_eq, ite_f Bool.false_ne_true, readPart_eq, ite_f Bool.false_ne_true]

private theorem valid_enc {k n : ℕ} {bits : Word} (hl : bits.length = (pairs n).length) :
    valid (encodeKG k n bits) = true := by
  have h2 := two_mul_length_pairs n
  simp only [valid, count_enc, nPart_enc, bPart_enc, len_unary, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem reduce_correct (x : Word) :
    cliqueDec x = mpmOpenShopTwoMachinesUnitChainsLateJobsDec (reduce x) := by
  rw [Bool.eq_iff_iff, reduce]
  split
  · next hv =>
    have hc : 1 < x.count false := by
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1
    obtain ⟨k, n, bits, hx⟩ := parse x hc
    have hx' : x = encodeKG k n bits := hx
    subst hx'
    simp only [valid, nPart_enc, bPart_enc, len_unary, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hv
    have hl : bits.length = (pairs n).length := by
      have := two_mul_length_pairs n
      omega
    rw [kPart_enc, nPart_enc, bPart_enc, len_unary, len_unary, cliqueDec,
      kgDec_encodeKG_eq_true, decide_inst, ← inst_correct hl]
    exact ⟨fun hh => hh.2, fun hh => ⟨hl, hh⟩⟩
  · next hv =>
    rw [decide_inst]
    refine ⟨fun hh => ?_, fun hh => (noI_false hh).elim⟩
    exfalso
    simp only [cliqueDec, kgDec, decide_eq_true_eq] at hh
    obtain ⟨k, n, bits, rfl, hl, -⟩ := hh
    exact hv (valid_enc hl)

end Helpers

/-- **SAT reduces to MPM OPEN SHOP OMPM2|chains;p_ij=1|ΣU_i.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), as recorded in the Brucker-Knust
classification (with the special case `O2|p_ij=1;chains|ΣU_i`); Brucker (2007), Chapter 10
(model). -/
public theorem satDec_polyManyOneRed_mpmOpenShopTwoMachinesUnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mpmOpenShopTwoMachinesUnitChainsLateJobsDec
    := by
  obtain ⟨f, hf, hfx⟩ := Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
  exact ⟨reduce ∘ f, hf.comp polyReduce, fun x => (hfx x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.MPMOpenShopTwoMachinesUnitChainsLateJobs
