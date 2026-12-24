/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.FlowDecomposition

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.HamPathCheck
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.ChainOfFn
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# From SAT to k-Flow Weight Assignment

We use the loopless graphs produced by the SAT-to-3-COLOR reduction. Each vertex gets three
paths of positive weights summing to four: the path of weight two specifies its color. Each
edge gets three more paths, one for each color. For each color the paths of the two endpoints
and of the edge must sum to four, so the endpoints have different colors. Conversely, color
the edge with the missing color. Each sum is imposed by routing the three paths through an
arc of flow four and all other paths through a parallel arc carrying the remaining flow.

This derives the reduction via coloring rather than assuming hardness of Exact 3-Hitting Set.
-/

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

open Domains.Biology.ComputationalBiology.FlowDecomposition
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop

private abbrev Word := List Bool

private def unary (n : ℕ) : Word := List.replicate n false

private def Short (n : Word → ℕ) : Prop := IsPolyTime fun s => unary (n s)

private theorem short_length {f : Word → Word} (hf : IsPolyTime f) :
    Short (fun s => (f s).length) := by
  simpa [Short, unary, Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem Short.add {n m : Word → ℕ} (hn : Short n) (hm : Short m) :
    Short (fun s => n s + m s) := by
  simpa only [Short, unary, List.replicate_add] using polyAppend hn hm

private theorem Short.mul {n : Word → ℕ} (hn : Short n) (d : ℕ) :
    Short (fun s => n s * d) := by
  unfold Short
  convert IsPolyTime.comp hn (polySize (Polynomial.X * Polynomial.C d)) using 2 with x
  simp only [Function.comp_apply, unary, List.length_replicate]
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

private theorem Short.eq {n m : Word → ℕ} (hn : Short n) (hm : Short m) :
    IsPolyTime (fun s => decide (n s = m s)) := by
  have h := IsPolyTime.combine (· && ·) ((polyPair hm hn).comp polyLengthLe)
    ((polyPair hn hm).comp polyLengthLe)
  simpa [Function.comp_def, unary, le_antisymm_iff] using h

private theorem Short.binary {n : Word → ℕ} (hn : Short n) :
    IsPolyTime (fun s => bitEncode (n s)) := by
  have h : IsPolyTime (fun x : Word => Computability.encodeNat x.length) := by
    apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := .emit .hv) (done := .done) (Equiv.refl Bool) _
      (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    obtain ⟨w, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false
      (Function.update (fun _ => []) EmitSS.K.A (x.map fun _ => EmitSS.U))
      (by simp [TM2Program.cnt, List.map_const']) (by simp) (by simp) (by simp) (by simp)
    exact ⟨w, U, by simpa using hr, by simpa using ho⟩
  simpa [Function.comp_def, unary, BinaryNatEncoding.bitEncode_nat] using IsPolyTime.comp hn h

-- The finite control counts modulo d, emitting one mark per complete group or the final residue.
private theorem Short.divMod {n : Word → ℕ} (hn : Short n) (d : ℕ) (hd : 0 < d) (rem : Bool) :
    Short (fun s => if rem then n s % d else n s / d) := by
  let step (q : Fin d) (_ : Bool) : Fin d × Word :=
    if h : q.val + 1 < d then (⟨q.val + 1, h⟩, []) else (⟨0, hd⟩, if rem then [] else [false])
  let finish (q : Fin d) := if rem then unary q.val else []
  have run (k : ℕ) (q : Fin d) : scan step finish q (unary k) =
      unary (if rem then (q.val + k) % d else (q.val + k) / d) := by
    induction k generalizing q with
    | zero =>
      cases rem <;> simp [finish, unary, scan, Nat.mod_eq_of_lt q.isLt, Nat.div_eq_of_lt q.isLt]
    | succ k ih =>
      change scan step finish q (false :: unary k) = _
      rw [scan]
      by_cases h : q.val + 1 < d
      · simp [step, h, ih, Nat.add_assoc, Nat.add_comm 1]
      · have hq : q.val + (k + 1) = k + d := by omega
        rw [show step q false = (⟨0, hd⟩, if rem then [] else [false]) by simp [step, h]]
        simp only [ih, hq, Nat.zero_add, Nat.add_div_right _ hd, Nat.add_mod_right]
        cases rem <;> simp [unary, List.replicate_succ]
  simpa [Function.comp_def, run, Short] using
    IsPolyTime.comp hn (polyScan step finish ⟨0, hd⟩)

/-! ## Writing the lists of arcs and paths

The bounded iterator charges for growth at every step. Reserve `m * q(m)` bits when the
context and remaining counter occupy `m` bits, where `q` bounds one output block. Counting
down frees enough space to prepend that block. On arbitrary states we check the length bound.
-/

private theorem short_list {α : Type} [BitstringEncoding α] {n : Word → ℕ} (hn : Short n)
    (f : Word → ℕ → α)
    (hf : IsPolyTime (fun s => bitEncode (f (firstFrame s) (afterFrame s).length))) :
    IsPolyTime (fun x => bitEncode ((List.range (n x)).map (f x))) := by
  have hid : IsPolyTime (id : Word → Word) := ⟨Turing.idComputableInPolyTime _⟩
  let block (s : Word) := delimit (bitEncode (f (firstFrame s) (afterFrame s).length))
  have hb : IsPolyTime block := hf.comp polyDelimit
  obtain ⟨q, hq⟩ := hb.length_bound
  let pad (s : Word) := unary (s.length * q.eval s.length)
  have hp : IsPolyTime pad := by
    convert polySize (Polynomial.X * q) using 2 with s
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    rfl
  let state (s acc : Word) := delimit s ++ (delimit (pad s) ++ acc)
  let next (t : Word) := delimit (firstFrame (firstFrame t)) ++ (afterFrame (firstFrame t)).tail
  let out (t : Word) := afterFrame (afterFrame t)
  let candidate (t : Word) := state (next t) (block (next t) ++ out t)
  let step (t : Word) := if (afterFrame (firstFrame t)).isEmpty then t else
    if decide ((candidate t).length ≤ t.length) then candidate t else t
  have ho : IsPolyTime out := polyAfterFrame.comp polyAfterFrame
  have hnext : IsPolyTime next := polyPack (polyFirstFrame.comp polyFirstFrame)
    ((polyFirstFrame.comp polyAfterFrame).comp polyTail)
  have hc : IsPolyTime candidate := polyPack hnext
    (polyPack (hnext.comp hp) (polyAppend (hnext.comp hb) ho))
  have hs : IsPolyTime step := polyIte ((polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty)
    hid (polyIte ((polyPair hid hc).comp polyLengthLe) hc hid)
  have hit := hs.iterate 0 (fun t => by
    simp only [length_bitEncode_bits, step, decide_eq_true_eq]
    split_ifs <;> omega)
  let key (x : Word) (i : ℕ) := delimit x ++ unary i
  have run (x : Word) (i k : ℕ) (acc : Word) (hik : i ≤ k) :
      out (step^[k] (state (key x i) acc)) =
        (List.range i).flatMap (fun j => delimit (bitEncode (f x j))) ++ acc := by
    induction i generalizing k acc with
    | zero =>
      have fixed : step (state (key x 0) acc) = state (key x 0) acc := by
        simp only [step, state, key, firstFrame_delimit, afterFrame_delimit]
        rfl
      rw [Function.iterate_fixed fixed]
      simp [out, state]
    | succ i ih =>
      cases k with
      | zero => omega
      | succ k =>
        have he : next (state (key x (i + 1)) acc) = key x i := by
          simp [next, state, key, unary, List.replicate_succ]
        have bound : (candidate (state (key x (i + 1)) acc)).length ≤
            (state (key x (i + 1)) acc).length := by
          have hm : (key x (i + 1)).length = (key x i).length + 1 := by
            simp [key, unary, Nat.add_assoc]
          have hm' := Nat.mul_le_mul_left ((key x i).length + 1)
            (TM2Composition.eval_mono q (Nat.le_add_right (key x i).length 1))
          rw [Nat.succ_mul] at hm'
          have h := hq (key x i)
          rw [show candidate (state (key x (i + 1)) acc) =
            state (key x i) (block (key x i) ++ acc) by
              unfold candidate
              rw [he]
              simp [state, out]]
          simp only [state, List.length_append, length_delimit, pad, unary,
            List.length_replicate, hm]
          omega
        rw [Function.iterate_succ_apply]
        have hne : (afterFrame (firstFrame (state (key x (i + 1)) acc))).isEmpty = false := by
          simp [state, key, unary, List.replicate_succ]
        rw [show step (state (key x (i + 1)) acc) = candidate (state (key x (i + 1)) acc)
          by simp only [step, hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true bound]]
        unfold candidate
        rw [he, show out (state (key x (i + 1)) acc) = acc by simp [out, state]]
        rw [ih k _ (by omega), List.range_succ]
        simp [block, key, unary, List.append_assoc]
  have hk : IsPolyTime (fun x => key x (n x)) := polyPack hid hn
  have init := polyPack hk (polyPack (hk.comp hp) (polyConst []))
  convert (init.comp hit).comp ho using 2 with x
  change bitEncode _ = out (step^[_] (state (key x (n x)) []))
  rw [run _ _ _ _ (by simp only [length_bitEncode_bits, List.length_append,
    length_delimit, key, unary, List.length_replicate]; omega)]
  simp [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_def,
    Function.comp_def]

/-! ## Network and paths

Number the cuts from `0` to `r - 1`. The two arcs at cut `i` have indices `2i` and `2i + 1`.
Path `j` takes the first precisely when `pick i j` holds. Its required flow is four; the other
arc carries `b`. Thus each nonempty network enforces total weight `4 + b` as well as the
selected sums (`instance_iff`).
-/

private def arcs (r b : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range (r * 2)).map fun a => ((a / 2, a / 2 + 1), if a % 2 = 0 then 4 else b)

private def location (pick : ℕ → ℕ → Bool) (j i : ℕ) : ℕ :=
  if pick i j then i * 2 else i * 2 + 1

private def instanceCode (r b : ℕ) (pick : ℕ → ℕ → Bool) : Word :=
  bitEncode (((0, r, arcs r b) : NetworkCode),
    (List.range r).map fun j => (List.range r).map (location pick j))

private theorem arc_data {r b : ℕ} (e : Fin (arcs r b).length) :
    arcTail (arcs r b) e = e.val / 2 ∧ arcHead (arcs r b) e = e.val / 2 + 1 ∧
      arcFlow (arcs r b) e = if e.val % 2 = 0 then 4 else b := by
  rcases e with ⟨e, he⟩
  simp [arcTail, arcHead, arcFlow, List.get_eq_getElem, arcs]

private theorem dag (r b : ℕ) : IsSTDag (arcTail (arcs r b)) (arcHead (arcs r b)) 0 r := by
  have lt (e : Fin (arcs r b).length) : e.val < r * 2 := by simpa [arcs] using e.isLt
  refine ⟨⟨id, fun e => by simp [(arc_data e).1, (arc_data e).2.1]⟩, fun e => ?_,
    fun e => ?_, fun e he => ?_, fun e he => ?_⟩
  · simp [(arc_data e).2.1]
  · rw [(arc_data e).1]
    have := lt e
    omega
  · rw [(arc_data e).1] at he ⊢
    exact ⟨⟨e.val - 2, by omega⟩, (arc_data _).2.1.trans (by dsimp; omega)⟩
  · rw [(arc_data e).2.1] at he ⊢
    have := lt e
    exact ⟨⟨e.val + 2, by simp only [arcs, List.length_map, List.length_range]; omega⟩,
      (arc_data _).1.trans (by dsimp; omega)⟩

private def route {r : ℕ} (b : ℕ) (pick : ℕ → ℕ → Bool) (j : ℕ) (i : Fin r) :
    Fin (arcs r b).length :=
  ⟨location pick j i, by
    simp only [arcs, List.length_map, List.length_range, location]
    split <;> omega⟩

private theorem route_walk (r b : ℕ) (pick : ℕ → ℕ → Bool) (j : ℕ) :
    IsArcWalk (arcTail (arcs r b)) (arcHead (arcs r b)) 0 r
      (List.ofFn (route (r := r) b pick j)) := by
  have ends (i : Fin r) : arcTail (arcs r b) (route b pick j i) = i.val ∧
      arcHead (arcs r b) (route b pick j i) = i.val + 1 := by
    rw [(arc_data _).1, (arc_data _).2.1]
    simp only [route, location]
    split <;> omega
  refine ⟨fun h => by simpa using congrArg List.length h.symm, ?_, ?_, ?_⟩
  · cases r with
    | zero => simp
    | succ r => simp [List.ofFn_succ, (ends _).1]
  · rw [List.isChain_ofFn]
    intro i hi
    rw [(ends _).2, (ends _).1]
  · cases r with
    | zero => simp
    | succ r =>
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_ofFn_succ]
      simp [(ends _).2]

private theorem route_count {r b : ℕ} (pick : ℕ → ℕ → Bool) (j : ℕ)
    (e : Fin (arcs r b).length) :
    (List.ofFn (route (r := r) b pick j)).count e =
      if pick (e.val / 2) j = decide (e.val % 2 = 0) then 1 else 0 := by
  let i : Fin r := ⟨e.val / 2, by have := e.isLt; simp [arcs] at this; omega⟩
  have iff (k : Fin r) : route b pick j k = e ↔
      k = i ∧ pick i j = decide (e.val % 2 = 0) := by
    rw [Fin.ext_iff]
    simp only [route, location]
    by_cases h : k = i
    · subst k
      simp only [i, true_and]
      cases pick (e.val / 2) j <;> simp <;> omega
    · simp only [h, false_and, iff_false]
      simp only [Fin.ext_iff, i] at h
      split <;> omega
  rw [List.count_ofFn]
  simp only [iff]
  change _ = if pick i j = _ then _ else _
  split <;> rename_i h
  · exact Finset.card_eq_one.mpr ⟨i, by ext; simp [h]⟩
  · simp [h]

private def load {r : ℕ} (pick : ℕ → ℕ → Bool) (w : Fin r → ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin r, if pick i j then w j else 0

private theorem instance_iff (r b : ℕ) (pick : ℕ → ℕ → Bool) :
    kfwaDec (instanceCode r b pick) = true ↔
      ∃ w : Fin r → ℕ, (∀ j, 0 < w j) ∧ ∀ i < r, load pick w i = 4 ∧ ∑ j, w j = 4 + b := by
  simp only [instanceCode, kfwaDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [dag, true_and, HasWeightAssignment, isFlowDecomposition_iff]
  let paths := (List.range r).map fun j => (List.range r).map (location pick j)
  let E : Fin r ≃ Fin paths.length := finCongr (by simp [paths])
  let p (j : Fin paths.length) := List.ofFn (route (r := r) b pick j.val)
  have hp (j : Fin paths.length) : (p j).map Fin.val = paths.get j := by
    simp only [paths, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    apply List.ext_getElem
    · simp [p]
    · intro i hi hi'
      simp [p, route]
  have calcLoad (w : Fin paths.length → ℕ) (e : Fin (arcs r b).length) :
      (∑ j, w j * (p j).count e) =
        ∑ j : Fin r, if pick (e.val / 2) j = decide (e.val % 2 = 0) then w (E j) else 0 := by
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    simp only [p, route_count, mul_ite, mul_one, mul_zero]
    rfl
  have both (w : Fin r → ℕ) (i : ℕ) :
      load pick w i + (∑ j : Fin r, if pick i j = false then w j else 0) = ∑ j, w j := by
    rw [load, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by cases pick i j <;> simp
  constructor
  · rintro ⟨p', hp', w, _, hw, he⟩
    have eq : p' = p := funext fun j => (List.map_injective_iff.mpr Fin.val_injective)
      ((hp' j).trans (hp j).symm)
    subst p'
    refine ⟨w ∘ E, fun j => hw _, fun i hi => ?_⟩
    have a := he ⟨i * 2, by simp [arcs]; omega⟩
    have c := he ⟨i * 2 + 1, by simp [arcs]; omega⟩
    rw [(arc_data _).2.2, calcLoad] at a c
    simp [Nat.mul_add_div, Nat.mul_comm i 2] at a c
    exact ⟨a.symm, (both (w ∘ E) i).symm.trans (congrArg₂ Nat.add a.symm c.symm)⟩
  · rintro ⟨w, hw, he⟩
    refine ⟨p, hp, w ∘ E.symm, fun j => route_walk _ _ _ _, fun j => hw _, fun e => ?_⟩
    rw [(arc_data _).2.2, calcLoad]
    have he' : e.val / 2 < r := by have := e.isLt; simp [arcs] at this; omega
    obtain ⟨h, ht⟩ := he _ he'
    have h' := both w (e.val / 2)
    rw [h, ht] at h'
    split <;> rename_i hc
    · simpa [load, hc] using h.symm
    · simpa [hc] using (Nat.add_left_cancel h').symm

/-! ## Reading the graph and emitting a canonical instance

One record per vertex (empty), then one per edge (two unary endpoints). For each record
there are three paths and three cuts. A vertex repeats the same constraint on all three cuts.
An edge uses cut `c` for the three paths of color `c`.
-/

private def readStep : Option Bool → Bool → Option Bool × Word
  | none, true => (none, [false])
  | none, false => (some false, [])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def records := scan readStep (fun _ => []) none

private def endpoints (e : ℕ × ℕ) := delimit (unary e.1) ++ unary e.2

private def table (n : ℕ) (es : List (ℕ × ℕ)) := List.replicate n [] ++ es.map endpoints

private theorem records_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    records (encodeE n es) = ((table n es).map delimit).flatten := by
  let read := scan readStep (fun _ => [])
  have snd (v : ℕ) (xs : Word) : read (some true) (List.replicate v true ++ false :: xs) =
      delimit (unary v) ++ read (some false) xs := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [List.replicate_succ]
      exact congrArg ([true, false] ++ ·) ih
  have edge (u v : ℕ) (xs : Word) :
      read (some false) (List.replicate u true ++ false ::
        (List.replicate v true ++ false :: xs)) =
      delimit (endpoints (u, v)) ++ read (some false) xs := by
    induction u with
    | zero =>
      change [true, false] ++ read (some true) _ = _
      rw [snd]
      rfl
    | succ u ih =>
      rw [List.replicate_succ]
      exact congrArg ([true, true, true, false] ++ ·) ih
  have edges : read (some false) (edgeBits es) = ((es.map endpoints).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [HamVerify.edgeBits_cons e.1 e.2, edge, ih]
      rfl
  rw [encodeE_eq]
  induction n with
  | zero => exact edges
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (false :: ·) ih

private def slots (x : Word) := (marks [false] x).length

private def entry (x : Word) (i : ℕ) := frameAt (bitEncode i) x

private def vote (t : Word) (v c j d : ℕ) : Bool :=
  if t.isEmpty then decide (j = v) else
    decide (d = c) && (decide (j = v) || decide (j = (firstFrame t).length) ||
      decide (j = (afterFrame t).length))

private def picks (x : Word) (i j : ℕ) :=
  vote (entry x (i / 3)) (i / 3) (i % 3) (j / 3) (j % 3)

private def emit (x : Word) : Word :=
  instanceCode (slots x * 3) ((slots x - 1) * 4) (picks x)

private theorem poly_vote {t : Word → Word} {v c j d : Word → ℕ}
    (ht : IsPolyTime t) (hv : Short v) (hc : Short c) (hj : Short j) (hd : Short d) :
    IsPolyTime (fun s => vote (t s) (v s) (c s) (j s) (d s)) := by
  exact polyIteB (ht.comp polyIsEmpty) (hj.eq hv) (IsPolyTime.combine (· && ·) (hd.eq hc)
    (IsPolyTime.combine (· || ·) (IsPolyTime.combine (· || ·) (hj.eq hv)
      (hj.eq (short_length (ht.comp polyFirstFrame)))) (hj.eq (short_length
        (ht.comp polyAfterFrame)))))

private theorem poly_location {x : Word → Word} {i j : Word → ℕ}
    (hx : IsPolyTime x) (hi : Short i) (hj : Short j) :
    IsPolyTime (fun s => bitEncode (location (picks (x s)) (j s) (i s))) := by
  have div (n : Word → ℕ) (h : Short n) : Short (fun s => n s / 3) := h.divMod 3 (by decide) false
  have mod (n : Word → ℕ) (h : Short n) : Short (fun s => n s % 3) := h.divMod 3 (by decide) true
  have h := poly_vote (polyFrameAt (div i hi).binary hx) (div i hi) (mod i hi) (div j hj) (mod j hj)
  have one : Short (fun _ => 1) := polyConst _
  simp only [location, apply_ite bitEncode]
  exact polyIte h (hi.mul 2).binary ((hi.mul 2).add one).binary

private theorem poly_emit : IsPolyTime emit := by
  have hl : Short slots := short_length (polyBlocks [] (fun _ => []) (fun _ => [false]))
  have hr := hl.mul 3
  have ha : IsPolyTime (fun x => bitEncode (arcs (slots x * 3) ((slots x - 1) * 4))) := by
    apply short_list (hr.mul 2) (fun x a => ((a / 2, a / 2 + 1),
      if a % 2 = 0 then 4 else (slots x - 1) * 4))
    have hi := short_length polyAfterFrame
    have hd : Short (fun s => (afterFrame s).length / 2) := hi.divMod 2 (by decide) false
    have hm : Short (fun s => (afterFrame s).length % 2) := hi.divMod 2 (by decide) true
    have hb : Short (fun s => slots (firstFrame s) - 1) := by
      simpa [Short, unary, Function.comp_def] using
        short_length ((polyFirstFrame.comp hl).comp polyTail)
    have hzero : Short (fun _ => 0) := polyConst _
    have hone : Short (fun _ => 1) := polyConst _
    have hv := polyIte (hm.eq hzero) (polyConst (bitEncode (4 : ℕ))) (hb.mul 4).binary
    convert polyPack (polyPack hd.binary (hd.add hone).binary) hv using 2 with s
    simp only [decide_eq_true_eq]
    split <;> rfl
  have hp : IsPolyTime (fun x => bitEncode ((List.range (slots x * 3)).map fun j =>
      (List.range (slots x * 3)).map (location (picks x) j))) := by
    apply short_list hr (fun x j => (List.range (slots x * 3)).map (location (picks x) j))
    have hr' : Short (fun s => slots (firstFrame s) * 3) := polyFirstFrame.comp hr
    apply short_list hr' (fun s => location (picks (firstFrame s)) (afterFrame s).length)
    exact poly_location (polyFirstFrame.comp polyFirstFrame) (short_length polyAfterFrame)
      (short_length (polyFirstFrame.comp polyAfterFrame))
  exact polyPack (polyPack (polyConst (bitEncode (0 : ℕ))) (polyPack hr.binary ha)) hp

/-! ## The constraints imposed by the cuts -/

private theorem slots_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    slots (records (encodeE n es)) = n + es.length := by
  have h (k : ℕ) : (List.replicate k [false]).flatten = unary k := by
    induction k <;> simp_all [unary, List.replicate_succ]
  rw [slots, records_eq, marks_frames, h]
  simp [unary, table]

private theorem entry_eq (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    entry (records (encodeE n es)) i = (table n es).getD i [] := by
  simp [entry, records_eq, frameAt, undelimitBlocks_flatten_delimit,
    BinaryNatEncoding.bitEncode_nat]

private theorem entry_vertex {n : ℕ} (es : List (ℕ × ℕ)) {i : ℕ} (hi : i < n) :
    entry (records (encodeE n es)) i = [] := by
  simp only [entry_eq, table, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi)]
  simp

private theorem entry_edge {n : ℕ} {es : List (ℕ × ℕ)} {i : ℕ} (hi : n ≤ i)
    (hi' : i < n + es.length) :
    entry (records (encodeE n es)) i = endpoints es[i - n] := by
  simp only [entry_eq, table, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simpa using hi), List.length_replicate,
    List.getElem?_eq_getElem (by simp; omega)]
  simp

private abbrev idx {l : ℕ} (v : Fin l) (c : Fin 3) : Fin (l * 3) := finProdFinEquiv (v, c)

private theorem picks_idx (x : Word) {l : ℕ} (v j : Fin l) (c d : Fin 3) :
    picks x (idx v c) (idx j d) = vote (entry x v) v c j d := by
  have h (k : Fin l) (a : Fin 3) : (idx k a).val / 3 = k ∧ (idx k a).val % 3 = a := by
    change (a.val + 3 * k.val) / 3 = k.val ∧ (a.val + 3 * k.val) % 3 = a.val
    omega
  rw [picks, (h v c).1, (h v c).2, (h j d).1, (h j d).2]

private theorem load_vertex {x : Word} {l : ℕ} (w : Fin (l * 3) → ℕ) (v : Fin l) (c : Fin 3)
    (hv : entry x v = []) :
    load (picks x) w (idx v c) = ∑ d, w (idx v d) := by
  rw [load, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single v]
  · apply Finset.sum_congr rfl
    intro d _
    rw [show finProdFinEquiv (v, d) = idx v d from rfl, picks_idx, hv]
    simp [vote]
  · intro j _ hj
    exact Finset.sum_eq_zero fun d _ => by
      rw [show finProdFinEquiv (j, d) = idx j d from rfl, picks_idx, hv]
      simp [vote, show j.val ≠ v.val from mt Fin.ext hj]
  · simp

private theorem load_edge {x : Word} {l : ℕ} (w : Fin (l * 3) → ℕ) (v u z : Fin l)
    (c : Fin 3) (hv : entry x v = endpoints (u, z)) (hu : u ≠ v) (hz : z ≠ v) (hne : u ≠ z) :
    load (picks x) w (idx v c) = w (idx v c) + w (idx u c) + w (idx z c) := by
  have hn : (endpoints (u, z)).isEmpty = false := by
    change (delimit (unary u) ++ unary z).isEmpty = false
    cases u.val <;> rfl
  rw [load, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  let f (a j : Fin l) := if j = a then w (idx j c) else 0
  calc
    _ = ∑ j : Fin l, (f v j + f u j + f z j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ d, if picks x (idx v c) (idx j d) then w (idx j d) else 0) = _
      rw [Finset.sum_eq_single c]
      · rw [picks_idx, hv]
        rw [vote, hn, ite_eq_right (by decide : ¬false = true)]
        simp [endpoints, unary, Fin.val_inj]
        by_cases hj : j = v
        · subst j; simp [f, Ne.symm hu, Ne.symm hz]
        by_cases hj' : j = u
        · subst j; simp [f, hu, hne]
        simp [f, hj, hj']
      · intro d _ hd
        rw [picks_idx, hv]
        simp [vote, hn, show d.val ≠ c.val from mt Fin.ext hd]
      · simp
    _ = _ := by simp [f, Finset.sum_add_distrib]

private def weight (a c : Fin 3) : ℕ := if c = a then 2 else 1

private theorem color_weights {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (a : ℕ → Fin 3) (ha : ColProper a es) :
    kfwaDec (emit (records (encodeE n es))) = true := by
  rw [emit, slots_eq, instance_iff]
  let L := n + es.length
  let col (v : Fin L) : Fin 3 :=
    if h : v.val < n then a v else
      let e := es[v.val - n]'(by have := v.isLt; unfold L at this; omega)
      (-(a e.1 + a e.2))
  let w (j : Fin (L * 3)) := weight (col (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
  have val (v : Fin L) (c : Fin 3) : w (idx v c) = weight (col v) c := by
    simp only [w, idx, Equiv.symm_apply_apply]
  have sum (v : Fin L) : ∑ d, w (idx v d) = 4 := by
    simp only [Fin.sum_univ_three, val]
    exact (by decide : ∀ k, weight k 0 + weight k 1 + weight k 2 = 4) (col v)
  refine ⟨w, fun j => by simp only [w, weight]; split <;> decide, ?_⟩
  intro i hi
  obtain ⟨⟨v, c⟩, he⟩ := (finProdFinEquiv (m := L) (n := 3)).surjective ⟨i, hi⟩
  constructor
  · rw [show i = (idx v c).val from (congrArg Fin.val he).symm]
    by_cases h : v.val < n
    · rw [load_vertex w v c (entry_vertex es h), sum]
    have hv : v.val < n + es.length := v.isLt
    let e := es[v.val - n]'(by omega)
    have mem : e ∈ es := List.getElem_mem _
    obtain ⟨hu, hz, hne⟩ := hb e mem
    let u : Fin L := ⟨e.1, by unfold L; omega⟩
    let z : Fin L := ⟨e.2, by unfold L; omega⟩
    rw [load_edge w v u z c (entry_edge (Nat.le_of_not_lt h) hv)
      (by simp [Fin.ext_iff, u]; omega) (by simp [Fin.ext_iff, z]; omega)
      (by simpa [Fin.ext_iff, u, z] using hne), val, val, val]
    have fill : ∀ x y d : Fin 3, x ≠ y →
        weight (-(x + y)) d + weight x d + weight y d = 4 := by decide
    rw [show col u = a e.1 by simp [col, u, hu], show col z = a e.2 by simp [col, z, hz],
      show col v = -(a e.1 + a e.2) by simp [col, h, e]]
    exact fill _ _ _ (ha e mem)
  · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    change (∑ k : Fin L, ∑ d, w (idx k d)) = _
    simp only [sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, L]
    omega

private theorem weights_color {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : kfwaDec (emit (records (encodeE n es))) = true) : ∃ a, ColProper a es := by
  rw [emit, slots_eq, instance_iff] at h
  obtain ⟨w, hw, hload⟩ := h
  let L := n + es.length
  have get (v : Fin L) (c : Fin 3) := (hload _ (idx v c).isLt).1
  have heavy (v : Fin L) (hv : v.val < n) : ∃ c, 1 < w (idx v c) := by
    have hs := get v 0
    rw [load_vertex w v 0 (entry_vertex es hv), Fin.sum_univ_three] at hs
    by_contra! hle
    have := hle 0
    have := hle 1
    have := hle 2
    omega
  choose f hf using heavy
  let a (i : ℕ) : Fin 3 := if hi : i < n then f ⟨i, by unfold L; omega⟩ hi else 0
  have big (u : Fin L) (hu : u.val < n) : 1 < w (idx u (a u)) := by
    simpa [a, hu] using hf u hu
  refine ⟨a, fun e hem heq => ?_⟩
  obtain ⟨hu, hz, hne⟩ := hb e hem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hem
  let v : Fin L := ⟨n + i, by unfold L; omega⟩
  let u : Fin L := ⟨es[i].1, by unfold L; omega⟩
  let z : Fin L := ⟨es[i].2, by unfold L; omega⟩
  have hv : entry (records (encodeE n es)) v = endpoints (u, z) := by
    rw [entry_edge (by simp [v]) v.isLt]
    simp [v, u, z]
  have hs := get v (a z)
  rw [load_edge w v u z _ hv (by simp [Fin.ext_iff, v, u]; omega)
    (by simp [Fin.ext_iff, v, z]; omega) (by simpa [Fin.ext_iff, u, z] using hne)] at hs
  have h₁ := big u hu
  have h₂ := big z hz
  rw [show a u = a z from heq] at h₁
  have := hw (idx v (a z))
  omega

/-- **SAT reduces to k-Flow Weight Assignment.** There is a polynomial-time many-one reduction from
SAT (`Cslib.CookLevin.satDec`) to the k-Flow Weight Assignment problem `kfwaDec` that preserves the
answer on every bitstring.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Theorem 16, by a reduction from Exact 3-Hitting Set, which is
NP-hard by T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM Symposium on
Theory of Computing (1978), 216–226. -/
public theorem satDec_polyManyOneRed_kfwaDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec kfwaDec := by
  refine ⟨emit ∘ records ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyScan readStep (fun _ => []) none)).comp poly_emit, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := Complexity.NPComplete.GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨_, a, ha⟩ => color_weights hb a ha, fun h =>
    ⟨fun e mem => ⟨(hb e mem).1, (hb e mem).2.1⟩, weights_color hb h⟩⟩

end WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
