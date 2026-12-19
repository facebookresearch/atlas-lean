/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThirdNormalFormTestDefs

import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to THIRD NORMAL FORM TEST

`satDec_polyManyOneRed_thirdNormalFormTest` translates three-coloring into a question
about minimal keys of a relation scheme.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest

open MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName (deps attrs)
open Cslib.Databases

noncomputable section Helpers

open ComplexityTheory BitstringEncoding Computability Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
private abbrev Bits := List Bool

/-! ### Polynomial-time loops -/

private theorem polyId : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyIter {f : Bits → Bits} (hf : IsPolyTime f) (c : ℕ)
    (h : ∀ x, (f x).length ≤ x.length + c) :
    IsPolyTime (fun x => f^[(bitEncode x).length + 1] x) :=
  IsPolyTime.iterate hf (3 * c) fun x => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := h x
    omega

-- Delete one bit of the reserve for each bit emitted.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (a b : Bits) (k : ℕ) (hk : a.length ≤ k) :
    afterFrame (trim^[k] (delimit a ++ b)) = b.drop a.length := by
  induction a generalizing b k with
  | nil =>
    rw [iterate_fixed (show trim (delimit [] ++ b) = delimit [] ++ b by simp [trim])]
    simp
  | cons x a ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [iterate_succ_apply, show trim (delimit (x :: a) ++ b) = delimit a ++ b.tail by
        simp [trim], ih _ _ (by simpa using hk)]
      simp

private theorem polyDrop {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (b x).drop (a x).length) := by
  have ht : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := polyIter ht 1 fun s => by
    have := length_frames s
    unfold trim
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with x
  exact (trim_run _ _ _ (by
    rw [length_bitEncode_bits, List.length_append, length_delimit]
    omega)).symm

private def unary (i : ℕ) : Bits := List.replicate i false

private def collect (f : Bits → Bits) (n : ℕ) (x : Bits) : Bits :=
  (List.range n).flatMap fun i => f (delimit (unary i) ++ x)

-- The state stores a unary countdown, the unchanged context, a reserve and the output.
private def state (c x p a : Bits) : Bits := delimit c ++ (delimit x ++ (delimit p ++ a))

private def step (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let x := firstFrame (afterFrame s)
  let p := firstFrame (afterFrame (afterFrame s))
  let a := afterFrame (afterFrame (afterFrame s))
  let y := f (delimit c.tail ++ x)
  if c.isEmpty then s else
    if decide (y.length ≤ p.length) then state c.tail x (p.drop y.length) (y ++ a) else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (step f) := by
  have hc := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ha := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hy := (polyPack hc hx).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyIte ((polyPair hp hy).comp polyLengthLe)
      (polyPack hc (polyPack hx (polyPack (polyDrop hy hp) (polyAppend hy ha)))) polyId)

private theorem length_step (f : Bits → Bits) (s : Bits) :
    (step f s).length ≤ s.length + 3 := by
  have := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  simp only [step, decide_eq_true_eq]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem step_run (f : Bits → Bits) (x : Bits) (m : ℕ) (n k : ℕ) (p a : Bits)
    (hf : ∀ i < n, (f (delimit (unary i) ++ x)).length ≤ m)
    (hp : n * m ≤ p.length) (hk : n ≤ k) :
    output ((step f)^[k] (state (unary n) x p a)) = collect f n x ++ a := by
  induction n generalizing k p a with
  | zero =>
    rw [iterate_fixed (show step f (state (unary 0) x p a) = state (unary 0) x p a by
      simp [step, state, unary])]
    simp [output, state, collect]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      let y := f (delimit (unary n) ++ x)
      have hy : y.length ≤ m := hf n (by omega)
      rw [Nat.succ_mul] at hp
      have h : y.length ≤ p.length := by omega
      have hs : step f (state (unary (n + 1)) x p a) =
          state (unary n) x (p.drop y.length) (y ++ a) := by
        rw [show unary (n + 1) = false :: unary n from List.replicate_succ]
        simp [step, state, ← show y = f (delimit (unary n) ++ x) from rfl, h]
      rw [iterate_succ_apply, hs, ih _ _ _ (fun i hi => hf i (by omega))
        (by rw [List.length_drop]; omega) (by omega)]
      simp [collect, List.range_succ, y]

private theorem polyCollect {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (fun s => collect f (firstFrame s).length (afterFrame s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let r := Polynomial.X * q.comp (Polynomial.X + 1)
  have hu : IsPolyTime (fun x : Bits => unary x.length) := by
    simpa [unary] using polySize Polynomial.X
  have hinit := polyPack (polyFirstFrame.comp hu)
    (polyPack polyAfterFrame (polyPack (polySize r) (polyConst [])))
  have hi := polyIter (polyStep hf) 3 (length_step f)
  convert (hinit.comp hi).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
    using 2 with s
  symm
  have hs := length_frames s
  refine (step_run f (afterFrame s) (q.eval (s.length + 1)) (firstFrame s).length
    _ (unary (r.eval s.length)) [] ?_ ?_ ?_).trans (List.append_nil _)
  · intro i hi
    apply (hq _).trans
    apply TM2Composition.eval_mono
    simp only [List.length_append, length_delimit, unary, List.length_replicate]
    omega
  · simp only [unary, List.length_replicate, r, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [length_bitEncode_bits, List.length_append, length_delimit, unary,
      List.length_replicate, comp_apply]
    omega

-- Write the length of the input in binary, framed.
private theorem polyFramedLength : IsPolyTime (fun x : Bits => delimit (encodeNat x.length)) := by
  let c := PolynomialEncoding.UnaryNat.component true
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 708 * Polynomial.X + Polynomial.C 304) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_framed x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨false, U, by simpa [c, S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

/-! ### Reading the unary graph format -/

-- Reframe the unary graph as a count followed by a list of pairs of unary words.
private def readBit : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def readGraph := scan readBit (fun _ => [])

private def rawPair (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

private def rawEdges (es : List (ℕ × ℕ)) : Bits := ((es.map rawPair).map delimit).flatten

private theorem readSecond (v : ℕ) (r : Bits) :
    readGraph (some true) (List.replicate v true ++ false :: r) =
      delimit (unary v) ++ readGraph (some false) r := by
  induction v with
  | zero => rfl
  | succ v ih =>
    unfold readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem readPair (u v : ℕ) (r : Bits) :
    readGraph (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (rawPair (u, v)) ++ readGraph (some false) r := by
  induction u with
  | zero => exact congrArg (fun l => true :: false :: l) (readSecond v r)
  | succ u ih =>
    unfold readGraph rawPair unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem read_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph none (encodeE n es) = delimit (unary n) ++ rawEdges es := by
  induction n with
  | zero =>
    suffices h : readGraph (some false) (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
        rawEdges es from congrArg (false :: ·) h
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [readPair, ih]
      rfl
  | succ n ih =>
    unfold encodeE readGraph unary at *
    simp [List.replicate_succ, scan, readBit, delimit, ih]

private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem polyLen : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  have h := (polyAppend polyFramedLength (polyConst [])).comp polyFirstFrame
  simpa only [comp_def, firstFrame_delimit] using h

private theorem polyLoop {f cnt ctx : Bits → Bits} (hf : IsPolyTime f) (hc : IsPolyTime cnt)
    (hx : IsPolyTime ctx) : IsPolyTime (fun s => collect f (cnt s).length (ctx s)) := by
  have h := (polyPack hc hx).comp (polyCollect hf)
  simpa only [comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem frameAt_rep (fs : List Bits) (i : ℕ) :
    frameAt (encodeNat i) ((fs.map delimit).flatten) = fs.getD i [] := by
  simp [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem frameLt_rep (fs : List Bits) (i : ℕ) :
    frameLt (encodeNat i) ((fs.map delimit).flatten) = decide (i < fs.length) := by
  simp [frameLt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private def nuCell (t : Bits) : Bits :=
  if frameLt (encodeNat (firstFrame t).length) (afterFrame t) then [false] else []

-- A unary string whose length is the number of frames.
private def nU (s : Bits) : Bits := collect nuCell s.length s

private theorem polyNU : IsPolyTime nU :=
  polyLoop (polyIte (polyFrameLt (polyFirstFrame.comp polyLen) polyAfterFrame) (polyConst _)
    (polyConst _)) polyId polyId

private theorem flatMap_guard (m N : ℕ) :
    ((List.range m).flatMap fun i => if i < N then [false] else []) =
      List.replicate (min m N) false := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    by_cases hN : m < N
    · simp only [hN, ite_true]
      rw [show min (m + 1) N = min m N + 1 by omega, List.replicate_succ']
    · simp only [hN, ite_false, List.append_nil]
      rw [show min (m + 1) N = min m N by omega]

private abbrev Rule := List ℕ × List ℕ

private def mark (v : ℕ) := 4 * v + 2

private def pick (v c : ℕ) := 4 * v + 3 + c

private def vertexRules (v : ℕ) : List Rule :=
  ([mark v], [0]) :: (List.range 3).map fun c => ([0, pick v c], [mark v])

private def edgeRules (e : ℕ × ℕ) : List Rule :=
  (List.range 3).map fun c => ([pick e.1 c, pick e.2 c], [1])

private def rules (n : ℕ) (es : List (ℕ × ℕ)) : List Rule :=
  ([1], List.range (mark n)) :: ((List.range n).map mark, [1]) ::
    ((List.range n).flatMap vertexRules ++ es.flatMap edgeRules)

private def scheme (n : ℕ) (es : List (ℕ × ℕ)) : ThirdNormalFormTestInstance :=
  (mark n, rules n es)

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem encCons {a : Bits → α} {l : Bits → List α}
    (ha : IsPolyTime (fun s => bitEncode (a s)))
    (hl : IsPolyTime (fun s => bitEncode (l s))) :
    IsPolyTime (fun s => bitEncode (a s :: l s)) :=
  polyPack ha hl

private theorem encPair {a : Bits → α} {b : Bits → β}
    (ha : IsPolyTime (fun s => bitEncode (a s)))
    (hb : IsPolyTime (fun s => bitEncode (b s))) :
    IsPolyTime (fun s => bitEncode (a s, b s)) :=
  polyPack ha hb

private theorem code_append (l r : List α) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  change (((l ++ r).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private theorem encAppend {l r : Bits → List α}
    (hl : IsPolyTime (fun s => bitEncode (l s)))
    (hr : IsPolyTime (fun s => bitEncode (r s))) :
    IsPolyTime (fun s => bitEncode (l s ++ r s)) := by
  simp only [code_append]
  exact polyAppend hl hr

private theorem encLoop (g : ℕ → List α) {f : Bits → Bits} (hf : IsPolyTime f)
    (hg : IsPolyTime (fun t : Bits => bitEncode (g t.length))) :
    IsPolyTime (fun s => bitEncode ((List.range (f s).length).flatMap g)) := by
  have h := polyLoop (polyFirstFrame.comp hg) hf polyId
  convert h using 2 with s
  simp only [collect, comp_apply, firstFrame_delimit, length_unary]
  induction List.range (f s).length with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, code_append, ih, List.flatMap_cons]

private theorem encMap (g : ℕ → ℕ) {f : Bits → Bits} (hf : IsPolyTime f)
    (hg : IsPolyTime (fun t : Bits => bitEncode (g t.length))) :
    IsPolyTime (fun s => bitEncode ((List.range (f s).length).map g)) := by
  convert encLoop (fun i => [g i]) hf (encCons hg (polyConst _)) using 2 with s
  congr 1
  induction List.range (f s).length <;> simp_all

private def four (s : Bits) (k : ℕ) := s ++ s ++ s ++ s ++ unary k

private theorem polyFour (k : ℕ) : IsPolyTime (fun s => four s k) :=
  polyAppend (polyAppend (polyAppend (polyAppend polyId polyId) polyId) polyId) (polyConst _)

private theorem four_length (s : Bits) (k : ℕ) : (four s k).length = 4 * s.length + k := by
  simp only [four, List.length_append, length_unary]
  omega

private theorem encMark : IsPolyTime (fun s : Bits => bitEncode (mark s.length)) := by
  simpa only [comp_def, four_length, mark, BinaryNatEncoding.bitEncode_nat] using
    (polyFour 2).comp polyLen

private theorem encPick (c : ℕ) :
    IsPolyTime (fun s : Bits => bitEncode (pick s.length c)) := by
  simpa only [comp_def, four_length, pick, BinaryNatEncoding.bitEncode_nat, Nat.add_assoc] using
    (polyFour (3 + c)).comp polyLen

private theorem encThree (g : Bits → ℕ → Rule)
    (h : ∀ c, IsPolyTime (fun s => bitEncode (g s c))) :
    IsPolyTime (fun s => bitEncode ((List.range 3).map (g s))) := by
  change IsPolyTime (fun s => bitEncode [g s 0, g s 1, g s 2])
  exact encCons (h 0) (encCons (h 1) (encCons (h 2) (polyConst _)))

private theorem encVertex : IsPolyTime (fun s : Bits => bitEncode (vertexRules s.length)) := by
  unfold vertexRules
  apply encCons
  · exact encPair (encCons encMark (polyConst _)) (polyConst _)
  apply encThree (fun s c => ([0, pick s.length c], [mark s.length]))
  intro c
  exact encPair (encCons (polyConst _) (encCons (encPick c) (polyConst _)))
    (encCons encMark (polyConst _))

private def endpoints (t : Bits) := ((firstFrame t).length, (afterFrame t).length)

private theorem encEdge : IsPolyTime (fun t => bitEncode (edgeRules (endpoints t))) := by
  apply encThree (fun s c => ([pick (firstFrame s).length c, pick (afterFrame s).length c], [1]))
  intro c
  exact encPair (encCons (polyFirstFrame.comp (encPick c))
    (encCons (polyAfterFrame.comp (encPick c)) (polyConst _))) (polyConst _)

private def emitEdges (s : Bits) : Bits :=
  collect (fun t => bitEncode (edgeRules (endpoints
    (frameAt (encodeNat (firstFrame t).length) (afterFrame t))))) (nU s).length s

private theorem polyEdges : IsPolyTime emitEdges :=
  polyLoop ((polyFrameAt (polyFirstFrame.comp polyLen) polyAfterFrame).comp encEdge) polyNU polyId

private theorem emitEdges_eq (es : List (ℕ × ℕ)) :
    emitEdges (rawEdges es) = bitEncode (es.flatMap edgeRules) := by
  have hn (fs : List Bits) : (nU (fs.map delimit).flatten).length = fs.length := by
    simp only [nU, collect, nuCell, firstFrame_delimit, afterFrame_delimit, length_unary,
      frameLt_rep, decide_eq_true_eq, flatMap_guard, List.length_replicate]
    exact Nat.min_eq_right (length_le_length_flatten_delimit fs)
  simp only [emitEdges, rawEdges, hn, collect, firstFrame_delimit, afterFrame_delimit,
    length_unary, frameAt_rep, List.length_map]
  have h (i : ℕ) (hi : i ∈ List.range es.length) :
      endpoints ((es.map rawPair).getD i []) = es[i]'(List.mem_range.mp hi) := by
    have hi' := List.mem_range.mp hi
    simp [List.getD, hi', endpoints, rawPair, length_unary]
  have he : (List.range es.length).map (fun i => endpoints ((es.map rawPair).getD i [])) =
      es := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact h i (List.mem_range.mpr hj)
  have aux (l : List (ℕ × ℕ)) :
      bitEncode (l.flatMap edgeRules) = l.flatMap (fun e => bitEncode (edgeRules e)) := by
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.flatMap_cons, code_append, ih, List.flatMap_cons]
  rw [aux]
  simpa only [List.flatMap_map, Function.comp_def] using congrArg
    (fun l => l.flatMap (fun e => bitEncode (edgeRules e))) he

private def emit (s : Bits) : Bits :=
  let n := (s ++ unary 2).length
  bitEncode ((mark n,
    [([1], List.range (mark n)), ((List.range n).map mark, [1])] ++
      (List.range n).flatMap vertexRules) : ThirdNormalFormTestInstance)

private theorem polyEmit : IsPolyTime emit := by
  have hn := polyAppend polyId (polyConst (unary 2))
  have hr : IsPolyTime (fun s : Bits => bitEncode (List.range (mark s.length))) := by
    simpa only [List.map_id_fun, id_eq, four_length, mark] using encMap id (polyFour 2) polyLen
  unfold emit
  apply encPair
  · exact hn.comp encMark
  apply encAppend
  · apply encCons
    · apply encPair
      · exact polyConst _
      · exact hn.comp hr
    apply encCons
    · apply encPair
      · exact encMap mark hn encMark
      · exact polyConst _
    exact polyConst _
  exact encLoop vertexRules hn encVertex

private def reduction : Bits → Bits :=
  (fun s => emit (firstFrame s) ++ emitEdges (afterFrame s)) ∘ readGraph none

private theorem polyReduction : IsPolyTime reduction :=
  (polyScan readBit (fun _ => []) none).comp
    (polyAppend (polyFirstFrame.comp polyEmit) (polyAfterFrame.comp polyEdges))

private theorem reduction_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    reduction (encodeE n es) = bitEncode (scheme (n + 2) es) := by
  simp only [reduction, comp_apply, read_encodeE, firstFrame_delimit, afterFrame_delimit,
    emitEdges_eq, emit, List.length_append, length_unary]
  have hp (k : ℕ) (l : List Rule) :
      bitEncode (k, l) = delimit (bitEncode k) ++ bitEncode l := rfl
  unfold scheme rules
  rw [hp, hp, List.append_assoc, ← code_append]
  rfl

/-! ### Closed sets of attributes -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

private def Bounded (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ es, e.1 < n ∧ e.2 < n

private theorem valid (hb : Bounded n es) : WellFormed (scheme n es) := by
  simp [WellFormed, scheme, rules, vertexRules, edgeRules, mark, pick]
  unfold Bounded at hb
  grind

private abbrev DB (n : ℕ) (es : List (ℕ × ℕ)) := deps (mark n) (rules n es)

private abbrev Attr (n : ℕ) := Fin (mark n)

private def Has (X : Finset (Attr n)) (i : ℕ) : Prop := ∃ a ∈ X, a.val = i

private theorem has_val {X : Finset (Attr n)} {a : Attr n} : Has X a.val ↔ a ∈ X := by
  constructor
  · rintro ⟨b, hb, he⟩
    exact Fin.ext he ▸ hb
  · exact fun h => ⟨a, h, rfl⟩

private structure ClosedUnder (n : ℕ) (es : List (ℕ × ℕ)) (P : ℕ → Prop) : Prop where
  full : P 1 → ∀ i < mark n, P i
  finish : (∀ v < n, P (mark v)) → P 1
  back : ∀ v < n, P (mark v) → P 0
  step : ∀ v < n, ∀ c < 3, P 0 → P (pick v c) → P (mark v)
  clash : ∀ e ∈ es, ∀ c < 3, P (pick e.1 c) → P (pick e.2 c) → P 1

private theorem closed_iff (P : ℕ → Prop) :
    ClosedUnder n es P ↔
      ∀ r ∈ rules n es, (∀ i ∈ r.1, P i) → ∀ i ∈ r.2, P i := by
  have app (l r : List Rule) (q : Rule → Prop) :
      (∀ a ∈ l ++ r, q a) ↔ (∀ a ∈ l, q a) ∧ ∀ a ∈ r, q a := by
    simp only [List.mem_append]
    grind
  have flat {A : Type} (l : List A) (f : A → List Rule) (q : Rule → Prop) :
      (∀ a ∈ l.flatMap f, q a) ↔ ∀ x ∈ l, ∀ a ∈ f x, q a := by
    simp only [List.mem_flatMap]
    grind
  have mapped {A B : Type} (l : List A) (f : A → B) (q : B → Prop) :
      (∀ a ∈ l.map f, q a) ↔ ∀ x ∈ l, q (f x) := by
    simp only [List.mem_map]
    grind
  have empty : (∀ x ∈ ([] : List ℕ), P x) ↔ True := by simp
  simp only [rules, vertexRules, edgeRules, List.forall_mem_cons, empty,
    and_true, app, flat, mapped, List.mem_range, and_imp]
  constructor
  · intro h
    exact ⟨h.full, h.finish, fun v hv => ⟨h.back v hv, h.step v hv⟩, h.clash⟩
  · rintro ⟨hf, he, hv, hc⟩
    exact ⟨hf, he, fun v h => (hv v h).1, fun v h => (hv v h).2, hc⟩

private theorem mem_attrs {l : List ℕ} {a : Attr n} :
    a ∈ attrs (mark n) l ↔ a.val ∈ l := by simp [attrs]

private theorem closed_closure (hb : Bounded n es) (X : Finset (Attr n)) :
    ClosedUnder n es (Has (attrClosure (DB n es) X)) := by
  apply (closed_iff _).mpr
  intro r hr hl i hi
  let a : Attr n := ⟨i, (valid hb r hr).2 i hi⟩
  refine ⟨a, ?_, rfl⟩
  have hm : (⟨attrs (mark n) r.1, attrs (mark n) r.2⟩ : FD (Attr n)) ∈ DB n es :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
  apply rhs_subset_attrClosure hm _ (mem_attrs.mpr hi : a ∈ attrs (mark n) r.2)
  intro b hb'
  exact has_val.mp (hl _ (mem_attrs.mp hb'))

private theorem sound_closed (hb : Bounded n es) {P : ℕ → Prop} (hp : ClosedUnder n es P)
    {d : FD (Attr n)} (hd : Derives (DB n es) d) :
    (∀ a ∈ d.lhs, P a.val) → ∀ a ∈ d.rhs, P a.val := by
  induction hd with
  | mem h =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    intro hl a ha
    apply (closed_iff P).mp hp r hr _ _ (mem_attrs.mp ha)
    intro i hi
    exact hl ⟨i, (valid hb r hr).1 i hi⟩ (mem_attrs.mpr hi)
  | refl h => exact fun hl a ha => hl a (h ha)
  | augment Z _ ih =>
    intro hl a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact ih (fun b hb' => hl b (Finset.mem_union_left _ hb')) a h
    · exact hl a (Finset.mem_union_right _ h)
  | trans _ _ ih₁ ih₂ => exact fun hl => ih₂ (ih₁ hl)

private theorem super_iff (hb : Bounded n es) (X : Finset (Attr n)) :
    IsSuperkey (DB n es) X ↔
      ∀ P, ClosedUnder n es P → (∀ a ∈ X, P a.val) → P 1 := by
  constructor
  · intro h P hp hx
    exact sound_closed hb hp h hx ⟨1, by unfold mark; omega⟩ (Finset.mem_univ _)
  · intro h
    have hc := closed_closure hb X
    have hz := h _ hc fun _ ha => has_val.mpr (subset_attrClosure _ _ ha)
    apply derives_iff_subset_attrClosure.mpr
    intro a _
    exact has_val.mp (hc.full hz a.val a.isLt)

private theorem prime_of_witness (hb : Bounded n es) (a : Attr n)
    (X : Finset (Attr n)) (hx : IsSuperkey (DB n es) X)
    (P : ℕ → Prop) (hp : ClosedUnder n es P) (hz : ¬ P 1)
    (hs : ∀ b ∈ X, b ≠ a → P b.val) : IsPrime (DB n es) Finset.univ a := by
  obtain ⟨K, hK, hk⟩ := exists_isCandidateKey_subset hx
  refine ⟨K, isSchemeKey_univ_iff.mpr hk, ?_⟩
  by_contra ha
  exact hz ((super_iff hb K).mp hk.1 P hp fun b h => hs b (hK h) fun e => ha (e ▸ h))

-- Attribute 0 enables color choices. Attribute 1 determines the whole scheme.
private def start (n : ℕ) : Attr n := ⟨0, by unfold mark; omega⟩

private def missing (v i : ℕ) : Prop := i = 0 ∨ ∃ w, w ≠ v ∧ i = mark w

private theorem missing_mark (v : ℕ) : ¬ missing v (mark v) := by
  unfold missing mark
  grind

private theorem missing_pick (v w c : ℕ) (hc : c < 3) : ¬ missing v (pick w c) := by
  unfold missing mark pick
  grind

private theorem missing_one (v : ℕ) : ¬ missing v 1 := by
  unfold missing mark
  grind

private theorem missing_closed (v : ℕ) (hv : v < n) : ClosedUnder n es (missing v) where
  full h := (missing_one v h).elim
  finish h := (missing_mark v (h v hv)).elim
  back _ _ _ := Or.inl rfl
  step w _ c hc _ h := (missing_pick v w c hc h).elim
  clash e _ c hc h _ := (missing_pick v e.1 c hc h).elim

private theorem prime_mark (hb : Bounded n es) (a : Attr n) (v : ℕ) (hv : v < n)
    (ha : a.val = mark v) : IsPrime (DB n es) Finset.univ a := by
  let X := attrs (mark n) ((List.range n).map mark)
  apply prime_of_witness hb a X _ (missing v) (missing_closed v hv) (missing_one v)
  · intro b hba hne
    obtain ⟨w, _, hw⟩ := List.mem_map.mp (mem_attrs.mp hba)
    exact Or.inr ⟨w, fun he => hne (Fin.ext (hw.symm.trans (he ▸ ha.symm))), hw.symm⟩
  · apply (super_iff hb X).mpr
    intro P hp hx
    apply hp.finish
    intro w hw
    exact hx ⟨mark w, by unfold mark; omega⟩
      (mem_attrs.mpr (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩))

private def chosen (f : ℕ → Fin 3) (i : ℕ) : Prop := ∃ v, i = pick v (f v).val

private theorem chosen_pick {f : ℕ → Fin 3} {v c : ℕ} (hc : c < 3)
    (h : chosen f (pick v c)) : (f v).val = c := by
  obtain ⟨w, hw⟩ := h
  unfold pick at hw
  have : v = w := by omega
  subst w
  omega

private theorem prime_start (hb : Bounded n es) (hn : 0 < n) (f : ℕ → Fin 3)
    (hf : ColProper f es) : IsPrime (DB n es) Finset.univ (start n) := by
  classical
  let X := insert (start n) (Finset.univ.filter fun a : Attr n => chosen f a.val)
  have hc : ClosedUnder n es (chosen f) := by
    constructor
    · rintro ⟨v, h⟩
      unfold pick at h
      omega
    · intro h
      obtain ⟨v, he⟩ := h 0 hn
      unfold mark pick at he
      omega
    · rintro v _ ⟨w, he⟩
      unfold mark pick at he
      omega
    · rintro v _ c _ ⟨w, he⟩
      unfold pick at he
      omega
    · intro e he c h h₁ h₂
      exact (hf e he (Fin.ext ((chosen_pick h h₁).trans (chosen_pick h h₂).symm))).elim
  have hx : IsSuperkey (DB n es) X := by
    apply (super_iff hb X).mpr
    intro P hp h
    apply hp.finish
    intro v hv
    apply hp.step v hv _ (f v).isLt (h (start n) (Finset.mem_insert_self _ _))
    exact h ⟨pick v (f v).val, by unfold mark pick; omega⟩
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, rfl⟩))
  apply prime_of_witness hb (start n) X hx (chosen f) hc
  · rintro ⟨v, h⟩
    unfold pick at h
    omega
  · intro b h hne
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp h).resolve_left hne)).2

-- Without attribute 1, closure can only add markers and attribute 0.
private theorem normal_of_color (hb : Bounded n es) (hn : 0 < n) (f : ℕ → Fin 3)
    (hf : ColProper f es) : IsThirdNormalForm (mark n) (DB n es) := by
  intro X _ a _ ha hd
  let P := Has (attrClosure (DB n es) X)
  have hp : ClosedUnder n es P := closed_closure hb X
  by_cases hz : P 1
  · left
    apply derives_iff_subset_attrClosure.mpr
    intro b _
    exact has_val.mp (hp.full hz b.val b.isLt)
  right
  let Q := fun i => P i ∧ (Has X i ∨ i = 0 ∨ ∃ v < n, i = mark v)
  have hq : ClosedUnder n es Q := by
    constructor
    · exact fun h => (hz h.1).elim
    · exact fun h => (hz (hp.finish fun v hv => (h v hv).1)).elim
    · exact fun v hv h => ⟨hp.back v hv h.1, Or.inr (Or.inl rfl)⟩
    · exact fun v hv c hc h₀ h => ⟨hp.step v hv c hc h₀.1 h.1, Or.inr (Or.inr ⟨v, hv, rfl⟩)⟩
    · exact fun e he c hc h g => (hz (hp.clash e he c hc h.1 g.1)).elim
  have h := sound_closed hb hq hd (fun b h =>
    ⟨has_val.mpr (subset_attrClosure _ _ h), Or.inl (has_val.mpr h)⟩) a
    (Finset.mem_singleton_self a)
  rcases h.2 with h | h | ⟨v, hv, he⟩
  · exact (ha (has_val.mp h)).elim
  · have he : a = start n := Fin.ext h
    rw [he]
    exact prime_start hb hn f hf
  · exact prime_mark hb a v hv he

private theorem start_of_normal (hb : Bounded n es) (hn : 2 ≤ n)
    (h : IsThirdNormalForm (mark n) (DB n es)) :
    IsPrime (DB n es) Finset.univ (start n) := by
  let b : Attr n := ⟨mark 0, by unfold mark; omega⟩
  have hc := closed_closure hb {b}
  have h0 := hc.back 0 (by omega)
    ⟨b, subset_attrClosure _ _ (Finset.mem_singleton_self _), rfl⟩
  have hd : Derives (DB n es) ⟨{b}, {start n}⟩ :=
    derives_iff_subset_attrClosure.mpr (Finset.singleton_subset_iff.mpr
      ((has_val (a := start n)).mp h0))
  have hn' : start n ∉ ({b} : Finset (Attr n)) := by
    intro hm
    have he : (0 : ℕ) = mark 0 := congrArg Fin.val (Finset.mem_singleton.mp hm)
    exact absurd he (by decide)
  apply (h {b} (Finset.subset_univ _) _ (Finset.mem_univ _) hn' hd).resolve_left
  intro hk
  apply missing_one 1
  apply (super_iff hb {b}).mp hk _ (missing_closed 1 (by omega))
  intro a ha
  obtain rfl := Finset.mem_singleton.mp ha
  exact Or.inr ⟨0, by decide, rfl⟩

-- Deleting 0 from a minimal key leaves a proper closed set. It must contain
-- a choice for each vertex, since otherwise even restoring 0 cannot complete the key.
private theorem color_of_prime (hb : Bounded n es)
    (h : IsPrime (DB n es) Finset.univ (start n)) : ∃ f, ColProper f es := by
  obtain ⟨K, hk, ha⟩ := h
  let X := K.erase (start n)
  let P := Has (attrClosure (DB n es) X)
  have hp : ClosedUnder n es P := closed_closure hb X
  have hX (a : Attr n) (ha' : a ∈ K) (hne : a ≠ start n) : P a.val :=
    has_val.mpr (subset_attrClosure _ X (Finset.mem_erase.mpr ⟨hne, ha'⟩))
  have hz : ¬ P 1 := by
    intro h1
    apply hk.2.2 X (Finset.erase_ssubset ha)
    apply derives_iff_subset_attrClosure.mpr
    intro a _
    exact has_val.mp (hp.full h1 a.val a.isLt)
  have h0 : ¬ P 0 := by
    intro h₀
    apply hz
    apply (super_iff hb K).mp hk.2.1 P hp
    intro a h'
    by_cases he : a = start n
    · subst a
      exact h₀
    exact hX a h' he
  have cov (v : ℕ) : ∃ c : Fin 3, v < n → P (pick v c.val) := by
    by_cases hv : v < n
    · by_contra hmiss
      let Q := fun i => P i ∨ missing v i
      have onlyPick (w c : ℕ) (hc : c < 3) (h : Q (pick w c)) : P (pick w c) :=
        h.resolve_right (missing_pick v w c hc)
      have hq : ClosedUnder n es Q := by
        constructor
        · exact fun h => (hz (h.resolve_right (missing_one v))).elim
        · intro h
          exact (h0 (hp.back v hv ((h v hv).resolve_right (missing_mark v)))).elim
        · exact fun _ _ _ => Or.inr (Or.inl rfl)
        · intro w _ c hc _ h
          by_cases he : w = v
          · subst w
            exact (hmiss ⟨⟨c, hc⟩, fun _ => onlyPick v c hc h⟩).elim
          exact Or.inr (Or.inr ⟨w, he, rfl⟩)
        · intro e he c hc h g
          exact Or.inl (hp.clash e he c hc (onlyPick _ _ hc h) (onlyPick _ _ hc g))
      have h1 : Q 1 := by
        apply (super_iff hb K).mp hk.2.1 Q hq
        intro a h'
        by_cases he : a = start n
        · subst a
          exact Or.inr (Or.inl rfl)
        exact Or.inl (hX a h' he)
      exact hz (h1.resolve_right (missing_one v))
    exact ⟨0, fun h' => (hv h').elim⟩
  choose f hf using cov
  refine ⟨f, ?_⟩
  intro e he heq
  have h₁ := hf e.1 (hb e he).1
  rw [heq] at h₁
  exact hz (hp.clash e he _ (f e.2).isLt h₁ (hf e.2 (hb e he).2))

private theorem reduction_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = thirdNormalFormTestDec (reduction (encodeE n es)) := by
  classical
  have hb' : Bounded (n + 2) es := by
    intro e he
    obtain ⟨hu, hv, _⟩ := hb e he
    omega
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb, reduction_eq]
  simp only [and_iff_right hr, thirdNormalFormTestDec, bitDecode_bitEncode,
    decide_eq_true_eq, valid hb', true_and]
  constructor
  · rintro ⟨f, hf⟩
    exact normal_of_color hb' (by omega) f hf
  · exact fun h => color_of_prime hb' (start_of_normal hb' (by omega) h)


end Helpers

open Cslib.Complexity.Karp

/-- **SAT reduces to THIRD NORMAL FORM TEST.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Jou and Fischer (1982). -/
public theorem satDec_polyManyOneRed_thirdNormalFormTest :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec thirdNormalFormTestDec
    := by
  refine ⟨reduction ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyReduction, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply reduction_correct
    intro e he
    exact (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply reduction_correct
    decide

end MetaMathlibExt.Complexity.NPComplete.ThirdNormalFormTest
