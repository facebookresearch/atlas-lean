/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCostDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Data.List.SplitLengths
import Mathlib.Tactic.Ring

/-!
# SAT reduces to sequencing with a bound on cumulative cost

Apply Karp's SAT-to-CLIQUE map. If the requested size `k` exceeds the vertex count, emit the
empty bit string, which the target rejects. Otherwise add a last, dummy vertex and charge `2kR`
for each vertex, where `R` is the square of the enlarged vertex count. Each ordered pair `(i,j)`
unlocks a refund once both endpoints have run. The refund is `R - 1` if `i` is the dummy or
if `i < j` are real vertices with no edge between them. All other refunds are `R`. This checks
an undirected edge only once and makes the dummy's diagonal entry deficient.

With all available refunds collected, buying the next vertex after `t` vertices costs, in
cumulative terms, `(k² + 2k)R - (t - k)²R` plus the number of deficient refunds. Thus the bound
`(k² + 2k)R` tests precisely the first `k` vertices: all their refunds must be full. The dummy
ensures the next purchase exists even when `k` is the number of real vertices.

The reduction and correctness argument are derived here. To produce the tables in polynomial
time we use `IsPolyTime.iterate` with a padded output buffer, `PolynomialEncoding.FrameLoop`
for framed data, and `UnaryNat.run_raw` for binary indices (compare the framed conversion in
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Karp PolynomialEncoding PolynomialEncoding.StreamScan
open PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyLengthLe polySize polyEncode)

/-! ### Concatenating a polynomial number of computed blocks -/

-- Trimming one bit from a frame and its suffix at the same time implements variable drop.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

public theorem polyDrop {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => (b s).drop (a s).length := by
  have hp : IsPolyTime trim := polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have bound (s : Bits) : (bitEncode (trim s)).length ≤ (bitEncode s).length + 3 := by
    have := length_frames s
    rw [length_bitEncode_bits, length_bitEncode_bits, trim]
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]; omega
  have run (u v : Bits) (t : ℕ) (ht : u.length ≤ t) :
      afterFrame (trim^[t] (delimit u ++ v)) = v.drop u.length := by
    induction u generalizing t v with
    | nil =>
      have h : trim (delimit [] ++ v) = delimit [] ++ v := by simp [trim]
      rw [Function.iterate_fixed h]
      simp
    | cons b u ih =>
      cases t with
      | zero => simp at ht
      | succ t =>
        rw [Function.iterate_succ_apply]
        simp only [trim, firstFrame_delimit, afterFrame_delimit, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.length_cons]
        rw [ih _ t (by simp_all), List.drop_tail]
  convert ((polyPack ha hb).comp (hp.iterate 3 bound)).comp polyAfterFrame using 2 with s
  exact (run _ _ _ (by rw [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

/-- The unary representation of `i` as a string of `i` false bits. -/
public abbrev tally (i : ℕ) := List.replicate i false

/-- A natural-valued function on bit strings is `Unary` if its output as a string of
false bits is computable in polynomial time. -/
@[expose] public def Unary (n : Bits → ℕ) : Prop := IsPolyTime fun s => tally (n s)

/-- If a bit-string map is polynomial-time, its output length is polynomial-time in unary. -/
public theorem unaryLength {f : Bits → Bits} (h : IsPolyTime f) :
    Unary (fun s => (f s).length) := by
  simpa [Unary, tally, Function.comp_def] using h.comp (polySize Polynomial.X)

-- Each step prepends one block, working down from n to zero. Padding is disposable: truncate
-- the old string by the size of the new data, so the step never expands even on malformed input.
private def emitStep (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let i := firstFrame s
  let x := firstFrame (afterFrame s)
  let y := firstFrame (afterFrame (afterFrame s))
  let next := delimit i.tail ++ (delimit x ++ delimit (f x i.tail.length ++ y))
  if i.isEmpty then s else if next.length ≤ s.length then next ++ s.drop next.length else s

private theorem polyEmitStep {f : Bits → ℕ → Bits}
    (h : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (emitStep f) := by
  have hi := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hy := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hf : IsPolyTime (fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length) := by
    simpa [Function.comp_def] using (polyPack hi hx).comp h
  have hn := polyPack hi (polyPack hx ((polyAppend hf hy).comp polyDelimit))
  have hle := (polyPair isPolyTime_id hn).comp polyLengthLe
  convert polyIte (polyFirstFrame.comp polyIsEmpty) isPolyTime_id
    (polyIte hle (polyAppend hn (polyDrop hn isPolyTime_id)) isPolyTime_id) using 2 with s
  simp only [emitStep, Function.comp_apply, id_eq, decide_eq_true_eq]

private def buffer (i : ℕ) (x y pad : Bits) :=
  delimit (tally i) ++ (delimit x ++ (delimit y ++ pad))

private theorem emitRun (f : Bits → ℕ → Bits) (x : Bits) (n : ℕ) (y pad : Bits)
    (space : 2 * ((List.range n).flatMap (f x)).length ≤ pad.length)
    (t : ℕ) (ht : n ≤ t) :
    firstFrame (afterFrame (afterFrame ((emitStep f)^[t] (buffer n x y pad)))) =
      (List.range n).flatMap (f x) ++ y := by
  induction n generalizing t y pad with
  | zero =>
    have h : emitStep f (buffer 0 x y pad) = buffer 0 x y pad := by
      simp [emitStep, buffer, tally]
    rw [Function.iterate_fixed h]
    simp [buffer, tally]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at space
    cases t with
    | zero => omega
    | succ t =>
      let s := buffer (n + 1) x y pad
      let d := delimit (tally n) ++ (delimit x ++ delimit (f x n ++ y))
      have size : 2 * ((List.range n).flatMap (f x)).length + d.length ≤ s.length := by
        simp only [d, s, buffer, tally, List.length_append, length_delimit, List.length_replicate]
        omega
      have step : emitStep f s = buffer n x (f x n ++ y) (s.drop d.length) := by
        have h : d.length ≤ s.length := by omega
        simp only [s, buffer, tally, List.replicate_succ, emitStep, firstFrame_delimit,
          afterFrame_delimit, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          List.length_replicate]
        change (if d.length ≤ s.length then d ++ s.drop d.length else s) = _
        rw [ite_eq_left h]
        simp only [d, s, buffer, tally, List.replicate_succ, List.append_assoc]
      rw [Function.iterate_succ_apply, step, ih _ _ (by rw [List.length_drop]; omega) t (by omega)]
      simp [List.range_succ, List.flatMap_append, List.append_assoc]

-- The index is the length of the initial frame, followed by the original input. If the
-- longest such input has length m and q bounds one output, then m * q(m) bits suffice for
-- the concatenation. Reserve twice that many for its delimited representation.
/-- Suppose `n` is polynomial-time in unary and the map sending each bit string `s` to
`f (afterFrame s) (firstFrame s).length` is polynomial-time. Then concatenating the blocks
`f s i` for `i` from zero up to but excluding `n s`, in order, is polynomial-time. -/
public theorem polyBlocksRange {n : Bits → ℕ} {f : Bits → ℕ → Bits} (hn : Unary n)
    (h : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (n s)).flatMap (f s) := by
  obtain ⟨q, hq⟩ := h.length_bound
  let p := Polynomial.C 2 * Polynomial.X * q
  let pad (s : Bits) := tally (p.eval (delimit (tally (n s)) ++ s).length)
  have hi : IsPolyTime (fun s => buffer (n s) s [] (pad s)) :=
    polyPack hn (polyPack isPolyTime_id (polyPack (polyConst [])
      ((polyPack hn isPolyTime_id).comp (polySize p))))
  have hb (s : Bits) : (bitEncode (emitStep f s)).length ≤ (bitEncode s).length + 0 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold emitStep
    dsimp only
    split
    · omega
    split
    · rw [List.length_append, List.length_drop]; omega
    · omega
  have ho := (hi.comp ((polyEmitStep h).iterate 0 hb)).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  convert ho using 2 with s
  let m := (delimit (tally (n s)) ++ s).length
  have hm : n s ≤ m := by simp [m, length_delimit, tally]; omega
  have hl (j : ℕ) (hj : j ≤ n s) : ((List.range j).flatMap (f s)).length ≤ j * q.eval m := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : (delimit (tally j) ++ s).length ≤ m := by
        simp only [m, length_delimit, tally, List.length_append, List.length_replicate]; omega
      have hfj := (hq (delimit (tally j) ++ s)).trans (TM2Composition.eval_mono q hle)
      simp only [firstFrame_delimit, afterFrame_delimit, tally, List.length_replicate] at hfj
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) hfj
  have hs : 2 * ((List.range (n s)).flatMap (f s)).length ≤ (pad s).length := by
    simp only [pad, tally, List.length_replicate, p, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, mul_assoc]
    exact Nat.mul_le_mul_left _ ((hl _ le_rfl).trans (Nat.mul_le_mul_right _ hm))
  have ht : n s ≤ (bitEncode (buffer (n s) s [] (pad s))).length + 1 := by
    simp only [length_bitEncode_bits, buffer, List.length_append, length_delimit, tally,
      List.length_replicate]; omega
  simpa only [List.append_nil, Function.comp_apply] using (emitRun f s _ [] _ hs _ ht).symm

/-! ### Unary counters and binary output -/

/-- The constant function with value `k` is polynomial-time in unary. -/
public theorem num (k : ℕ) : Unary fun _ => k := polyConst (tally k)

/-- The length of the first frame's payload, as read by `firstFrame`, is polynomial-time
in unary. -/
public theorem indexPoly : Unary fun s => (firstFrame s).length := unaryLength polyFirstFrame

namespace Unary

variable {a b : Bits → ℕ}

/-- If `a` is polynomial-time in unary, so is applying `a` to the suffix after the first
frame of the input. -/
public theorem shift (ha : Unary a) : Unary fun s => a (afterFrame s) :=
  polyAfterFrame.comp ha

/-- The pointwise sum of two functions polynomial-time in unary is polynomial-time in unary. -/
public theorem add (ha : Unary a) (hb : Unary b) : Unary fun s => a s + b s := by
  simpa only [Unary, tally, List.replicate_add] using polyAppend ha hb

/-- If `a` and `b` are polynomial-time in unary, so is their pointwise difference truncated
at zero. -/
public theorem sub (ha : Unary a) (hb : Unary b) : Unary fun s => a s - b s := by
  simpa only [Unary, tally, List.length_replicate, List.drop_replicate] using polyDrop hb ha

/-- The pointwise product of two functions polynomial-time in unary is polynomial-time in unary. -/
public theorem mul (ha : Unary a) (hb : Unary b) : Unary fun s => a s * b s := by
  have h := polyBlocksRange (f := fun s _ => tally (b s)) ha hb.shift
  simpa [Unary, tally, List.flatMap_def, List.map_const', List.flatten_replicate_replicate] using h

private theorem le (ha : Unary a) (hb : Unary b) : IsPolyTime fun s => decide (a s ≤ b s) := by
  simpa only [Function.comp_def, tally, List.length_replicate] using
    (polyPair hb ha).comp polyLengthLe

/-- If `a` and `b` are polynomial-time in unary, testing `a s < b s` is polynomial-time. -/
public theorem lt (ha : Unary a) (hb : Unary b) : IsPolyTime fun s => decide (a s < b s) :=
  (ha.add (num 1)).le hb

/-- If `a` and `b` are polynomial-time in unary, testing `a s = b s` is polynomial-time. -/
public theorem eq (ha : Unary a) (hb : Unary b) : IsPolyTime fun s => decide (a s = b s) := by
  convert (ha.le hb).combine Bool.and (hb.le ha) using 2 with s
  simp [le_antisymm_iff]

private theorem binary (ha : Unary a) : IsPolyTime fun s => bitEncode (a s) := by
  have hp : IsPolyTime (fun x : Bits => encodeNat x.length) := by
    apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
      (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
      (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    let init := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) EmitSS.K.A
      (x.map fun _ => EmitSS.U)
    obtain ⟨w, S, run, output, _⟩ := UnaryNat.run_raw x.length [] false init
      (by simp [init, TM2Program.cnt]) (by simp [init]) (by simp [init]) (by simp [init])
      (by simp [init])
    refine ⟨w, S, ?_, ?_⟩
    · simpa [UnaryNat.component, init] using run
    · change S .O = List.map id _
      simpa using output
  simpa only [Function.comp_def, tally, List.length_replicate, BinaryNatEncoding.bitEncode_nat]
    using IsPolyTime.comp ha hp

private theorem pair (ha : Unary a) (hb : Unary b) : IsPolyTime fun s => bitEncode (a s, b s) :=
  polyPack ha.binary hb.binary

end Unary

/-! ### Reading Karp's pair bits -/

/-- The mask on Karp's ordered list of increasing pairs below `n` that marks exactly `(i,j)`.
If `i < j < n` fails, every bit is false. -/
@[expose] public def flags (n i j : ℕ) : Bits :=
  (pairs n).map fun p => decide (i = p.1) && decide (j = p.2)

/-- Test that `i < n`, that `bits` has one bit per increasing pair below `n`, and that
every position marked by `flags n i j` has a true bit. -/
@[expose] public def full (n : ℕ) (bits : Bits) (i j : ℕ) : Bool :=
  decide (i < n) && all2 (fun _ u v => !u.headD false || v.headD false) []
    (bitEncode (flags n i j)) (bitEncode bits)

/-- Given one bit per increasing pair below `n`, `full` holds exactly when `i < n` and,
if `i < j < n`, the adjacency bit of `(i,j)` is set. -/
public theorem full_iff {n : ℕ} {bits : Bits} (h : bits.length = (pairs n).length) (i j : ℕ) :
    full n bits i j = true ↔ i < n ∧ (i < j → j < n → adjBits n bits i j = true) := by
  let P (p : ℕ × ℕ) (b : Bool) := !(decide (i = p.1) && decide (j = p.2)) || b
  have e : full n bits i j = (decide (i < n) &&
      ((pairs n).zip bits).all fun z => P z.1 z.2) := by
    unfold full
    change (_ && all2 _ [] (((flags n i j).map bitEncode).map delimit).flatten
      ((bits.map bitEncode).map delimit).flatten) = _
    rw [all2_frames, flags, List.length_map, List.length_map, List.length_map, h, List.zip_map,
      List.zip_map_left, List.all_map, List.all_map, decide_eq_true (rfl : (pairs n).length = _),
      Bool.true_and]
    rfl
  rw [e, Bool.and_eq_true, decide_eq_true_eq, KGVerify.all_zip_pairs h P]
  simp [P]
  grind

private theorem polyFlags {n i j : Bits → ℕ} (hn : Unary n) (hi : Unary i) (hj : Unary j) :
    IsPolyTime fun s => flags (n s) (i s) (j s) := by
  have row (i j a : ℕ) (l : List ℕ) :
      ((l.filter (a < ·)).map (a, ·)).map (fun p => decide (i = p.1) && decide (j = p.2)) =
        l.flatMap fun b => if a < b then [decide (i = a) && decide (j = b)] else [] := by
    induction l with
    | nil => rfl
    | cons b l ih => by_cases hab : a < b <;> simp [hab, ih] at *
  have rev (k : ℕ) : (List.range k).reverse = (List.range k).map (fun t => k - 1 - t) := by
    rw [List.range_eq_range', List.reverse_range', Nat.zero_add, ← List.range_eq_range']
  simp only [flags, pairs, List.map_flatMap, row, rev, List.flatMap_map]
  apply polyBlocksRange hn
  apply polyBlocksRange hn.shift
  have hb := ((hn.shift.shift.sub (num 1)).sub indexPoly)
  have mark := (hi.shift.shift.eq indexPoly.shift).combine Bool.and (hj.shift.shift.eq hb)
  convert polyIte (indexPoly.shift.lt hb) (mark.comp isPolyTime_singleton) (polyConst [])
    using 2 with s
  simp only [Function.comp_apply, decide_eq_true_eq]

/-- If `n`, `i` and `j` are polynomial-time in unary and `b` is a polynomial-time bit-string
map, applying `full` to their outputs is polynomial-time. -/
public theorem polyFull {n i j : Bits → ℕ} {b : Bits → Bits} (hn : Unary n) (hb : IsPolyTime b)
    (hi : Unary i) (hj : Unary j) : IsPolyTime fun s => full (n s) (b s) (i s) (j s) := by
  refine (hi.lt hn).combine Bool.and (polyAll2 (P := fun _ u v => !u.headD false || v.headD false)
    ?_ (polyConst []) ((polyFlags hn hi hj).comp polyEncode) (hb.comp polyEncode))
  exact (polyNotB (polyHead (polyAfterFrame.comp polyFirstFrame))).combine Bool.or
    (polyHead (polyAfterFrame.comp polyAfterFrame))

/-! ### The instance and its encoding -/

private abbrev Instance := SequencingToMinimizeMaximumCumulativeCostInstance

private def scale (n : ℕ) := (n + 1) * (n + 1)

private def rows (n : ℕ) (b : Bits) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 1)).map fun j => (if full n b i j then 0 else 1, scale n)

private def arcs (n i j : ℕ) : List (ℕ × ℕ) :=
  let r := n + 1 + (j + (n + 1) * i)
  [(i, r), (j, r)]

private def target (k n : ℕ) (b : Bits) : Instance :=
  (List.replicate (n + 1) (2 * k * scale n, 0) ++ (List.range (n + 1)).flatMap (rows n b),
    (List.range (n + 1)).flatMap fun i => (List.range (n + 1)).flatMap (arcs n i),
    (k + 2) * k * scale n, 0)

private theorem polyTable {n : Bits → ℕ} {f : Bits → ℕ → List (ℕ × ℕ)} (hn : Unary n)
    (hp : IsPolyTime fun s => bitEncode (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun s => bitEncode ((List.range (n s)).flatMap (f s)) := by
  convert polyBlocksRange (f := fun s i => bitEncode (f s i)) hn hp using 2 with s
  change (((List.range _).flatMap _ |>.map bitEncode).map delimit).flatten = _
  rw [List.map_map, ← List.flatMap_def, List.flatMap_assoc]
  change _ = (List.range (n s)).flatMap fun i => (((f s i).map bitEncode).map delimit).flatten
  simp only [List.flatMap_def, List.map_map]

private theorem polyRows {n i : Bits → ℕ} {b : Bits → Bits} (hn : Unary n) (hb : IsPolyTime b)
    (hi : Unary i) : IsPolyTime fun s => bitEncode (rows (n s) (b s) (i s)) := by
  have hm := hn.add (num 1)
  simp only [rows, List.map_eq_flatMap]
  apply polyTable hm
  have h := polyFull hn.shift (polyAfterFrame.comp hb) hi.shift indexPoly
  have hc : Unary fun s => if full (n (afterFrame s)) (b (afterFrame s)) (i (afterFrame s))
      (firstFrame s).length then 0 else 1 := by
    simpa only [Unary, apply_ite tally, Function.comp_apply] using
      polyIte h (polyConst (tally 0)) (polyConst (tally 1))
  exact polyPack (hc.pair (hm.shift.mul hm.shift)) (polyConst [])

private theorem polyTarget {k n : Bits → ℕ} {b : Bits → Bits} (hk : Unary k) (hn : Unary n)
    (hb : IsPolyTime b) : IsPolyTime fun s => bitEncode (target (k s) (n s) (b s)) := by
  have hm := hn.add (num 1)
  have hr := hm.mul hm
  have hv := (((num 2).mul hk).mul hr).pair (num 0)
  have hverts := polyBlocksRange (f := fun s _ => delimit (bitEncode (2 * k s * scale (n s), 0)))
    hm (polyAfterFrame.comp (hv.comp polyDelimit))
  have hrows := polyTable (f := fun s => rows (n s) (b s)) hm
    (polyRows hn.shift (polyAfterFrame.comp hb) indexPoly)
  have costs : IsPolyTime fun s => bitEncode (target (k s) (n s) (b s)).1 := by
    convert polyAppend hverts hrows using 2 with s
    change ((((target _ _ _).1.map bitEncode).map delimit).flatten) = _
    simp only [target, List.map_append, List.flatten_append, List.map_replicate, List.flatMap_def,
      List.map_const', List.length_range]
    rfl
  have edges : IsPolyTime fun s => bitEncode (target (k s) (n s) (b s)).2.1 := by
    unfold target
    apply polyTable hm
    apply polyTable hm.shift
    have hrank := hm.shift.shift.add (indexPoly.add (hm.shift.shift.mul indexPoly.shift))
    exact polyPack (indexPoly.shift.pair hrank) (polyPack (indexPoly.pair hrank) (polyConst []))
  exact polyPack costs (polyPack edges ((((hk.add (num 2)).mul hk).mul hr).pair (num 0)))

/-- Double each bit of the initial run of true bits, leaving the first false bit and the
remaining suffix unchanged. An all-true input has all its bits doubled. -/
@[expose] public def splitUnary := scan (fun (q b : Bool) =>
  (q && b, if q && b then [true, true] else [b])) (fun _ => []) true

/-- On `n` true bits followed by a false bit and a suffix `x`, `splitUnary` frames the
`n` true bits with `delimit` and appends `x`. -/
public theorem splitUnary_eq (n : ℕ) (x : Bits) :
    splitUnary (List.replicate n true ++ false :: x) = delimit (List.replicate n true) ++ x := by
  unfold splitUnary
  induction n with
  | zero =>
    induction x with
    | nil => rfl
    | cons a x ih => simpa [scan, delimit] using ih
  | succ n ih => simpa [List.replicate_succ, delimit, scan] using ih

private def convertGraph (s : Bits) : Bits :=
  let k := (firstFrame (splitUnary s)).length
  let r := splitUnary (afterFrame (splitUnary s))
  let n := (firstFrame r).length
  if k ≤ n then bitEncode (target k n (afterFrame r)) else []

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hs : IsPolyTime splitUnary := polyScan _ _ _
  have hk := unaryLength (hs.comp polyFirstFrame)
  have hr := (hs.comp polyAfterFrame).comp hs
  have hn := unaryLength (hr.comp polyFirstFrame)
  convert polyIte (hk.le hn) (polyTarget hk hn (hr.comp polyAfterFrame)) (polyConst [])
    using 2 with s
  simp only [convertGraph, Function.comp_apply, decide_eq_true_eq]

/-! ### Indexing the tasks by their roles -/

open Finset

private abbrev V (n : ℕ) := Fin (n + 1)
private abbrev Job (n : ℕ) := V n ⊕ V n × V n

variable {k n : ℕ} {b : Bits}

private theorem count (k n : ℕ) (b : Bits) :
    (target k n b).1.length = n + 1 + (n + 1) * (n + 1) := by
  simp only [target, List.length_append, List.length_replicate]
  rw [List.length_flatMap_range _ (n + 1) _ (by simp [rows])]

private def job (k n : ℕ) (b : Bits) : Job n ≃ Task (target k n b) :=
  ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (count k n b).symm)

private theorem prec_iff (x y : Task (target k n b)) :
    Prec (target k n b) x y ↔ ∃ u v : V n,
      (x = job k n b (.inl u) ∨ x = job k n b (.inl v)) ∧ y = job k n b (.inr (u, v)) := by
  simp only [Prec, target, List.mem_flatMap, List.mem_range, arcs, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, ?_⟩
    rcases h with h | h
    · exact ⟨Or.inl (Fin.ext h.1), Fin.ext h.2⟩
    · exact ⟨Or.inr (Fin.ext h.1), Fin.ext h.2⟩
  · rintro ⟨u, v, h, rfl⟩
    refine ⟨u.val, u.isLt, v.val, v.isLt, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

private theorem valid (k n : ℕ) (b : Bits) : WellFormed (target k n b) := by
  constructor
  · intro p hp
    simp only [target, List.mem_flatMap, List.mem_range, arcs, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    obtain ⟨i, hi, j, hj, hp⟩ := hp
    have h := (job k n b (.inr (⟨i, hi⟩, ⟨j, hj⟩))).isLt
    change n + 1 + (j + (n + 1) * i) < (target k n b).1.length at h
    rcases hp with rfl | rfl <;> exact ⟨by omega, h⟩
  · have disj (x y z : Task (target k n b)) (h : Prec (target k n b) x y)
        (g : Prec (target k n b) y z) : False := by
      obtain ⟨u, v, _, rfl⟩ := (prec_iff _ _).mp h
      obtain ⟨a, c, e, _⟩ := (prec_iff _ _).mp g
      rcases e with e | e <;> cases (job k n b).injective e
    exact { irrefl := fun x h => disj x x x h h
            trans := fun x y z h g => (disj x y z h g).elim }

private def loss (b : Bits) (p : V n × V n) : ℤ :=
  if full n b p.1.val p.2.val then 0 else 1

private theorem vertexCost (u : V n) :
    cost (target k n b) (job k n b (.inl u)) = (2 * k * (scale n : ℤ)) := by
  have e : (target k n b).1.get (job k n b (.inl u)) = (2 * k * scale n, 0) := by
    rw [List.get_eq_getElem]
    exact (List.getElem_append_left (show u.val <
      (List.replicate (n + 1) (2 * k * scale n, 0)).length by simpa using u.isLt)).trans
        (List.getElem_replicate _)
  rw [cost, e]
  simp

private theorem pairCost (p : V n × V n) :
    cost (target k n b) (job k n b (.inr p)) = loss b p - scale n := by
  let a := (List.range (n + 1)).flatMap (rows n b)
  have er : (a.extract (p.1.val * (n + 1)) (p.1.val * (n + 1) + (n + 1))) = rows n b p.1 :=
    List.extract_flatMap_range _ _ _ (by simp [rows]) p.1.isLt
  have hj : p.2.val < (rows n b p.1).length := by simpa [rows] using p.2.isLt
  have h := congrArg (fun l => l[p.2.val]?) er
  rw [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop,
    List.getElem?_eq_getElem hj] at h
  have hj' : p.2.val < p.1.val * (n + 1) + (n + 1) - p.1.val * (n + 1) := by
    simpa using p.2.isLt
  have e : (target k n b).1.get (job k n b (.inr p)) = (rows n b p.1)[p.2.val] := by
    apply Option.some.inj
    rw [List.get_eq_getElem, ← List.getElem?_eq_getElem]
    change (List.replicate (n + 1) (2 * k * scale n, 0) ++ a)[n + 1 +
      (p.2.val + (n + 1) * p.1.val)]? = _
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
      Nat.mul_comm, Nat.add_comm]
    simpa only [hj', ↓reduceIte] using h
  simp only [cost, e, rows, List.getElem_map, List.getElem_range, loss]
  split <;> simp

private def bill (k : ℕ) (b : Bits) (U : Finset (V n)) (P : Finset (V n × V n)) : ℤ :=
  U.card * (2 * k * (scale n : ℤ)) + ∑ p ∈ P, (loss b p - scale n)

private def paid (k : ℕ) (b : Bits) (σ : Job n → ℕ) (t : ℕ) : ℤ :=
  bill k b (univ.filter fun u => σ (.inl u) ≤ t) (univ.filter fun p => σ (.inr p) ≤ t)

private def budget (k n : ℕ) : ℤ := ((k : ℤ) + 2) * k * scale n

private theorem prefixCost (σ : Task (target k n b) → ℕ) (t : ℕ) :
    (∑ x : Task (target k n b) with σ x ≤ t, cost (target k n b) x) =
      paid k b (σ ∘ job k n b) t := by
  rw [sum_filter, ← (job k n b).sum_comp, Fintype.sum_sum_type]
  simp only [vertexCost, pairCost, paid, bill, Function.comp_apply, ← sum_filter, sum_const,
    nsmul_eq_mul]

private def Legal (σ : Job n → ℕ) : Prop :=
  Function.Injective σ ∧ ∀ u v : V n,
    σ (.inl u) < σ (.inr (u, v)) ∧ σ (.inl v) < σ (.inr (u, v))

private theorem feasible_iff :
    SequencingToMinimizeMaximumCumulativeCostFeasible (target k n b) ↔
      ∃ σ : Job n → ℕ, Legal σ ∧ ∀ x, paid k b σ (σ x) ≤ budget k n := by
  have hb : bound (target k n b) = budget k n := by simp [bound, target, budget]
  constructor
  · rintro ⟨σ, hσ, hp, hc⟩
    refine ⟨σ ∘ job k n b, ⟨hσ.comp (job k n b).injective, fun u v => ?_⟩, fun x => ?_⟩
    · exact ⟨hp _ _ ((prec_iff _ _).2 ⟨u, v, Or.inl rfl, rfl⟩),
        hp _ _ ((prec_iff _ _).2 ⟨u, v, Or.inr rfl, rfl⟩)⟩
    · rw [← prefixCost, ← hb]
      exact hc _
  · rintro ⟨σ, ⟨hσ, hp⟩, hc⟩
    refine ⟨σ ∘ (job k n b).symm, hσ.comp (job k n b).symm.injective, ?_, ?_⟩
    · intro x y h
      obtain ⟨u, v, e, rfl⟩ := (prec_iff _ _).mp h
      rcases e with rfl | rfl
      · simpa using (hp u v).1
      · simpa using (hp u v).2
    · intro t
      rw [prefixCost, hb]
      simpa [Function.comp_def] using hc ((job k n b).symm t)

/-! ### The cost of the next vertex -/

private def Good (b : Bits) (A : Finset (V n)) :=
  ∀ i ∈ A, ∀ j ∈ A, full n b i j = true

private theorem refundMono (U : Finset (V n)) {P Q : Finset (V n × V n)} (h : P ⊆ Q) :
    bill k b U Q ≤ bill k b U P := by
  apply add_le_add_right
  apply sum_le_sum_of_subset_of_nonpos h
  intro p _ _
  have hr : 0 < scale n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold loss
  split <;> omega

-- The missing refunds are bounded by the square of the vertex count. Except at the peak
-- the available slack covers all of them; at the peak not a single one may be missing.
private theorem peak (A : Finset (V n)) (x : V n) (hx : x ∉ A) :
    bill k b (insert x A) (A ×ˢ A) ≤ budget k n ↔ (A.card = k → Good b A) := by
  let d := ∑ p ∈ A ×ˢ A, loss b p
  have eq : bill k b (insert x A) (A ×ˢ A) =
      budget k n + d - (A.card - (k : ℤ)) ^ 2 * scale n := by
    rw [bill, card_insert_of_notMem hx, sum_sub_distrib, sum_const, card_product,
      nsmul_eq_mul, budget]
    dsimp only [d]
    push_cast
    ring
  rw [eq]
  have hn (p : V n × V n) : 0 ≤ loss b p := by unfold loss; split <;> decide
  by_cases h : A.card = k
  · have hd : 0 ≤ d := sum_nonneg fun p _ => hn p
    have hz : d = 0 ↔ Good b A := by
      dsimp only [d]
      rw [sum_eq_zero_iff_of_nonneg fun p _ => hn p]
      constructor
      · intro h i hi j hj
        simpa [loss] using h (i, j) (mem_product.mpr ⟨hi, hj⟩)
      · rintro h ⟨i, j⟩ hm
        obtain ⟨hi, hj⟩ := mem_product.mp hm
        simp [loss, h i hi j hj]
    simp only [h, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, sub_zero, true_implies]
    rw [← hz]
    omega
  · have hd : d ≤ scale n := by
      have hl := sum_le_card_nsmul (A ×ˢ A) (loss b) 1 (fun p _ => by
        unfold loss; split <;> decide)
      have hc : A.card ≤ n + 1 := by simpa [V] using A.card_le_univ
      apply hl.trans
      simp only [card_product, nsmul_eq_mul, mul_one, scale]
      exact_mod_cast Nat.mul_le_mul hc hc
    have hs : (1 : ℤ) ≤ (A.card - (k : ℤ)) ^ 2 := by
      have hpos := sq_pos_iff.mpr (show A.card - (k : ℤ) ≠ 0 by omega)
      omega
    have hslack := mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg (scale n))
    rw [one_mul] at hslack
    exact iff_of_true (by omega) (fun he => (h he).elim)

private def earlier (r : V n → ℕ) (x : V n) := univ.filter fun y => r y < r x

private theorem atRank (r : V n → ℕ) (hr : Function.Injective r) (hk : k ≤ n) :
    ∃ x, (earlier r x).card = k := by
  have boundRank (x : V n) : (earlier r x).card < n + 1 := by
    have h : earlier r x ⊂ univ := filter_ssubset.mpr ⟨x, mem_univ _, lt_irrefl _⟩
    simpa [V] using card_lt_card h
  let rank (x : V n) : V n := ⟨_, boundRank x⟩
  have lt {x y : V n} (hxy : r x < r y) : rank x < rank y := by
    change (earlier r x).card < (earlier r y).card
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hz).2).trans hxy⟩, ?_⟩
    intro h
    have := h (show x ∈ earlier r y by simp [earlier, hxy])
    simp [earlier] at this
  have hinj : Function.Injective rank := by
    intro x y h
    exact hr (le_antisymm (not_lt.mp fun g => (lt g).ne h.symm) (not_lt.mp fun g => (lt g).ne h))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj ⟨k, by omega⟩
  exact ⟨x, congrArg Fin.val hx⟩

private theorem necessary {σ : Job n → ℕ} (h : Legal σ) (hk : k ≤ n)
    (hc : ∀ t, paid k b σ (σ t) ≤ budget k n) :
    ∃ A : Finset (V n), A.card = k ∧ Good b A := by
  let r (x : V n) := σ (.inl x)
  have hr : Function.Injective r := fun _ _ e => Sum.inl.inj (h.1 e)
  obtain ⟨x, hx⟩ := atRank r hr hk
  let A := earlier r x
  refine ⟨A, hx, (peak A x (by simp [A, earlier])).mp ?_ hx⟩
  have hv : (univ.filter fun u => σ (.inl u) ≤ σ (.inl x)) = insert x A := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, A, earlier, r]
    exact le_iff_eq_or_lt.trans (or_congr_left hr.eq_iff)
  have hp : (univ.filter fun p : V n × V n => σ (.inr p) ≤ σ (.inl x)) ⊆ A ×ˢ A := by
    rintro ⟨i, j⟩ hm
    have hm' := (mem_filter.mp hm).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (h.2 i j).1.trans_le hm'⟩,
      mem_filter.mpr ⟨mem_univ _, (h.2 i j).2.trans_le hm'⟩⟩
  have ht := hc (.inl x)
  rw [paid, hv] at ht
  exact (refundMono _ hp).trans ht

/-! ### Collect every available refund before buying the next vertex -/

private def batch (r : V n → ℕ) : Job n → ℕ
  | .inl x => r x
  | .inr p => max (r p.1) (r p.2)

private def slot : Job n → ℕ
  | .inl _ => 0
  | .inr p => (finProdFinEquiv p).val + 1

private def clock (r : V n → ℕ) (t : Job n) := slot t + (scale n + 1) * batch r t

private theorem clock_lt {r : V n → ℕ} {s t : Job n} (h : batch r s < batch r t) :
    clock r s < clock r t := by
  have hs : slot s ≤ scale n := by
    cases s with
    | inl => exact Nat.zero_le _
    | inr p => exact (finProdFinEquiv p).isLt
  have hm := Nat.mul_le_mul_left (scale n + 1) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hm
  unfold clock
  omega

private theorem legalClock {r : V n → ℕ} (hr : Function.Injective r) : Legal (clock r) := by
  constructor
  · intro s t he
    have eq : batch r s = batch r t := le_antisymm
      (not_lt.mp fun h => (clock_lt h).ne he.symm) (not_lt.mp fun h => (clock_lt h).ne he)
    rw [clock, clock, eq] at he
    have es := Nat.add_right_cancel he
    cases s <;> cases t <;> simp only [slot, batch] at es eq
    · exact congrArg Sum.inl (hr eq)
    · omega
    · omega
    · exact congrArg Sum.inr (finProdFinEquiv.injective (Fin.ext (Nat.succ.inj es)))
  · intro u v
    have h1 := Nat.mul_le_mul_left (scale n + 1) (le_max_left (r u) (r v))
    have h2 := Nat.mul_le_mul_left (scale n + 1) (le_max_right (r u) (r v))
    simp only [clock, batch, slot]
    omega

private theorem sufficient (A : Finset (V n)) (ha : A.card = k) (hg : Good b A) :
    SequencingToMinimizeMaximumCumulativeCostFeasible (target k n b) := by
  let r (x : V n) := if x ∈ A then x.val else n + 1 + x.val
  have hr : Function.Injective r := by
    intro x y h
    apply Fin.ext
    unfold r at h
    split at h <;> split at h <;> omega
  refine feasible_iff.mpr ⟨clock r, legalClock hr, fun t => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, batch r t = r x := by
    cases t with
    | inl x => exact ⟨x, rfl⟩
    | inr p =>
      rcases le_total (r p.1) (r p.2) with h | h
      · exact ⟨p.2, max_eq_right h⟩
      · exact ⟨p.1, max_eq_left h⟩
  let S := earlier r x
  have hv : (univ.filter fun u => clock r (.inl u) ≤ clock r t) = insert x S := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, S, earlier]
    constructor
    · intro hu
      have h : r u ≤ r x := by
        by_contra! g
        exact hu.not_gt (clock_lt (show batch r t < batch r (.inl u) by rw [hx]; exact g))
      exact (le_iff_eq_or_lt.mp h).imp_left (fun he => hr he)
    · rintro (rfl | hu)
      · rw [clock, clock, hx]
        exact Nat.add_le_add_right (Nat.zero_le _) _
      · exact (clock_lt (show batch r (.inl u) < batch r t by rw [hx]; exact hu)).le
  have hp : S ×ˢ S ⊆ univ.filter (fun p => clock r (.inr p) ≤ clock r t) := by
    rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    refine mem_filter.mpr ⟨mem_univ _, (clock_lt ?_).le⟩
    rw [hx]
    exact max_lt (mem_filter.mp hu).2 (mem_filter.mp hv).2
  rw [paid, hv]
  apply (refundMono _ hp).trans
  apply (peak S x (by simp [S, earlier])).mpr
  intro hs
  have sub : S ⊆ A := by
    intro u hu
    by_contra h
    have hux : r u < r x := (mem_filter.mp hu).2
    have hsub : A ⊆ S := by
      intro v hv
      apply mem_filter.mpr
      refine ⟨mem_univ _, lt_trans ?_ hux⟩
      simp [r, hv, h]
      omega
    exact h ((eq_of_subset_of_card_le hsub (by omega)).symm ▸ hu)
  rwa [eq_of_subset_of_card_le sub (by omega)]

/-! ### Returning to CLIQUE and SAT -/

private theorem clique_iff (hb : b.length = (pairs n).length) (hk : k ≤ n) :
    (∃ A, (toGraph n b).IsNClique k A) ↔
      SequencingToMinimizeMaximumCumulativeCostFeasible (target k n b) := by
  constructor
  · rintro ⟨A, hc, ha⟩
    apply sufficient (A.map Fin.castSuccEmb) (by rwa [card_map])
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
    apply (full_iff hb _ _).mpr
    exact ⟨i.isLt, fun hij _ => (hc hi hj (ne_of_lt (show i < j from hij))).2⟩
  · intro hf
    obtain ⟨σ, hs, hcost⟩ := feasible_iff.mp hf
    obtain ⟨A, ha, hg⟩ := necessary hs hk hcost
    let f : A ↪ Fin n := {
      toFun := fun x => ⟨x.val.val, ((full_iff hb _ _).mp (hg _ x.property _ x.property)).1⟩
      inj' := fun _ _ h => Subtype.ext (Fin.ext (congrArg (Fin.val (n := n)) h)) }
    refine ⟨A.attach.map f, ?_, by rw [card_map, card_attach, ha]⟩
    intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := mem_map.mp hv
    have edge (a c : A) (hlt : f a < f c) : adjBits n b (f a) (f c) = true :=
      ((full_iff hb _ _).mp (hg _ a.property _ c.property)).2 hlt (f c).isLt
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact edge i j h
    · rw [adjBits_comm]
      exact edge j i h

private theorem correct (k n : ℕ) (b : Bits) (hb : b.length = (pairs n).length) :
    cliqueDec (encodeKG k n b) =
      sequencingToMinimizeMaximumCumulativeCostDec (convertGraph (encodeKG k n b)) := by
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [convertGraph, encodeKG, splitUnary_eq, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate]
  split
  · rename_i hk
    rw [clique_iff hb hk]
    simp [sequencingToMinimizeMaximumCumulativeCostDec, bitDecode_bitEncode, valid]
  · rename_i hk
    change _ ↔ false = true
    refine ⟨fun ⟨A, hA⟩ => ?_, by simp⟩
    exact (hk (by simpa [hA.card_eq] using A.card_le_univ)).elim

/-- **SAT reduces to SEQUENCING TO MINIMIZE MAXIMUM CUMULATIVE COST.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS7] (Abdel-Wahab 1976);
Abdel-Wahab and Kameda (1978). -/
public theorem satDec_polyManyOneRed_sequencingToMinimizeMaximumCumulativeCost :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sequencingToMinimizeMaximumCumulativeCostDec := by
  refine ⟨convertGraph ∘ reduceClique, isPolyTime_reduceClique.comp polyConvertGraph, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact correct 1 0 [] rfl
  | some φ => exact correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeMaximumCumulativeCost
