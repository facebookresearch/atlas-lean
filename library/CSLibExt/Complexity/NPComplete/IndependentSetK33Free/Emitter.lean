/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Grid
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Emitting the grid in polynomial time

Two unary length fields bound the two nested ranges even on malformed inputs.
Each cell reads two bits, translates a list of local edges and adds up to four
edges across the seams. The product and list encoders supply all delimiters.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity PolynomialEncoding StreamScan FrameLoop
open TriangleFreeIndependentSet

variable {α : Type} [BitstringEncoding α]

private theorem rawAddr {n i j x : α → ℕ} (hn : PolyRaw n) (hi : PolyRaw i)
    (hj : PolyRaw j) (hx : PolyRaw x) : PolyRaw (fun a => addr (n a) (i a) (j a) (x a)) :=
  (((hi.natMul hn).natAdd hj).natMul (.const 311)).natAdd hx

private theorem rawLinks {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => links (x a) (y a)) :=
  (hx.pair (hy.comp .succ)).cons (((hx.comp .succ).pair hy).singleton)

private theorem rawChunk {m n i j : α → ℕ} {bits : α → List Bool} (hm : PolyRaw m)
    (hn : PolyRaw n) (hb : PolyRaw bits) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => chunk (m a) (n a) (bits a) (i a) (j a)) := by
  have lookup : PolyRaw (fun p : List Bool × ℕ => p.1.getD p.2 false) := by
    refine (PolyRaw.dropTakeOne.comp (PolyRaw.of_bits (polyHead polyId))).congr ?_
    rintro ⟨w, k⟩
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getD_eq_getElem?_getD]
  have row := hi.natMul ((PolyRaw.const 2).natMul hn)
  have col := (PolyRaw.const 2).natMul hj
  have neg : PolyRaw (fun a => negSlot (bits a) (n a) (i a) (j a)) :=
    (hb.pair (row.natAdd (col.comp .succ))).comp lookup
  have occ : PolyRaw (fun a => present (bits a) (n a) (i a) (j a)) :=
    PolyRaw.boolOp Bool.or ((hb.pair (row.natAdd col)).comp lookup) neg
  have edge {p : α → Bool} (hp : PolyRaw p) (e : Bool → ℕ × ℕ) :
      PolyRaw (fun a => e (p a)) :=
    (PolyRaw.ite hp (.const (e true)) (.const (e false))).congr fun a => by cases p a <;> rfl
  have left := (hj.pair (.const 0)).comp PolyRaw.natEq
  have right := ((hj.comp .succ).pair hn).comp PolyRaw.natEq
  have localList : PolyRaw (fun a => localEdges (n a) (bits a) (i a) (j a)) := by
    have e₁ := edge neg (fun b => (38 + (!b).toNat, 294))
    have e₂ := edge neg (fun b => (36 + b.toNat, 297))
    have e₃ := edge occ (fun b => (186 + (!b).toNat, 310))
    exact (PolyRaw.const Cell.fixed).append ((e₁.cons (e₂.cons e₃.singleton)).append
      ((left.ite (.const [(1, 308)]) .nil).append (right.ite (.const [(200, 309)]) .nil)))
  have ctx := PolyRaw.fst (α := α) (β := ℕ × ℕ)
  have x := PolyRaw.snd (α := α) (β := ℕ × ℕ)
  have mapped := PolyRaw.listMap (f := fun a (e : ℕ × ℕ) =>
    (addr (n a) (i a) (j a) e.1, addr (n a) (i a) (j a) e.2)) localList
    ((rawAddr (ctx.comp hn) (ctx.comp hi) (ctx.comp hj) (x.comp .fst)).pair
      (rawAddr (ctx.comp hn) (ctx.comp hi) (ctx.comp hj) (x.comp .snd)))
  unfold chunk
  refine mapped.append ?_
  have horiz := rawLinks (rawAddr hn hi hj (.const 202))
    (rawAddr hn hi (hj.comp .succ) (.const 18))
  have vert := rawLinks (rawAddr hn hi hj (.const 176))
    (rawAddr hn (hi.comp .succ) hj (.const 40))
  have h := (((hj.comp .succ).pair hn).comp PolyRaw.natLt).ite horiz .nil
  have v := (((hi.comp .succ).pair hm).comp PolyRaw.natLt).ite vert .nil
  simpa only [decide_eq_true_eq] using h.append v

private theorem rawGrid {m n bits : α → List Bool} (hm : PolyRaw m)
    (hn : PolyRaw n) (hb : PolyRaw bits) :
    PolyRaw (fun a => grid (m a).length (n a).length (bits a)) := by
  have rows := hm.comp PolyRaw.length
  have cols := hn.comp PolyRaw.length
  have size := rows.natMul cols
  unfold grid board
  refine (size.natMul (.const 311)).pair (PolyRaw.pair ?_ (size.natMul (.const 150)))
  refine PolyRaw.listFlatMap (f := fun a i =>
    (List.range (n a).length).flatMap (chunk (m a).length (n a).length (bits a) i))
    (hm.comp .rangeLength) ?_
  have inner := (PolyRaw.fst (β := ℕ)).comp (hn.comp PolyRaw.rangeLength)
  refine PolyRaw.listFlatMap (f := fun p : α × ℕ =>
    chunk (m p.1).length (n p.1).length (bits p.1) p.2)
    inner ?_
  have ctx : PolyRaw (fun p : (α × ℕ) × ℕ => p.1.1) := .comp .fst .fst
  exact rawChunk (ctx.comp rows) (ctx.comp cols) (ctx.comp hb) (.comp .fst .snd) .snd

-- After the first zero, the scanner either stops copying or copies everything.
private def step (copy reading b : Bool) : Bool × List Bool :=
  if reading then (b, if copy && b then [true] else [])
  else (false, if copy then [] else [b])

/-- Encode a grid with unary width and height, or a one-vertex yes-instance
on the empty input. -/
public def emit (w : List Bool) : List Bool :=
  if w.isEmpty then bitEncode ((1, [], 1) : TriangleFreeIndependentSetInstance)
  else
    let rest := (w.dropWhile id).tail
    bitEncode (grid (rest.takeWhile id).length (w.takeWhile id).length (rest.dropWhile id).tail)

/-- On empty input, `emit` encodes one vertex, no edges and target size one. -/
public theorem emit_nil :
    emit [] = bitEncode ((1, [], 1) : TriangleFreeIndependentSetInstance) := by
  simp [emit]

/-- The two unary fields give the width and height for any payload and any
natural dimensions, by `List.takeWhile_append_of_pos` and
`List.dropWhile_append_of_pos`. -/
public theorem emit_header (n m : ℕ) (bits : List Bool) :
    emit (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
      bitEncode (grid m n bits) := by
  simp [emit]

/-- The bitstring map `emit` runs in polynomial time, with no format restriction on its input. -/
public theorem emit_poly : IsPolyTime emit := by
  have h (copy : Bool) : PolyRaw (fun w : List Bool =>
      if copy then w.takeWhile id else (w.dropWhile id).tail) := by
    refine (PolyRaw.of_bits (polyScan (step copy) (fun _ => []) true)).congr ?_
    have suffix (r : List Bool) :
        scan (step copy) (fun _ => []) false r = if copy then [] else r := by
      induction r with
      | nil => cases copy <;> rfl
      | cons b s ih => cases copy <;> simp [scan, step, ih]
    intro w
    induction w with
    | nil => cases copy <;> rfl
    | cons b s ih => cases b <;> cases copy <;> simp [scan, step, suffix, ih]
  have hg := rawGrid ((h false).comp (h true)) (h true) ((h false).comp (h false))
  exact polyIte polyIsEmpty (polyConst _) (hg.isPolyTime.comp polyEncode)

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free
