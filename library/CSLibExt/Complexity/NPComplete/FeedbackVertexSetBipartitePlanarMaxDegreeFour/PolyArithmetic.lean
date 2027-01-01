/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Guards
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Polynomial arithmetic on the grid

Use binary arithmetic for vertex labels. The only array access is a bit read at a computed
binary index. The finite edge table is a fixed number of Boolean case splits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell

open Cslib.Complexity.PolynomialEncoding

variable {A : Type} [BitstringEncoding A]

private theorem chooseBit {B : Type} [BitstringEncoding B] {p : A → Bool} (hp : PolyRaw p)
    (f : Bool → A → B) (hf : ∀ b, PolyRaw (f b)) : PolyRaw (fun x => f (p x) x) := by
  exact (PolyRaw.ite hp (hf true) (hf false)).congr fun x => by cases p x <;> rfl

private theorem boolTable (g : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool)
    {a b c d e f h : A → Bool} (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c)
    (hd : PolyRaw d) (he : PolyRaw e) (hf : PolyRaw f) (hh : PolyRaw h) :
    PolyRaw (fun x => g (a x) (b x) (c x) (d x) (e x) (f x) (h x)) := by
  refine chooseBit ha (fun i x => g i (b x) (c x) (d x) (e x) (f x) (h x)) fun i => ?_
  refine chooseBit hb (fun j x => g i j (c x) (d x) (e x) (f x) (h x)) fun j => ?_
  refine chooseBit hc (fun k x => g i j k (d x) (e x) (f x) (h x)) fun k => ?_
  refine chooseBit hd (fun l x => g i j k l (e x) (f x) (h x)) fun l => ?_
  refine chooseBit he (fun m x => g i j k l m (f x) (h x)) fun m => ?_
  exact PolyRaw.boolOp (g i j k l m) hf hh

private theorem after {n i : A → ℕ} (hn : PolyRaw n) (hi : PolyRaw i) :
    PolyRaw (fun x => following (n x) (i x)) := by
  have hj := hi.comp PolyRaw.succ
  exact (PolyRaw.ite ((hj.pair hn).comp PolyRaw.natLt) hj hi).congr fun x => by simp [following]

/-- With raw polynomial width, payload and indices, the presence and sign bits of a slot
are raw polynomial-time, using the default false outside the payload. -/
public theorem poly_flags {n i j : A → ℕ} {bits : A → List Bool} (hn : PolyRaw n)
    (hb : PolyRaw bits) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => flags (n x) (bits x) (i x) (j x)) := by
  have read_bit : PolyRaw (fun p : List Bool × ℕ => p.1.getD p.2 false) := by
    refine ((PolyRaw.dropTakeOne (β := Bool)).comp
      (PolyRaw.of_bits (FrameLoop.polyHead polyId))).congr fun p => ?_
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
      List.getD_eq_getElem?_getD]
  have t := (hi.natMul ((PolyRaw.const 2).natMul hn)).natAdd ((PolyRaw.const 2).natMul hj)
  have p := (hb.pair t).comp read_bit
  have q := (hb.pair (t.comp PolyRaw.succ)).comp read_bit
  exact (PolyRaw.boolOp Bool.or p q).pair p

/-- For a fixed disk offset and local site, the row-major label is raw polynomial-time in
the width and the two indices when all three are raw polynomial-time. -/
public theorem poly_label {n i j : A → ℕ} (hn : PolyRaw n) (hi : PolyRaw i) (hj : PolyRaw j)
    (o : Offset) (k : Fin 11) : PolyRaw (fun x => label (n x) (i x) (j x) o k) := by
  exact PolyRaw.natAdd (PolyRaw.const k.val) (PolyRaw.natMul (PolyRaw.const 11)
    (PolyRaw.natAdd (PolyRaw.const (Fintype.equivFin Offset o).val)
      (PolyRaw.natMul (PolyRaw.const (Fintype.card Offset)) (hj.natAdd (hn.natMul hi)))))

/-- At fixed offsets the edge test is raw polynomial-time whenever the grid dimensions,
payload and four indices are raw polynomial-time. -/
public theorem poly_test {m n i j k l : A → ℕ} {bits : A → List Bool}
    (hm : PolyRaw m) (hn : PolyRaw n) (hb : PolyRaw bits) (hi : PolyRaw i) (hj : PolyRaw j)
    (o : Offset) (hk : PolyRaw k) (hl : PolyRaw l) (o' : Offset) :
    PolyRaw (fun x => test (m x) (n x) (bits x) (i x) (j x) o (k x) (l x) o') := by
  let r (x : A) := if delta o = 2 then following (m x) (i x) else i x
  let c (x : A) := if delta o = 1 then following (n x) (j x) else j x
  have hr : PolyRaw r := by
    by_cases h : delta o = 2
    · simpa [r, h] using after hm hi
    · simpa [r, h] using hi
  have hc : PolyRaw c := by
    by_cases h : delta o = 1
    · simpa [c, h] using after hn hj
    · simpa [c, h] using hj
  have h := poly_flags hn hb hi hj
  exact boolTable (table o o') (h.comp PolyRaw.fst) (h.comp PolyRaw.snd)
    (((hj.comp PolyRaw.succ).pair hn).comp PolyRaw.natLt)
    (((hi.comp PolyRaw.succ).pair hm).comp PolyRaw.natLt)
    ((hj.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.boolOp Bool.and ((hi.pair hk).comp PolyRaw.natEq) ((hj.pair hl).comp PolyRaw.natEq))
    (PolyRaw.boolOp Bool.and ((hr.pair hk).comp PolyRaw.natEq) ((hc.pair hl).comp PolyRaw.natEq))

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Cell
