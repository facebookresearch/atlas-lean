/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Drawing
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Polynomial-time encoding of the strip graph

The emitter first enumerates the pieces, without trying to eliminate duplicate
edges. It then scans the candidate edges for each ordered pair of vertex numbers.
The outer loops are bounded by unary counts, but the emitted numbers are binary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips.Emit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open Piece

abbrev Word := List Bool
abbrev Count := Word → ℕ

theorem selfPoly : IsPolyTime (fun w : Word => w) := polyDecode polyEncode

theorem liftCount {n : Count} (hn : PolyCount n) : PolyCount (fun w => n (afterFrame w)) :=
  polyAfterFrame.comp hn

theorem ix : PolyCount (fun w => (firstFrame w).length) := PolyCount.length polyFirstFrame

theorem prev {n : Count} (hn : PolyCount n) : PolyCount (fun w => n w - 1) := by
  simpa [PolyCount, Function.comp_def, List.tail_replicate] using hn.comp polyTail

theorem lookup {f : Word → Word} {n : Count} (hf : IsPolyTime f) (hn : PolyCount n) :
    IsPolyTime (fun w => (f w).getD (n w) false) := by
  have h := polyHead (polyCountIterate polyTail (by intro u; simp) hn hf)
  simpa [List.tail_iterate, List.headD_eq_head?_getD, List.getD_eq_getElem?_getD] using h

private def matchPair (x y : Word) :=
  decide (decodeNat (firstFrame x) = decodeNat (firstFrame y)) &&
    decide (decodeNat (afterFrame x) = decodeNat (afterFrame y))

private theorem nat_decoded {b : Word} {i : ℕ} (h : bitDecode b = some i) : decodeNat b = i := by
  exact Option.some.inj h

private theorem matchPair_mem (u v : ℕ) (es : List (ℕ × ℕ)) :
    anyF matchPair (bitEncode (u, v)) (bitEncode es) = es.contains (u, v) := by
  rw [List.contains_eq_any_beq]
  apply anyF_decode (bitDecode_bitEncode es)
  rintro b ⟨i, j⟩ h
  obtain ⟨hi, hj⟩ := decode_pair_fields h
  obtain ⟨hu, hv⟩ := decode_pair_fields (bitDecode_bitEncode (u, v))
  rw [Bool.eq_iff_iff]
  simp only [matchPair, nat_decoded hi, nat_decoded hj, nat_decoded hu, nat_decoded hv,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]

private theorem poly_mem {es : Word → List (ℕ × ℕ)} {u v : Count}
    (he : IsPolyTime fun w => bitEncode (es w)) (hu : PolyCount u) (hv : PolyCount v) :
    IsPolyTime (fun w => (es w).contains (u w, v w)) := by
  have hpair : IsPolyTime (fun w => bitEncode (u w, v w)) := polyPack hu.binary hv.binary
  simp only [← matchPair_mem]
  exact polyAnyF (P := matchPair) (IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))) hpair he

private def entry (es : List (ℕ × ℕ)) (u v : ℕ) : Word :=
  if decide (u < v) && (es.contains (u, v) || es.contains (v, u)) then
    delimit (bitEncode (u, v)) else []

private theorem enum_eq (N : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (canonical N es) = delimit (bitEncode N) ++
      (List.range N).flatMap (fun u => (List.range N).flatMap (entry es u)) := by
  let ok := fun e : ℕ × ℕ =>
    decide (e.1 < e.2) && (es.contains e || es.contains (e.2, e.1))
  have aux (ps : List (ℕ × ℕ)) :
      bitEncode (ps.filter ok) = ps.flatMap (Function.uncurry (entry es)) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hh : (Function.uncurry (entry es)) p = if ok p then delimit (bitEncode p) else [] := rfl
      rw [List.flatMap_cons, hh, ← ih, List.filter_cons]
      cases ok p <;> simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rfl
  change delimit (bitEncode N) ++ bitEncode (((List.range N).product (List.range N)).filter ok) = _
  rw [aux]
  simp [List.product, List.flatMap_assoc, List.flatMap_map]

theorem canonical_poly {N : Count} {es : Word → List (ℕ × ℕ)} (hn : PolyCount N)
    (he : IsPolyTime fun w => bitEncode (es w)) :
    IsPolyTime (fun w => bitEncode (canonical (N w) (es w))) := by
  simp only [enum_eq]
  apply polyPack hn.binary
  apply polyFlatMapRange hn
  apply polyFlatMapRange (liftCount hn)
  have h := polyAfterFrame.comp (polyAfterFrame.comp he)
  have hlt := ((liftCount ix).add (PolyCount.const 1)).le ix
  apply polyIte (IsPolyTime.combine Bool.and hlt (IsPolyTime.combine Bool.or
    (poly_mem (es := fun w => es (afterFrame (afterFrame w))) h (liftCount ix) ix)
    (poly_mem (es := fun w => es (afterFrame (afterFrame w))) h ix (liftCount ix))))
  · exact (polyPack (liftCount ix).binary ix.binary).comp polyDelimit
  · exact polyConst []

def emitPiece (m : ℕ) (p : Piece) : Word :=
  (edges p).flatMap fun e => delimit (bitEncode (number m e.1, number m e.2))

def Outputs (m : Count) (ps : Word → List Piece) : Prop :=
  IsPolyTime fun w => (ps w).flatMap (emitPiece (m w))

theorem raw_eq (m : ℕ) (gs : List Gate) :
    bitEncode (raw m gs) = (pieces m gs).flatMap (emitPiece m) := by
  unfold raw emitPiece
  rw [← List.flatMap_assoc, ← List.flatMap_map (f := fun e : Dot × Dot =>
    (number m e.1, number m e.2)) (g := fun e => delimit (bitEncode e))]
  generalize List.map _ _ = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    change delimit (bitEncode e) ++ bitEncode es = _
    rw [ih, List.flatMap_cons]

variable {m n : Count} {ps qs : Word → List Piece}

theorem Outputs.append (hp : Outputs m ps) (hq : Outputs m qs) :
    Outputs m (fun w => ps w ++ qs w) := by
  simp only [Outputs, List.flatMap_append]
  exact polyAppend hp hq

theorem Outputs.ite {b : Word → Bool} (hb : IsPolyTime b) (hp : Outputs m ps) (hq : Outputs m qs) :
    Outputs m (fun w => if b w then ps w else qs w) := by
  unfold Outputs
  have h := polyIte hb hp hq
  convert h using 2 with w
  cases he : b w <;> simp [he]

theorem Outputs.nil (m : Count) : Outputs m (fun _ => []) := polyConst []

theorem Outputs.loop {f : Word → ℕ → List Piece} (hn : PolyCount n)
    (hf : Outputs (fun w => m (afterFrame w))
      (fun w => f (afterFrame w) (firstFrame w).length)) :
    Outputs m (fun w => (List.range (n w)).flatMap (f w)) := by
  simp only [Outputs, List.flatMap_assoc]
  exact polyFlatMapRange (f := fun w i => (f w i).flatMap (emitPiece (m w))) hn hf

def Vertex (m : Count) (d : Word → Dot) := PolyCount (fun w => number (m w) (d w))

theorem vertex {x y : Count} (hm : PolyCount m) (hx : PolyCount x) (hy : PolyCount y) :
    Vertex m (fun w => (x w, y w)) :=
  (hx.mul (((PolyCount.const 4).mul hm).add (PolyCount.const 1))).add hy

variable {a b d e : Word → Dot}

private theorem poly_edge (ha : Vertex m a) (hb : Vertex m b) :
    IsPolyTime (fun w => delimit (bitEncode (number (m w) (a w), number (m w) (b w)))) :=
  (polyPack (PolyCount.binary ha) (PolyCount.binary hb)).comp polyDelimit

theorem Outputs.triangle (ha : Vertex m a) (hb : Vertex m b) (hd : Vertex m d) :
    Outputs m (fun w => [tri (a w) (b w) (d w)]) := by
  simp only [Outputs, emitPiece, edges, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (poly_edge ha hb) (polyAppend (poly_edge hb hd) (poly_edge hd ha))

theorem Outputs.hinge (ha : Vertex m a) (hb : Vertex m b) (hd : Vertex m d) :
    Outputs m (fun w => [path (a w) (b w) (d w)]) := by
  simp only [Outputs, emitPiece, edges, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (poly_edge ha hb) (poly_edge hb hd)

theorem Outputs.cycle (ha : Vertex m a) (hb : Vertex m b) (hd : Vertex m d) (he : Vertex m e) :
    Outputs m (fun w => [quad (a w) (b w) (d w) (e w)]) := by
  simp only [Outputs, emitPiece, edges, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (poly_edge ha hb) (polyAppend (poly_edge hb hd)
    (polyAppend (poly_edge hd he) (poly_edge he ha)))

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips.Emit
