/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Board
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTimeKit

/-!
# Polynomial-time emission of a board

The input consists of two unary dimensions followed by the two-bit incidence matrix.
The output is the canonical encoding of the point set and the distance bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

-- An empty header stands for the empty conjunction.
def matrix (n : ℕ) (bits : List Bool) : Grid := fun i j =>
  if decide (i < n) then
    (bits.getD (j * (2 * n) + (2 * i + 1)) false, bits.getD (j * (2 * n) + 2 * i) false)
  else (false, false)

def header (rest : Bool) : List Bool → List Bool :=
  scan (fun inHead b => (inHead && b, if (if rest then !inHead else inHead && b) then [b] else []))
    (fun _ => []) true

def trivial : GeometricTravelingSalesmanInstance := ([pack (0, 0)], 1)

def emit (z : List Bool) : GeometricTravelingSalesmanInstance :=
  let n := (header false z).length
  let m := (header false (header true z)).length
  if decide (0 < m) then instanceOf n m (matrix n (header true (header true z))) else trivial

theorem header_eq (n : ℕ) (l : List Bool) (r : Bool) :
    header r (List.replicate n true ++ false :: l) = if r then l else List.replicate n true := by
  induction n with
  | zero =>
    cases r <;> simp [header, scan] <;> induction l <;> simp_all [scan]
  | succ n ih =>
    unfold header at *
    cases r <;> simpa [List.replicate_succ, scan] using ih

namespace Emit

open Cslib.Complexity.Classes.QMA.EnergyTest.PolyTime (add)

variable {α : Type} [BitstringEncoding α]

private theorem mul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) :=
  (hf.pair hg).comp (show PolyRaw (fun x : ℕ × ℕ => x.1 * x.2) from BinaryNatArith.natMul_raw)

private theorem times (k : ℕ) {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => k * f a) :=
  mul (PolyRaw.const k) hf

private theorem plus (k : ℕ) {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => f a + k) :=
  add hf (PolyRaw.const k)

private theorem spanRange (k c : ℕ) :
    PolyRaw (fun l : List Bool => List.range (k * l.length + c)) := by
  apply (plus c (times k PolyRaw.length)).range (Polynomial.C k * Polynomial.X + Polynomial.C c)
  intro l
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (PolyRaw.length_le_encode_list l)) _

private theorem getBit {l : α → List Bool} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw (fun a => (l a).getD (i a) false) := by
  have h : PolyRaw (fun x : List Bool => x.headD false) :=
    PolyRaw.of_bits (FrameLoop.polyHead polyId)
  apply (((hl.pair hi).comp PolyRaw.dropTakeOne).comp h).congr
  intro a
  have eq : (l a)[i a]? = ((l a).drop (i a)).head? := by simp
  rw [List.getD_eq_getElem?_getD, eq]
  cases (l a).drop (i a) <;> rfl

private theorem tileRaw : PolyRaw tile := by
  let rows (a b : Bool) := tile (a, b)
  refine (PolyRaw.fst.ite (PolyRaw.snd.ite (PolyRaw.const (rows true true))
    (PolyRaw.const (rows true false))) (PolyRaw.snd.ite (PolyRaw.const (rows false true))
    (PolyRaw.const (rows false false)))).congr ?_
  rintro ⟨_ | _, _ | _⟩ <;> rfl

private theorem matrixRaw {n i j : α → ℕ} {bs : α → List Bool}
    (hn : PolyRaw n) (hb : PolyRaw bs) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => matrix (n a) (bs a) (i a) (j a)) := by
  have h := mul hj (times 2 hn)
  exact ((hi.pair hn).comp PolyRaw.natLt).ite
    ((getBit hb (add h (plus 1 (times 2 hi)))).pair (getBit hb (add h (times 2 hi))))
    (PolyRaw.const (false, false))

private theorem shifted {l : α → List Pt} {i j : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i)
    (hj : PolyRaw j) : PolyRaw (fun a => (l a).map (shift (i a) (j a))) := by
  apply PolyRaw.listMap hl
  exact (add (times 38 (PolyRaw.fst.comp hj)) (PolyRaw.snd.comp PolyRaw.fst)).pair
    (add (times 60 (PolyRaw.fst.comp hi)) (PolyRaw.snd.comp PolyRaw.snd))

private theorem bridgeRaw {x y i : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) (hi : PolyRaw i) :
    PolyRaw (fun a => bridge (x a) (y a) (i a)) := by
  have h := times 60 hi
  refine ((hx.pair (plus 35 h)).singleton.append ?_).append (hx.pair (plus 95 h)).singleton
  apply PolyRaw.listMap (PolyRaw.const (List.range 11))
  exact (PolyRaw.fst.comp hy).pair (add (PolyRaw.fst.comp (plus 35 h)) (times 6 PolyRaw.snd))

private theorem closureRaw : PolyRaw (fun l : List Bool => closure l.length) := by
  have h := plus 95 (times 120 (PolyRaw.length (α := Bool)))
  refine (PolyRaw.append (PolyRaw.const [(18, 35), (12, 35), (6, 35)]) ?_).append
    (((PolyRaw.const 6).pair h).cons (((PolyRaw.const 12).pair h).cons
      ((PolyRaw.const 18).pair h).singleton))
  apply PolyRaw.listMap (spanRange 20 11)
  exact (PolyRaw.const 0).pair (add (PolyRaw.const 35) (times 6 PolyRaw.snd))

private theorem frameRaw {u v : α → List Bool} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => frame (u a).length (v a).length) := by
  have h : PolyRaw (fun a => List.range ((u a).length + 1)) :=
    (hu.comp (spanRange 1 1)).congr (by simp)
  refine ((hu.comp closureRaw).append ?_).append ?_
  · apply PolyRaw.listFlatMap h
    have x := times 38 (PolyRaw.fst (β := ℕ) |>.comp (hv.comp PolyRaw.length))
    exact bridgeRaw (plus 22 x) (plus 28 x) (times 2 PolyRaw.snd)
  · apply PolyRaw.listFlatMap (hu.comp PolyRaw.rangeLength)
    exact bridgeRaw (PolyRaw.const 18) (PolyRaw.const 12) (plus 1 (times 2 PolyRaw.snd))

private theorem cellsRaw {u v bs : α → List Bool} (hu : PolyRaw u) (hv : PolyRaw v)
    (hb : PolyRaw bs) :
    PolyRaw (fun a => cells (u a).length (v a).length (matrix (u a).length (bs a))) := by
  apply PolyRaw.listFlatMap (hu.comp (spanRange 2 2))
  apply PolyRaw.listFlatMap (PolyRaw.fst.comp (hv.comp PolyRaw.rangeLength))
  have ctx := PolyRaw.fst (α := α × ℕ) (β := ℕ) |>.comp PolyRaw.fst
  exact shifted ((matrixRaw (ctx.comp (hu.comp PolyRaw.length)) (ctx.comp hb)
    (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd).comp tileRaw)
    (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

private theorem gapsRaw {u v : α → List Bool} (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => gaps (u a).length (v a).length) := by
  apply PolyRaw.listFlatMap (hu.comp (spanRange 2 3))
  apply PolyRaw.listFlatMap (PolyRaw.fst.comp (hv.comp PolyRaw.rangeLength))
  exact shifted (PolyRaw.const token) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

private theorem instanceRaw {u v bs : α → List Bool} (hu : PolyRaw u) (hv : PolyRaw v)
    (hb : PolyRaw bs) : PolyRaw (fun a => instanceOf (u a).length (v a).length
      (matrix (u a).length (bs a))) := by
  have h := ((frameRaw hu hv).append (cellsRaw hu hv hb)).append (gapsRaw hu hv)
  refine PolyRaw.pair ?_ (add (times 6 (h.comp PolyRaw.length))
    (times 2 (mul (plus 3 (times 2 (hu.comp PolyRaw.length))) (hv.comp PolyRaw.length))))
  apply PolyRaw.listMap h
  exact ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.const 0)).pair
    ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.const 0))

theorem poly : IsPolyTime emit := by
  have h (r : Bool) : PolyRaw (header r) := PolyRaw.of_bits (polyScan _ _ _)
  have hm := (h true).comp (h false)
  exact ((((PolyRaw.const 0).pair (hm.comp PolyRaw.length)).comp PolyRaw.natLt).ite
    (instanceRaw (h false) hm ((h true).comp (h true))) (PolyRaw.const trivial)).isPolyTime

end Emit
end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
