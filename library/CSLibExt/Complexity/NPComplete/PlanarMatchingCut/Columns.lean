/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Encoding

/-!
# Polynomial-time emission of a column of the strip graph

The exchange gates do not inspect the input. For a choice gate one incidence bit
per strip determines which list of pieces to emit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips.Emit

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Piece Gate Mode PolyCount

variable {m n x y k i : Count}

private theorem wireOut (hm : PolyCount m) (hx : PolyCount x) (hy : PolyCount y) (b : Bool) :
    Outputs m (fun w => drawWire (x w) (y w) b) := by
  have a := vertex hm hx hy
  have b₁ := vertex hm (hx.add (const 1)) hy
  have b₂ := vertex hm (hx.add (const 2)) hy
  have b₃ := vertex hm (hx.add (const 3)) hy
  cases b
  · exact (Outputs.triangle a b₁ b₃).append (Outputs.triangle a b₂ b₃)
  · exact Outputs.triangle a b₁ b₂

private theorem switchOut (hm : PolyCount m) (hx : PolyCount x) (hy : PolyCount y) (b : Bool) :
    Outputs m (fun w => [switchAt (x w) (y w) b]) := by
  have hr := hx.add (const 3)
  cases b
  · exact Outputs.hinge (vertex hm hr (prev hy)) (vertex hm hr hy) (vertex hm hr (hy.add (const 1)))
  · exact Outputs.cycle (vertex hm (hx.add (const 2)) (prev hy)) (vertex hm hx hy)
      (vertex hm (hx.add (const 1)) (hy.add (const 1))) (vertex hm hr hy)

private theorem cellOut (hm : PolyCount m) (hx : PolyCount x) (hi : PolyCount i) (o : Mode) :
    Outputs m (fun w => cell (x w) (i w) o) := by
  have hy := (const 4).mul hi
  unfold cell
  refine (((wireOut hm hx (hy.add (const 1)) _).append
    (wireOut hm hx (hy.add (const 2)) _)).append (wireOut hm hx (hy.add (const 3)) _)).append ?_
  by_cases he : (o == copy) = true
  · simpa only [he, ↓reduceIte] using Outputs.nil m
  · simpa only [he, Bool.false_eq_true, ↓reduceIte] using
      switchOut hm hx (hy.add (const (offset o))) (swaps o)

private theorem idleOut (hm : PolyCount m) (hx : PolyCount x) :
    Outputs m (fun w => idle (m w) (x w)) :=
  Outputs.loop (f := fun w y => drawWire (x w) y false) (((const 4).mul hm).add (const 1))
    (wireOut (liftCount hm) (liftCount hx) ix false)

private theorem contacts (hm : PolyCount m) (hx : PolyCount x) (b : Bool) :
    Outputs m (fun w => if b then (List.range (m w - 1)).map (contact (x w)) else []) := by
  cases b
  · exact Outputs.nil m
  · simp only [↓reduceIte, List.map_eq_flatMap]
    have hp := fun j => vertex (liftCount hm) (liftCount hx) (((const 4).mul ix).add (const j))
    exact Outputs.loop (f := fun w i => [contact (x w) i]) (prev hm)
      (Outputs.hinge (hp 3) (hp 4) (hp 5))

private theorem stageOut {g : Word → Gate} (hm : PolyCount m) (hk : PolyCount k) (b : Bool)
    (hb : ∀ w, isTest (g w) = b)
    (hc : Outputs (fun w => m (afterFrame w)) (fun w => cell (6 * k (afterFrame w) + 3)
      (firstFrame w).length (mode (g (afterFrame w)) (firstFrame w).length))) :
    Outputs m (fun w => stage (m w) (k w) (g w)) := by
  have hx := ((const 6).mul hk).add (const 3)
  simp only [stage, hb]
  exact (((Outputs.loop (f := fun w i => drawWire (6 * k w + 3) (4 * i) false)
      (hm.add (const 1)) (wireOut (liftCount hm) (liftCount hx) ((const 4).mul ix) false)).append
    (Outputs.loop (f := fun w i => cell (6 * k w + 3) i (mode (g w) i)) hm hc)).append
      (contacts hm hx b)).append (idleOut hm (hx.add (const 3)))

theorem exchangeOut (hm : PolyCount m) (hk : PolyCount k) (e : Exchange) :
    Outputs m (fun w => stage (m w) (k w) (exchange e)) := by
  refine stageOut (g := fun _ => exchange e) hm hk (isTest (exchange e)) (fun _ => rfl) ?_
  have hx := liftCount (((const 6).mul hk).add (const 3))
  cases e
  · exact cellOut (liftCount hm) hx ix turn₁
  · exact cellOut (liftCount hm) hx ix turn₂
  · exact cellOut (liftCount hm) hx ix turn₃
  · exact cellOut (liftCount hm) hx ix copy

theorem mixOut (hm : PolyCount m) (hk : PolyCount k) (s : Bool) {en : Word → ℕ → Bool}
    (he : IsPolyTime (fun w => en (afterFrame w) (firstFrame w).length)) :
    Outputs m (fun w => stage (m w) (k w) (mix s (en w))) := by
  refine stageOut (g := fun w => mix s (en w)) hm hk false (fun _ => rfl) ?_
  have hx := liftCount (((const 6).mul hk).add (const 3))
  have h := Outputs.ite he (cellOut (liftCount hm) hx ix (if s then free₃ else free₁))
    (cellOut (liftCount hm) hx ix copy)
  simp only [mode]
  have heq (x i : ℕ) (b : Bool) : cell x i (if b then (if s then free₃ else free₁) else copy) =
      if b then cell x i (if s then free₃ else free₁) else cell x i copy := by cases b <;> rfl
  simp only [heq]; exact h

theorem widthOut (hn : PolyCount n) : PolyCount (fun w => width (n w)) :=
  ((const 6).mul hn).add (const 3)

theorem orderOut (hm : PolyCount m) (hn : PolyCount n) : PolyCount (fun w => order (m w) (n w)) :=
  (((widthOut hn).add (const 1)).mul (((const 4).mul hm).add (const 1))).add
    ((const 2).mul (prev hm))

theorem pinsOut (hm : PolyCount m) (hn : PolyCount n) (hi : PolyCount i) :
    Outputs m (fun w => pins (n w) (i w)) := by
  have hp := fun {x : Count} (hx : PolyCount x) (j : ℕ) =>
    vertex hm hx (((const 4).mul hi).add (const j))
  have l := hp (const 0)
  have r := hp (widthOut hn)
  have u := hp (const 2)
  have v := hp (prev (widthOut hn))
  exact (Outputs.triangle (l 1) (u 1) (l 2)).append
    ((Outputs.triangle (l 2) (u 2) (l 3)).append
    ((Outputs.triangle (l 3) (u 3) (l 4)).append
    ((Outputs.triangle (r 0) (v 0) (r 1)).append
    ((Outputs.triangle (r 1) (v 1) (r 2)).append (Outputs.triangle (r 2) (v 2) (r 3))))))

private def parityStep (q : Bool) (_ : Bool) : Bool × Word := (!q, [])

private theorem parity_run (x : Word) (q : Bool) :
    scan parityStep (fun b => [b]) q x = [if x.length % 2 = 0 then q else !q] := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih =>
    simp only [scan, parityStep, List.nil_append, ih, List.length_cons]
    split_ifs <;> simp_all <;> omega

private theorem sideOut (hn : PolyCount n) (hi : PolyCount i) :
    PolyCount (fun w => capSide (n w) (i w)) := by
  have h := polyHead (hi.comp (polyScan parityStep (fun b => [b]) true))
  have hpar : IsPolyTime (fun w => decide (i w % 2 = 0)) := by simpa [parity_run] using h
  unfold PolyCount capSide
  convert polyIte hpar (const 0) (widthOut hn) using 2 with w
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem capOut (hm : PolyCount m) (hn : PolyCount n) (hi : PolyCount i) :
    Outputs m (fun w => cap (n w) (i w)) := by
  have hx := sideOut hn hi
  have hz := (widthOut hn).add (const 1)
  have a := vertex hm hz ((const 2).mul hi)
  have b := vertex hm hz (((const 2).mul hi).add (const 1))
  have hy := (const 4).mul hi
  exact (Outputs.triangle (vertex hm hx hy) a b).append
    (Outputs.triangle (vertex hm hx (hy.add (const 8))) a b)

theorem graphOut {gs : Word → List Gate} (hm : PolyCount m)
    (hn : PolyCount fun w => (gs w).length)
    (hs : Outputs m (fun w => (List.range (gs w).length).flatMap fun k =>
      stage (m w) k ((gs w).getD k (.exchange .test)))) :
    IsPolyTime (fun w => bitEncode (boardGraph (m w) (gs w))) := by
  refine canonical_poly (es := fun w => raw (m w) (gs w)) (orderOut hm hn) ?_
  simp only [raw_eq]
  exact (((idleOut hm (const 0)).append hs).append
    (Outputs.loop (f := fun w => pins (gs w).length) hm
      (pinsOut (liftCount hm) (liftCount hn) ix))).append
    (Outputs.loop (f := fun w => cap (gs w).length) (prev hm)
      (capOut (liftCount hm) (liftCount hn) ix))

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips.Emit
