/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Columns

/-!
# Emitting the full graph from a padded incidence matrix

Enumerate the fixed number of gates per variable in order. Thus the emitter can
read the two incidence bits for that variable directly and does not need to encode
a function-valued gate or a list of such gates on a machine tape.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips.Emit

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open Gate PolyCount

private def stages (m : ℕ) : ℕ → List Gate → List Piece
  | _, [] => []
  | k, g :: gs => stage m k g ++ stages m (k + 1) gs

private theorem stages_spec (m k : ℕ) (gs : List Gate) : stages m k gs =
    (List.range gs.length).flatMap fun i => stage m (k + i) (gs.getD i (.exchange .test)) := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    rw [stages, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, ih]
    simp [List.getD_eq_getElem?_getD, Nat.add_right_comm, Nat.add_assoc]

private theorem stages_append (m k : ℕ) (gs hs : List Gate) :
    stages m k (gs ++ hs) = stages m k gs ++ stages m (k + gs.length) hs := by
  induction gs generalizing k with
  | nil => simp [stages]
  | cons g gs ih =>
    simp only [List.cons_append, stages, ih, List.length_cons, List.append_assoc,
      show k + 1 + gs.length = k + (gs.length + 1) by omega]

private theorem col_len (l : Lamps) (j : ℕ) : (column l j).length = 28 := rfl

private theorem columns_len (l : Lamps) (n : ℕ) : (columns l n).length = 28 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show columns l (n + 1) = columns l n ++ column l n by simp [columns, List.range_succ],
      List.length_append, ih, col_len, Nat.mul_succ]

private theorem program_len (l : Lamps) (n : ℕ) : (program l n).length = 28 * n + 2 := by
  rw [program, List.length_append, columns_len]; rfl

private theorem columns_stages (m : ℕ) (l : Lamps) (n : ℕ) :
    stages m 0 (columns l n) =
      (List.range n).flatMap (fun i => stages m (28 * i) (column l i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show columns l (n + 1) = columns l n ++ column l n by simp [columns, List.range_succ],
      stages_append, ih, columns_len, Nat.zero_add, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

variable {m n k i : Count} {bits : Word → Word}

private theorem braidOut (hm : PolyCount m) (hk : PolyCount k) (es : List Exchange) :
    Outputs m (fun w => stages (m w) (k w) (es.map exchange)) := by
  induction es generalizing k with
  | nil => exact Outputs.nil m
  | cons e es ih => exact (exchangeOut hm hk e).append (ih (hk.add (const 1)))

private theorem chooseOut (hm : PolyCount m) (hk : PolyCount k) :
    Outputs m (fun w => stages (m w) (k w) chooseLanes) := by
  have ht : IsPolyTime (fun _ : Word => true) := polyHead
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true])
  simp only [chooseLanes, mixes, stages, List.append_nil]
  exact (mixOut hm hk false (en := fun _ _ => true) ht).append
    (mixOut hm (hk.add (const 1)) true (en := fun _ _ => true) ht)

def lamp (n : ℕ) (bits : Word) (i j : ℕ) (b : Bool) : Bool :=
  bits.getD (i * (2 * n) + (2 * j + if b then 0 else 1)) false

private theorem lampOut (hn : PolyCount n) (hb : IsPolyTime bits) (hi : PolyCount i) (b : Bool) :
    IsPolyTime (fun w => lamp (n (afterFrame w)) (bits (afterFrame w))
      (firstFrame w).length (i (afterFrame w)) b) :=
  lookup (polyAfterFrame.comp hb) ((ix.mul ((const 2).mul (liftCount hn))).add
    (((const 2).mul (liftCount hi)).add (const (if b then 0 else 1))))

private theorem updateOut (hm : PolyCount m) (hk : PolyCount k) (hn : PolyCount n)
    (hb : IsPolyTime bits) (hi : PolyCount i) : Outputs m (fun w => stages (m w) (k w)
      (update (fun r => lamp (n w) (bits w) r (i w)))) := by
  let en := fun b w r => lamp (n w) (bits w) r (i w) b
  have hk₁ := hk.add (const 1)
  have hk₂ := hk₁.add (const 1)
  have hk₃ := hk₂.add (const 1)
  simp only [update, mixes, List.cons_append, List.nil_append, stages, List.append_nil]
  exact (exchangeOut hm hk .middle).append
    ((mixOut hm hk₁ false (en := en false) (lampOut hn hb hi false)).append
      ((mixOut hm hk₂ true (en := en true) (lampOut hn hb hi true)).append
        (exchangeOut hm hk₃ .middle)))

private theorem colOut (hm : PolyCount m) (hk : PolyCount k) (hn : PolyCount n)
    (hb : IsPolyTime bits) (hi : PolyCount i) : Outputs m (fun w => stages (m w) (k w)
      (column (lamp (n w) (bits w)) (i w))) := by
  simp only [column, stages_append]
  have hk₁ := hk.add (const chooseLanes.length)
  have hk₂ := hk₁.add (const (braid.map exchange).length)
  exact (chooseOut hm hk).append ((braidOut hm hk₁ braid).append (updateOut hm hk₂ hn hb hi))

theorem boardOut (hm : PolyCount m) (hn : PolyCount n) (hb : IsPolyTime bits) :
    IsPolyTime (fun w => bitEncode (boardGraph (m w) (program (lamp (n w) (bits w)) (n w)))) := by
  apply graphOut (gs := fun w => program (lamp (n w) (bits w)) (n w)) hm
  · simp only [program_len]
    exact ((const 28).mul hn).add (const 2)
  · have hs (m : ℕ) (gs : List Gate) :
        ((List.range gs.length).flatMap fun k => stage m k (gs.getD k (.exchange .test))) =
          stages m 0 gs := by simp only [stages_spec, Nat.zero_add]
    simp only [hs, program, stages_append, columns_stages, Nat.zero_add, columns_len]
    exact (Outputs.loop (f := fun w j => stages (m w) (28 * j) (column (lamp (n w) (bits w)) j)) hn
      (colOut (liftCount hm) ((const 28).mul ix) (liftCount hn) (polyAfterFrame.comp hb) ix)).append
      (chooseOut hm ((const 28).mul hn))

def unaryStep (onPrefix b : Bool) : Bool × Word :=
  (onPrefix && b, if onPrefix && b then [false] else [])

def count (w : Word) : ℕ := (scan unaryStep (fun _ => []) true w).length

def rest (w : Word) : Word := w.drop (count w + 1)

private theorem count_rest (n : ℕ) (w : Word) : count (List.replicate n true ++ false :: w) = n ∧
    rest (List.replicate n true ++ false :: w) = w := by
  have hoff (w : Word) : scan unaryStep (fun _ => []) false w = [] := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, unaryStep, ih]
  have h : count (List.replicate n true ++ false :: w) = n := by
    induction n with
    | zero => simp [count, scan, unaryStep, hoff]
    | succ n ih =>
      unfold count at *
      simp [List.replicate_succ, scan, unaryStep, ih]
  refine ⟨h, ?_⟩
  rw [rest, h]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, List.drop_succ_cons] using ih

def emit (w : Word) : Word :=
  if w.isEmpty then bitEncode (boardGraph 1 (program (lamp 1 [true]) 1)) else
  bitEncode (boardGraph (count (rest w)) (program (lamp (count w) (rest (rest w))) (count w)))

theorem emit_poly : IsPolyTime emit := by
  have hc : PolyCount count := PolyCount.length (polyScan unaryStep (fun _ => []) true)
  have hr : IsPolyTime rest := by
    unfold rest
    simpa only [List.tail_iterate] using
      polyCountIterate polyTail (by intro u; simp) (hc.add (const 1)) selfPoly
  exact polyIte polyIsEmpty (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _)
    (boardOut (m := fun w => count (rest w)) (hr.comp hc) hc (hr.comp hr))

theorem emit_eq (m n : ℕ) (bits : Word) :
    emit (List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)) =
      bitEncode (boardGraph m (program (lamp n bits) n)) := by
  simp [emit, (count_rest n _).1, (count_rest n _).2, (count_rest m _).1, (count_rest m _).2]

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips.Emit
