/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Board
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.TakeDrop

/-!
# Computing the encoded array in polynomial time

Read the two unary dimensions of a padded mask. A pair of range loops emits one
fixed template per cell, using unary counters for the translations and the bit
position. The same loop body emitting singletons counts the terminal list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Emitter

open MetaMathlibExt ComplexityTheory BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Board Patch

abbrev Word := List Bool

/-- Change the leading unary field of a padded mask into a self-delimiting frame. -/
def headerStep (before b : Bool) : Bool × Word :=
  if before then (b, if b then [true, false] else [false]) else (false, [b])

def header (w : Word) : Word := scan headerStep (fun _ ↦ []) true w

/-- Read the two unary dimensions and the trailing literal mask. -/
def parse (w : Word) : Board :=
  let rest := header (afterFrame (header w))
  ⟨(firstFrame rest).length, (firstFrame (header w)).length, afterFrame rest⟩

/-- The dimensions are computed in unary and the mask as a raw bit string. -/
structure Ready (b : Word → Board) : Prop where
  rows : PolyCount fun w ↦ (b w).rows
  width : PolyCount fun w ↦ (b w).width
  bits : IsPolyTime fun w ↦ (b w).bits

variable {b : Word → Board} {i c : Word → ℕ}

private theorem header_ok (n : ℕ) (w : Word) :
    header (List.replicate n true ++ false :: w) =
      delimit (List.replicate n false) ++ w := by
  have rest : scan headerStep (fun _ ↦ []) false w = w := by
    induction w with
    | nil => rfl
    | cons a l ih => simp [scan, headerStep, ih]
  induction n with
  | zero =>
    change false :: scan headerStep (fun _ ↦ []) false w = false :: w
    rw [rest]
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact congrArg (fun t ↦ true :: false :: t) ih

/-- The parser returns both unary dimensions and the entire suffix, for any mask. -/
theorem parse_ok (n m : ℕ) (w : Word) :
    parse (List.replicate n true ++ false :: (List.replicate m true ++ false :: w)) =
      ⟨m, n, w⟩ := by
  simp only [parse, header_ok, firstFrame_delimit, afterFrame_delimit, List.length_replicate]

/-- The parser computes a board in polynomial time, using `polyScan` for the headers. -/
theorem parse_ready : Ready parse := by
  have h : IsPolyTime header := polyScan _ _ _
  have rest := (h.comp polyAfterFrame).comp h
  exact ⟨PolyCount.length (rest.comp polyFirstFrame),
    (PolyCount.const 2).mul (PolyCount.length (h.comp polyFirstFrame)),
    rest.comp polyAfterFrame⟩

/-- Precomposition with a polynomial-time map preserves polynomial computation of
the unary dimensions and mask by `IsPolyTime.comp` on each field. -/
theorem Ready.comp (h : Ready b) {g : Word → Word} (hg : IsPolyTime g) :
    Ready (b ∘ g) :=
  ⟨hg.comp h.rows, hg.comp h.width, hg.comp h.bits⟩

private theorem polyParity (hc : PolyCount c) :
    IsPolyTime (fun w ↦ decide (c w % 2 = 0)) := by
  let step (q _ : Bool) : Bool × Word := (!q, [])
  let finish (q : Bool) := [q]
  have parity (n : ℕ) (q : Bool) :
      scan step finish q (List.replicate n false) = [if n % 2 = 0 then q else !q] := by
    induction n generalizing q with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, scan]
      change scan step finish (!q) (List.replicate n false) = _
      rw [ih]
      split_ifs <;> simp_all <;> omega
  unfold PolyCount at hc
  convert polyHead (hc.comp (polyScan step finish true)) using 2 with w
  simp [parity]

/-- Read a mask bit by `polyCountIterate` on the length-decreasing tail operation. -/
private theorem polyTap (h : Ready b) (hi : PolyCount i) (hc : PolyCount c) :
    IsPolyTime (fun w ↦ (b w).tap (i w) (c w)) := by
  have drop := polyCountIterate polyTail (by simp) ((hi.mul h.width).add hc) h.bits
  simpa only [tap, List.tail_iterate, List.headD_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_drop, Nat.add_zero] using polyHead drop

private theorem polyMode (h : Ready b) (hi : PolyCount i) (hc : PolyCount c)
    (F : Mode → Word → Word) (hf : ∀ m, IsPolyTime (F m)) :
    IsPolyTime (fun w ↦ F ((b w).mode (i w, c w)) w) := by
  have bottom (a : Cap) (t l : Bool) : IsPolyTime fun w ↦
      F ⟨a, t, l, decide (i w + 1 = (b w).rows)⟩ w := by
    convert polyIte ((hi.add (.const 1)).eq h.rows)
      (hf ⟨a, t, l, true⟩) (hf ⟨a, t, l, false⟩) using 2 with w
    split <;> simp_all
  have last (a : Cap) (t : Bool) : IsPolyTime fun w ↦
      F ⟨a, t, decide (c w + 1 = (b w).width), decide (i w + 1 = (b w).rows)⟩ w := by
    convert polyIte ((hc.add (.const 1)).eq h.width)
      (bottom a t true) (bottom a t false) using 2 with w
    split <;> simp_all
  have bit (a : Cap) : IsPolyTime fun w ↦ F ⟨a, (b w).tap (i w) (c w),
      decide (c w + 1 = (b w).width), decide (i w + 1 = (b w).rows)⟩ w := by
    convert polyIte (polyTap h hi hc) (last a true) (last a false) using 2 with w
    cases (b w).tap (i w) (c w) <;> rfl
  convert polyIte (hi.eq (.const 0))
    (polyIte (polyParity hc) (bit .right) (bit .left)) (bit .down) using 2 with w
  simp only [mode, decide_eq_true_eq]
  split_ifs <;> rfl

abbrev Row := (ℕ × ℕ) × (ℕ × ℕ)

/-- Emit a polynomial-time block per translated site using two nested
`polyFlatMapRange` loops. The block may depend on both unary indices. -/
private theorem polyEmit (h : Ready b) (F : Row → Word)
    (hf : ∀ i c : Word → ℕ, PolyCount i → PolyCount c → ∀ p,
      IsPolyTime (fun w ↦ F (code (i w, c w) p))) :
    IsPolyTime (fun w ↦ (b w).emit.flatMap F) := by
  let cell (w : Word) (i c : ℕ) :=
    (sites ((b w).mode (i, c))).flatMap fun p ↦ F (code (i, c) p)
  suffices hloop : IsPolyTime fun w ↦ (List.range (b w).rows).flatMap fun i ↦
      (List.range (b w).width).flatMap (cell w i) by
    convert hloop using 2 with w
    simp only [emit, cells, List.flatMap_assoc, List.flatMap_map]
    change ((List.range (b w).rows).flatMap fun i ↦
      (List.range (b w).width).map fun c ↦ (i, c)).flatMap _ = _
    simp only [List.flatMap_assoc, List.flatMap_map, cell]
  apply polyFlatMapRange (f := fun w i ↦ (List.range (b w).width).flatMap (cell w i)) h.rows
  have ha := h.comp polyAfterFrame
  apply polyFlatMapRange (f := fun w c ↦ cell (afterFrame w) (firstFrame w).length c) ha.width
  let row (w : Word) := (firstFrame (afterFrame w)).length
  let col (w : Word) := (firstFrame w).length
  have r : PolyCount row := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have k : PolyCount col := PolyCount.length polyFirstFrame
  apply polyMode (ha.comp polyAfterFrame) r k
    (fun m w ↦ (sites m).flatMap fun p ↦ F (code (row w, col w) p))
  intro m
  induction sites m with
  | nil => exact polyConst []
  | cons p ps ih => exact polyAppend (hf row col r k p) ih

private theorem polyLength (h : Ready b) : PolyCount fun w ↦ (b w).emit.length := by
  unfold PolyCount
  convert polyEmit h (fun _ ↦ [false]) (fun _ _ _ _ _ ↦ polyConst [false]) using 2 with w
  dsimp only
  induction (b w).emit with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

private theorem polyEncoding (h : Ready b) : IsPolyTime fun w ↦ bitEncode (b w).emit := by
  simp only [bitEncode_eq_flatMap]
  apply polyEmit h
  intro i c hi hc p
  have x := ((PolyCount.const 26).mul hc).add (.const p.1)
  have y := ((PolyCount.const 31).mul hi).add (.const p.2)
  have zero := (PolyCount.const 0).binary
  exact (polyPack (polyPack x.binary zero) (polyPack y.binary zero)).comp polyDelimit

/-- For polynomial-time unary dimensions and a polynomial-time mask, compute the
canonical bit encoding of the lattice instance, including its exact length budget. -/
theorem polyBoard (h : Ready b) : IsPolyTime fun w ↦ bitEncode (b w).instanceOf := by
  have k := (polyLength h).add ((PolyCount.const 4).mul (h.rows.mul h.width))
  have pred : PolyCount fun w ↦ (b w).emit.length + 4 * ((b w).rows * (b w).width) - 1 := by
    unfold PolyCount at k ⊢
    simpa [Function.comp_def] using k.comp polyTail
  exact polyPack (polyEncoding h) pred.binary

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree.Emitter
