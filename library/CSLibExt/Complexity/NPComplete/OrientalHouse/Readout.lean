/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Logic
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Certificate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.TakeDrop

/-!
# Polynomial emission of a rectangle of fixed templates

Use the two unary dimensions and padded mask bits from `padDense`. The
output at one crossing depends only on the two flags, four boundary tests,
and a row number in a fixed finite range. The output need not compute any
solution, nor trace a wire or enumerate a switch setting. The empty
conjunction has a separate two-cell output.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open DominatingSetPartialGrid.PadDense DominatingSetPartialGrid.Construction

/-- A fixed height and endpoint pair, with a row of entries for each choice
of north, south, west and east boundary flags and literal mask. -/
structure Stencil where
  height : ℕ
  start : ℕ × ℕ
  finish : ℕ × ℕ
  strip : ℕ → Bool → Bool → Bool → Bool → Option Bool → List (ℕ × ℕ)

namespace Stencil

private abbrev Word := List Bool

variable (T : Stencil)

/-- The local row at an array position. -/
def piece (m n : ℕ) (bits : List Bool) (i u j : ℕ) :=
  T.strip u (decide (i = 0)) (decide (i + 1 = m)) (decide (j = 0)) (decide (j + 1 = n))
    (Logic.maskAt n bits i j)

/-- A full row obtained by concatenating the strips of the crossings. -/
def row (m n : ℕ) (bits : List Bool) (i u : ℕ) :=
  (List.range n).flatMap (T.piece m n bits i u)

/-- The instance assembled from the stencil rows for a padded formula. -/
def board (m n : ℕ) (bits : List Bool) : OrientalHouseInstance :=
  (T.start, T.finish, (List.range m).flatMap fun i =>
    (List.range T.height).map (T.row m n bits i))

private def count : Word → Word :=
  scan (fun live b => (live && b, if live && b then [false] else [])) (fun _ => []) true

private def rest : Word → Word :=
  scan (fun live b => (live && b, if live then [] else [b])) (fun _ => []) true

private theorem header (n : ℕ) (s : Word) :
    count (List.replicate n true ++ false :: s) = List.replicate n false ∧
    rest (List.replicate n true ++ false :: s) = s := by
  unfold count rest
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, StreamScan.scan, Bool.and_false,
      Bool.false_eq_true, ite_false, ite_true, List.nil_append]
    induction s with
    | nil => exact ⟨rfl, rfl⟩
    | cons b s ih => simpa [StreamScan.scan] using ih
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ]
    simp only [StreamScan.scan, Bool.and_true, ite_true, ih.1, ih.2, List.singleton_append,
      List.nil_append, and_self]

private theorem polyAt {f : Word → Word} {n : Word → ℕ} (hf : IsPolyTime f) (hn : PolyCount n) :
    IsPolyTime fun x => (f x).getD (n x) false := by
  simpa only [List.tail_iterate, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_drop, Nat.add_zero, List.getD_eq_getElem?_getD] using
    polyHead (polyCountIterate polyTail (by simp) hn hf)

private theorem branch {b : Word → Bool} (hb : IsPolyTime b) (f : Bool → Word → Word)
    (h : ∀ t, IsPolyTime (f t)) : IsPolyTime fun x => f (b x) x := by
  convert polyIte hb (h true) (h false) using 2 with x
  cases b x <;> rfl

private theorem polyPiece (u : ℕ) {m n i j : Word → ℕ} {bits : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hi : PolyCount i) (hj : PolyCount j)
    (hb : IsPolyTime bits) :
    IsPolyTime fun x => bitEncode (T.piece (m x) (n x) (bits x) (i x) u (j x)) := by
  have k := (hi.mul ((PolyCount.const 2).mul hn)).add ((PolyCount.const 2).mul hj)
  let f := fun a b c d s => bitEncode (T.strip u a b c d s)
  let mask := fun x => Logic.maskAt (n x) (bits x) (i x) (j x)
  refine branch (hi.eq (PolyCount.const 0)) (fun a x => f a (decide (i x + 1 = m x))
    (decide (j x = 0)) (decide (j x + 1 = n x)) (mask x)) fun a => ?_
  refine branch ((hi.add (PolyCount.const 1)).eq hm) (fun b x => f a b (decide (j x = 0))
    (decide (j x + 1 = n x)) (mask x)) fun b => ?_
  refine branch (hj.eq (PolyCount.const 0)) (fun c x => f a b c (decide (j x + 1 = n x))
    (mask x)) fun c => ?_
  refine branch ((hj.add (PolyCount.const 1)).eq hn) (fun d x => f a b c d (mask x)) fun d => ?_
  convert polyIte (polyAt hb k) (polyConst (f a b c d (some true)))
    (polyIte (polyAt hb (k.add (PolyCount.const 1))) (polyConst (f a b c d (some false)))
      (polyConst (f a b c d none))) using 2 with x
  dsimp only [mask, Logic.maskAt]
  split_ifs <;> rfl

private theorem polyRow (u : ℕ) {m n i : Word → ℕ} {bits : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hi : PolyCount i) (hb : IsPolyTime bits) :
    IsPolyTime fun x => bitEncode (T.row (m x) (n x) (bits x) (i x) u) := by
  have hr := Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
    (f := fun x j => bitEncode (T.piece (m x) (n x) (bits x) (i x) u j)) hn
    (T.polyPiece u (m := m ∘ afterFrame) (n := n ∘ afterFrame) (i := i ∘ afterFrame)
      (bits := bits ∘ afterFrame) (polyAfterFrame.comp hm) (polyAfterFrame.comp hn)
      (polyAfterFrame.comp hi) (PolyCount.length polyFirstFrame) (polyAfterFrame.comp hb))
  simpa only [row, Converter.bitEncode_eq_flatMap, List.flatMap_assoc] using hr

private theorem polyBand (us : List ℕ) {m n i : Word → ℕ} {bits : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hi : PolyCount i) (hb : IsPolyTime bits) :
    IsPolyTime fun x => bitEncode (us.map (T.row (m x) (n x) (bits x) (i x))) := by
  induction us with
  | nil => exact polyConst []
  | cons u us ih => exact polyPack (T.polyRow u hm hn hi hb) ih

private theorem polyBoard {m n : Word → ℕ} {bits : Word → Word}
    (hm : PolyCount m) (hn : PolyCount n) (hb : IsPolyTime bits) :
    IsPolyTime fun x => bitEncode (T.board (m x) (n x) (bits x)) := by
  have hr := Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
    (f := fun x i => bitEncode ((List.range T.height).map (T.row (m x) (n x) (bits x) i))) hm
    (T.polyBand (List.range T.height) (m := m ∘ afterFrame) (n := n ∘ afterFrame)
      (bits := bits ∘ afterFrame) (polyAfterFrame.comp hm) (polyAfterFrame.comp hn)
      (PolyCount.length polyFirstFrame) (polyAfterFrame.comp hb))
  refine polyPack (polyConst (bitEncode T.start)) (polyPack (polyConst (bitEncode T.finish)) ?_)
  simpa only [board, Converter.bitEncode_eq_flatMap, List.flatMap_assoc] using hr

private def yes : OrientalHouseInstance := ((0, 0), (0, 1), [[(0, 4), (1, 0)]])

private theorem yes_ok : WellFormed yes ∧ OrientalHouseFeasible yes := by
  apply Certificate.sound (c := (1, 2, 2, [0, 1, 2], [(0, 0), (0, 1)]))
  simp [Certificate.Accept, yes, Certificate.Closed, Certificate.BoardOK, Certificate.PathOK,
    Certificate.VisitOK, Certificate.All, Certificate.SomeAt, Certificate.ink, Certificate.point,
    Certificate.Move]; grind

/-- Decode the padded header and emit the nested list encoding. -/
private def emit (s : List Bool) := if s.isEmpty then bitEncode yes else
  bitEncode (T.board (count (rest s)).length (count s).length (rest (rest s)))

/-- A fixed stencil realizing the ordered programs on every nonempty array
gives a many-one reduction on all dense SAT inputs. -/
theorem reduction (realize : ∀ m n, 0 < m → 0 < n → ∀ bits,
    (WellFormed (T.board m n bits) ∧ OrientalHouseFeasible (T.board m n bits)) ↔
      Logic.ArraySat m n bits) : Cslib.CookLevin.PolyManyOneRed denseSatDec orientalHouseDec := by
  classical
  refine ⟨T.emit ∘ padDense, isPolyTime_padDense.comp ?_, fun w => ?_⟩
  · have hc : IsPolyTime count := polyScan _ _ _
    have hr : IsPolyTime rest := polyScan _ _ _
    exact polyIte polyIsEmpty (polyConst _) (T.polyBoard (PolyCount.length (hr.comp hc))
      (PolyCount.length hc) (hr.comp hr))
  rw [Bool.eq_iff_iff, Logic.dense_iff]
  cases h : (decodeCNF w).isEmpty
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length h
    let n := w.length / 2
    let m := (decodeCNF w).length
    let bs := paddedBits n (decodeCNF w)
    let t := List.replicate m true ++ false :: bs
    have hp : padDense w = List.replicate n true ++ false :: t := by
      simp only [padDense, h, Bool.false_eq_true, ite_false]; rfl
    have full : (padDense w).isEmpty = false := by simp [hp]
    have eq : T.emit (padDense w) = bitEncode (T.board m n bs) := by
      rw [emit, full, ite_eq_right (by decide), hp, (header n t).1, (header n t).2,
        (header m bs).1, (header m bs).2, List.length_replicate, List.length_replicate]
    simp only [Function.comp_apply, eq, orientalHouseDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact (realize m n hm hn bs).symm
  · have hnil : decodeCNF w = [] := List.isEmpty_iff.mp h
    simp only [Function.comp_apply, padDense, hnil, List.isEmpty_nil, ite_true, emit,
      orientalHouseDec, bitDecode_bitEncode, decide_eq_true_eq, yes_ok, and_self, iff_true]
    exact ⟨fun _ _ => false, fun _ _ => false, fun _ hi => by simp at hi⟩

end Stencil

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
