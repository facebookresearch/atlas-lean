/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.ReplicaGraph
public import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-! # Polynomial-time generation of the replica graph from a dense SAT word -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction

open Cslib.Complexity.DenseSAT DominatingSetPartialGrid.Construction
open BitstringEncoding ComplexityTheory

/-- Expand the order constraints for the `m`-row matrix of width `n` into quartets, then
form the replica graph with three anchors per species and all choices of test replicas. -/
def matrixGraph (n m : ℕ) (bits : List Bool) : LeafPowerRecognitionInstance :=
  replicaGraph (3 * species (symbols n m)) (tests (quartets (symbols n m) (constraints n m bits)))

/-- Encode a single isolated vertex if `w` decodes to the empty formula. Otherwise encode
the matrix graph for the decoded clauses padded to width `w.length / 2`. -/
def reduceDense (w : List Bool) : List Bool :=
  let φ := decodeCNF w
  let n := w.length / 2
  if φ.isEmpty then bitEncode ((1, []) : LeafPowerRecognitionInstance)
  else bitEncode (matrixGraph n φ.length (paddedBits n φ))

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open PolyRaw (fst snd snd_fst snd_snd pair const natAdd natMul boolOp listMap listFlatMap
  cons singleton)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)

private abbrev Word := List Bool
private abbrev MatrixInput := Word × Word × Word

private theorem rawTag : PolyRaw (fun z : List Quartet × Occ => tag z.1 z.2) := by
  have q := (pair (fst (α := List Quartet)) (snd_fst (γ := ℕ) (δ := ℕ))).comp
    (PolyRaw.getD (0, 0, 0, 0))
  have eq (j : ℕ) : PolyRaw (fun z : List Quartet × Occ => decide (z.2.2 = j)) :=
    (pair snd_snd (const j)).comp PolyRaw.natEq
  have h := PolyRaw.ite (eq 0) (q.comp fst) (PolyRaw.ite (eq 1) (q.comp snd_fst)
    (PolyRaw.ite (eq 2) (q.comp (snd.comp snd_fst)) (q.comp (snd.comp snd_snd))))
  exact h.congr fun z => by simp only [tag, decide_eq_true_eq]

private theorem rawShort : PolyRaw short :=
  boolOp Bool.or ((pair snd (const 0)).comp PolyRaw.natEq)
    ((pair snd (const 2)).comp PolyRaw.natEq)

private theorem rawLink : PolyRaw fun z : List Quartet × Occ × Occ => link z.1 z.2.1 z.2.2 := by
  have sx : PolyRaw (fun z : List Quartet × Occ × Occ => short z.2.1) := snd_fst.comp rawShort
  have sy : PolyRaw (fun z : List Quartet × Occ × Occ => short z.2.2) := snd_snd.comp rawShort
  have tx : PolyRaw (fun z : List Quartet × Occ × Occ => tag z.1 z.2.1) :=
    (pair fst snd_fst).comp rawTag
  have ty : PolyRaw (fun z : List Quartet × Occ × Occ => tag z.1 z.2.2) :=
    (pair fst snd_snd).comp rawTag
  have es : PolyRaw (fun z : List Quartet × Occ × Occ => (z.2.1.1, z.2.2.1)) :=
    pair (snd_fst.comp fst) (snd_snd.comp fst)
  have matchSlot : PolyRaw (fun z : List Quartet × Occ × Occ => decide (z.2.2.2 = z.2.1.2 + 1)) :=
    (pair (snd_snd.comp snd) (natAdd (snd_fst.comp snd) (const 1))).comp PolyRaw.natEq
  exact boolOp Bool.or (boolOp Bool.or (boolOp Bool.or ((pair tx ty).comp PolyRaw.natEq)
    (boolOp Bool.and sx sy)) (boolOp Bool.and (es.comp PolyRaw.natLt) sy))
    (boolOp Bool.and (boolOp Bool.and (es.comp PolyRaw.natEq) sx) matchSlot)

private theorem rawNumber : PolyRaw fun z : ℕ × Occ => number z.1 z.2 :=
  natAdd (natAdd fst (natMul (const 4) snd_fst)) snd_snd

private theorem rawOccurrences : PolyRaw occurrences := by
  exact listFlatMap (f := fun (_ : List Quartet) i => (List.range 4).map (Prod.mk i))
    PolyRaw.rangeLength (listMap (f := fun (z : List Quartet × ℕ) j => (z.2, j))
      (const (List.range 4)) (pair (fst.comp snd) snd))

private abbrev GraphInput := ℕ × List Quartet

private def edge (z : GraphInput) (x y : Occ) : List (ℕ × ℕ) :=
  if decide (number z.1 x < number z.1 y) && link z.2 x y then [(number z.1 x, number z.1 y)]
  else []

private theorem rawEdge : PolyRaw fun z : (GraphInput × Occ) × Occ => edge z.1.1 z.1.2 z.2 := by
  have hA : PolyRaw (fun z : (GraphInput × Occ) × Occ => z.1.1.1) := fst.comp (fst.comp fst)
  have hx := (pair hA (fst.comp snd)).comp rawNumber
  have hy := (pair hA snd).comp rawNumber
  have hl : PolyRaw (fun z : (GraphInput × Occ) × Occ => link z.1.1.2 z.1.2 z.2) :=
    (pair (fst.comp (fst.comp snd)) (pair (fst.comp snd) snd)).comp rawLink
  exact PolyRaw.ite (boolOp Bool.and ((pair hx hy).comp PolyRaw.natLt) hl)
    (singleton (pair hx hy)) PolyRaw.nil

private theorem rawGraph : PolyRaw (fun z : GraphInput => replicaGraph z.1 z.2) := by
  have hr : PolyRaw (fun z : GraphInput × Occ =>
      (tag z.1.2 z.2, number z.1.1 z.2) :: (occurrences z.1.2).flatMap (edge z.1 z.2)) :=
    cons (pair ((pair (fst.comp snd) snd).comp rawTag) ((pair (fst.comp fst) snd).comp rawNumber))
      (listFlatMap (f := fun z : GraphInput × Occ => edge z.1 z.2)
        ((fst.comp snd).comp rawOccurrences) rawEdge)
  exact pair (natAdd fst (natMul (const 4) (snd.comp PolyRaw.length)))
    (listFlatMap (f := fun (z : GraphInput) x => (tag z.2 x, number z.1 x) ::
      (occurrences z.2).flatMap (edge z x)) (snd.comp rawOccurrences) hr)

private theorem rawTests : PolyRaw tests := by
  let row (q : Quartet) (a b c d : ℕ) : Quartet :=
    (replica q.1 a, replica q.2.1 b, replica q.2.2.1 c, replica q.2.2.2 d)
  let R := List.range 3
  let X := ((Quartet × ℕ) × ℕ) × ℕ
  have hq : PolyRaw (fun z : X × ℕ => z.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have h : PolyRaw (fun z : X × ℕ => row z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2) := by
    have ha : PolyRaw (fun z : X × ℕ => z.1.1.1.2) := fst.comp (fst.comp (fst.comp snd))
    have hb : PolyRaw (fun z : X × ℕ => z.1.1.2) := fst.comp (fst.comp snd)
    have hc : PolyRaw (fun z : X × ℕ => z.1.2) := fst.comp snd
    exact pair (natAdd (natMul (const 3) (hq.comp fst)) ha)
      (pair (natAdd (natMul (const 3) (hq.comp snd_fst)) hb)
        (pair (natAdd (natMul (const 3) (hq.comp (snd.comp snd_fst))) hc)
          (natAdd (natMul (const 3) (hq.comp (snd.comp snd_snd))) snd)))
  let ds (q : Quartet) (a b c : ℕ) := R.map (row q a b c)
  let cs (q : Quartet) (a b : ℕ) := R.flatMap (ds q a b)
  let bs (q : Quartet) (a : ℕ) := R.flatMap (cs q a)
  let expand (q : Quartet) := R.flatMap (bs q)
  have hd := listMap (f := fun z : X => row z.1.1.1 z.1.1.2 z.1.2 z.2) (const R) h
  have hc := listFlatMap (f := fun z : (Quartet × ℕ) × ℕ => ds z.1.1 z.1.2 z.2) (const R) hd
  have hb := listFlatMap (f := fun z : Quartet × ℕ => cs z.1 z.2) (const R) hc
  have ha := listFlatMap (f := bs) (const R) hb
  exact listFlatMap (f := fun (_ : List Quartet) => expand) PolyRaw.id (snd.comp ha)

private theorem rawLeft : PolyRaw left := natAdd (const 2) (natMul (const 2) PolyRaw.id)

private theorem rawRight : PolyRaw right := rawLeft.comp PolyRaw.succ

private theorem rawQuartets : PolyRaw (fun z : Word × List Triple => quartets z.1.length z.2) := by
  let orient (i : ℕ) : Quartet := (0, left i, right i, 1)
  let separate (i j : ℕ) : List Quartet :=
    if i < j then [(left i, right i, left j, right j)] else []
  let exclude (t : Triple) : Quartet := (left t.2.1, left t.2.2, left t.1, right t.1)
  have ho : PolyRaw orient := pair (const 0) (pair rawLeft (pair rawRight (const 1)))
  have he : PolyRaw exclude := pair (snd_fst.comp rawLeft)
    (pair (snd_snd.comp rawLeft) (pair (fst.comp rawLeft) (fst.comp rawRight)))
  have hs : PolyRaw (fun z : ℕ × ℕ => separate z.1 z.2) := by
    have hq : PolyRaw (fun z : ℕ × ℕ => (left z.1, right z.1, left z.2, right z.2)) :=
      pair (fst.comp rawLeft)
        (pair (fst.comp rawRight) (pair (snd.comp rawLeft) (snd.comp rawRight)))
    exact (PolyRaw.ite PolyRaw.natLt (singleton hq) PolyRaw.nil).congr fun z => by
      simp only [separate, decide_eq_true_eq]
  have hr : PolyRaw (fun z : Word × List Triple => List.range z.1.length) :=
    fst.comp PolyRaw.rangeLength
  have hp := listFlatMap (f := fun z : (Word × List Triple) × ℕ => separate z.2)
    (fst.comp hr) ((pair (fst.comp snd) snd).comp hs)
  have hps := listFlatMap (f := fun (z : Word × List Triple) i =>
    (List.range z.1.length).flatMap (separate i)) hr hp
  exact ((listMap (f := fun (_ : Word × List Triple) => orient) hr (snd.comp ho)).append hps).append
    (listMap (f := fun (_ : Word × List Triple) => exclude) snd (snd.comp he))

private def columns (z : MatrixInput) := z.1 ++ z.1 ++ [false]

private def ticks (z : MatrixInput) :=
  [false, false] ++ z.1 ++ z.1 ++ z.2.1.flatMap (fun _ => columns z)

private theorem rawColumns : PolyRaw columns := (fst.append fst).append (const [false])

private theorem rawTicks : PolyRaw ticks :=
  (((const [false, false]).append fst).append fst).append
    (listFlatMap (f := fun (z : MatrixInput) (_ : Bool) => columns z) snd_fst (fst.comp rawColumns))

private theorem columns_length (z : MatrixInput) : (columns z).length = 2 * z.1.length + 1 := by
  simp [columns, two_mul, Nat.add_assoc]

private theorem ticks_length (z : MatrixInput) :
    (ticks z).length = symbols z.1.length z.2.1.length := by
  simp only [ticks, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, columns_length, symbols]
  omega

private theorem rawOpposite : PolyRaw opposite :=
  cons (pair rawLeft (pair (const 0) rawRight)) (singleton (pair rawRight (pair (const 0) rawLeft)))

private abbrev CellInput := (MatrixInput × ℕ) × ℕ

private theorem rawCell : PolyRaw (fun z : CellInput =>
    cell z.1.1.1.length z.1.1.2.2 z.1.2 z.2) := by
  let i := fun z : CellInput => z.1.2
  let j := fun z : CellInput => z.2
  let c := fun z : CellInput => 2 * z.1.1.1.length
  have hi : PolyRaw i := fst.comp snd
  have hj : PolyRaw j := snd
  have hc : PolyRaw c := natMul (const 2) (fst.comp (fst.comp (fst.comp PolyRaw.length)))
  have hbits : PolyRaw (fun z : CellInput => z.1.1.2.2) := fst.comp (fst.comp snd_snd)
  have hbit := (pair hbits (natAdd (natMul hi hc) hj)).comp (PolyRaw.getD false)
  have hlt := (pair hj hc).comp PolyRaw.natLt
  have hm := PolyRaw.ite (boolOp Bool.and hlt hbit) (natAdd (const 2) hj) (const 1)
  have hn : PolyRaw (fun z : CellInput => nextCol z.1.1.1.length z.2) :=
    (PolyRaw.ite hlt (natAdd hj (const 1)) (const 0)).congr fun z => by
      simp only [nextCol, j, c, decide_eq_true_eq]
  have hbase := natAdd (natAdd (const 2) hc) (natMul hi (natAdd hc (const 1)))
  have hx := natAdd hbase hj
  exact cons (pair (const 0) (pair hx hm)) (singleton (pair hx (pair (const 0) (natAdd hbase hn))))

private theorem rawConstraints : PolyRaw (fun z : MatrixInput =>
    constraints z.1.length z.2.1.length z.2.2) := by
  have hr : PolyRaw (fun z : MatrixInput => List.range (2 * z.1.length + 1)) :=
    (rawColumns.comp PolyRaw.rangeLength).congr fun z => by rw [columns_length]
  have hrow := listFlatMap (f := fun z : MatrixInput × ℕ => cell z.1.1.length z.1.2.2 z.2)
    (fst.comp hr) rawCell
  have hrows := listFlatMap (f := fun (z : MatrixInput) i =>
    (List.range (2 * z.1.length + 1)).flatMap (cell z.1.length z.2.2 i))
    (snd_fst.comp PolyRaw.rangeLength) hrow
  exact (listFlatMap (f := fun (_ : MatrixInput) => opposite) (fst.comp PolyRaw.rangeLength)
    (snd.comp rawOpposite)).append hrows

private theorem rawMatrix : PolyRaw (fun z : MatrixInput =>
    matrixGraph z.1.length z.2.1.length z.2.2) := by
  have hts := ((pair rawTicks rawConstraints).comp rawQuartets).comp rawTests
  have ha := natMul (const 3) (rawTicks.comp (PolyRaw.length.comp rawLeft))
  refine ((pair ha hts).comp rawGraph).congr fun z => ?_
  simp only [matrixGraph, ticks_length, species, left]

-- A scan either copies the initial run of true bits or keeps only the part after the first
-- false bit. The run itself, not an unbounded binary integer, supplies each loop's ticks.
private def readPart (suffix : Bool) (start : Bool) : Word → Word :=
  scan (fun before b => (before && b,
    if suffix then (if before then [] else [b]) else (if before && b then [b] else [])))
    (fun _ => []) start

private theorem readPart_spec (suffix : Bool) (n : ℕ) (rest : Word) :
    readPart suffix true (List.replicate n true ++ false :: rest) =
      if suffix then rest else List.replicate n true := by
  have after (w : Word) : readPart suffix false w = if suffix then w else [] := by
    induction w with
    | nil => cases suffix <;> rfl
    | cons b w ih =>
      cases suffix
      · exact ih
      · exact congrArg (b :: ·) ih
  induction n with
  | zero => cases suffix <;> exact after rest
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    cases suffix
    · exact congrArg (true :: ·) ih
    · exact ih

private def inputMatrix (w : Word) : MatrixInput :=
  (readPart false true w, readPart false true (readPart true true w),
    readPart true true (readPart true true w))

private theorem rawInput : PolyRaw inputMatrix := by
  have h (s : Bool) : PolyRaw (readPart s true) := by
    apply PolyRaw.of_bits
    unfold readPart
    exact polyScan _ _ _
  exact pair (h false) (pair ((h true).comp (h false)) ((h true).comp (h true)))

private theorem polyPadded (yes : Word) (g : ℕ → ℕ → Word → Word)
    (hg : IsPolyTime (fun z : MatrixInput => g z.1.length z.2.1.length z.2.2)) :
    IsPolyTime (fun w : Word => if (decodeCNF w).isEmpty then yes else
      g (w.length / 2) (decodeCNF w).length (paddedBits (w.length / 2) (decodeCNF w))) := by
  let emit := fun w : Word => if w.isEmpty then yes else
    g (inputMatrix w).1.length (inputMatrix w).2.1.length (inputMatrix w).2.2
  have hp : IsPolyTime emit := polyIte polyIsEmpty (polyConst yes) (rawInput.isPolyTime.comp hg)
  have he : (fun w : Word => if (decodeCNF w).isEmpty then yes else
      g (w.length / 2) (decodeCNF w).length (paddedBits (w.length / 2) (decodeCNF w))) =
      emit ∘ DominatingSetPartialGrid.PadDense.padDense := by
    funext w
    cases h : (decodeCNF w).isEmpty <;>
      simp [DominatingSetPartialGrid.PadDense.padDense, h, emit, inputMatrix, readPart_spec]
  rw [he]
  exact DominatingSetPartialGrid.PadDense.isPolyTime_padDense.comp hp

/-- The dense reduction is polynomial-time on every bit string, by `isPolyTime_padDense`
and the raw list operations on its unary headers. -/
theorem poly_reduceDense : IsPolyTime reduceDense :=
  polyPadded (bitEncode ((1, []) : LeafPowerRecognitionInstance))
    (fun n m bits => bitEncode (matrixGraph n m bits)) (rawMatrix.isPolyTime.comp polyEncode)

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction
