/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Construction
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# The instance is written in polynomial time

The input is a string `1^n 0 1^m 0 b` with the numbers `n` of variables and `m` of clauses in unary
and the incidence bits `b` of the clauses with the `2 * n` literals, clause by clause.
`writeInstance` maps it to the encoding of the instance `cellInstance m n`, and `polyWriteInstance`
shows that this map is polynomial-time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Reading the input -/

/- A string of zeros of the same length as the first block of ones. -/
def leadOnes : List Bool → List Bool :=
  scan (fun q b : Bool => (q && b, if q && b then [false] else [])) (fun _ => []) true

/- The string after the first zero. -/
def afterZero : List Bool → List Bool :=
  scan (fun q b : Bool => (q && b, if q then [] else [b])) (fun _ => []) true

theorem leadOnes_eq (n : ℕ) (r : List Bool) :
    leadOnes (List.replicate n true ++ false :: r) = List.replicate n false := by
  have h : ∀ r : List Bool, scan (fun q b : Bool => (q && b, if q && b then [false] else []))
      (fun _ => []) false r = [] := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan] using ih
  unfold leadOnes
  induction n with
  | zero => simpa [scan] using h r
  | succ n ih => simpa [List.replicate_succ, scan] using ih

theorem afterZero_eq (n : ℕ) (r : List Bool) :
    afterZero (List.replicate n true ++ false :: r) = r := by
  have h : ∀ r : List Bool, scan (fun q b : Bool => (q && b, if q then [] else [b]))
      (fun _ => []) false r = r := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan] using ih
  unfold afterZero
  induction n with
  | zero => simp [scan, h]
  | succ n ih => simpa [List.replicate_succ, scan] using ih

/- The number of variables of an input. -/
def numVars (z : List Bool) : ℕ := (leadOnes z).length

/- The number of clauses of an input. -/
def numClauses (z : List Bool) : ℕ := (leadOnes (afterZero z)).length

/- The incidence bit of the clause `i` and the literal `c` of an input. -/
def inputBit (z : List Bool) (i c : ℕ) : Bool :=
  (List.tail^[i * (2 * numVars z) + c] (afterZero (afterZero z))).headD false

private theorem iterate_tail (l : List Bool) (k : ℕ) : List.tail^[k] l = l.drop k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, List.drop_tail]

theorem inputBit_eq (z : List Bool) (i c : ℕ) :
    inputBit z i c = (afterZero (afterZero z)).getD (i * (2 * numVars z) + c) false := by
  rw [inputBit, iterate_tail, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

private theorem polyLeadOnes : IsPolyTime leadOnes := polyScan _ _ _

private theorem polyAfterZero : IsPolyTime afterZero := polyScan _ _ _

/-! ### Counts and tests -/

private theorem count_comp {n : List Bool → ℕ} {f : List Bool → List Bool} (hn : PolyCount n)
    (hf : IsPolyTime f) : PolyCount fun x => n (f x) :=
  IsPolyTime.comp hf hn

private theorem count_pred {n : List Bool → ℕ} (hn : PolyCount n) :
    PolyCount fun x => n x - 1 := by
  have h := IsPolyTime.comp hn polyTail
  simpa [PolyCount, Function.comp_def] using h

private theorem polyNumVars : PolyCount numVars := PolyCount.length polyLeadOnes

private theorem polyNumClauses : PolyCount numClauses :=
  PolyCount.length (polyAfterZero.comp polyLeadOnes)

private theorem polyOdd {n : List Bool → ℕ} (hn : PolyCount n) :
    IsPolyTime fun x => decide (n x % 2 = 1) := by
  have h : ∀ (k : ℕ) (q : Bool), scan (fun q _ : Bool => (!q, ([] : List Bool))) (fun q => [q]) q
      (List.replicate k false) = [q ^^ decide (k % 2 = 1)] := by
    intro k
    induction k with
    | zero => intro q; simp [scan]
    | succ k ih =>
      intro q
      simp only [List.replicate_succ, scan, ih, List.nil_append]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · cases q <;> simp [hk, Nat.succ_mod_two_eq_one_iff]
      · cases q <;> simp [hk, Nat.succ_mod_two_eq_one_iff]
  have := polyHead (IsPolyTime.comp hn
    (polyScan (fun q _ : Bool => (!q, ([] : List Bool))) (fun q => [q]) false))
  simpa [Function.comp_def, h] using this

private theorem polyVtx {N X Y : List Bool → ℕ} (hN : PolyCount N) (hX : PolyCount X)
    (hY : PolyCount Y) (a : ℕ) : PolyCount fun s => vtx (N s) (X s) (Y s) a := by
  unfold vtx
  exact (((hX.mul (((PolyCount.const 2).mul hN).add (PolyCount.const 2))).add hY).mul
    (PolyCount.const 77)).add (PolyCount.const a)

/-! ### Writing the edges of a cell -/

private theorem polyEdge {u v : List Bool → ℕ} (hu : PolyCount u) (hv : PolyCount v) :
    IsPolyTime fun s => bitEncode (u s, v s) :=
  polyPack hu.binary hv.binary

private theorem polyCons {α : Type} [BitstringEncoding α] {f : List Bool → α}
    {g : List Bool → List α} (hf : IsPolyTime fun s => bitEncode (f s))
    (hg : IsPolyTime fun s => bitEncode (g s)) : IsPolyTime fun s => bitEncode (f s :: g s) :=
  polyPack hf hg

private theorem polyShifted {N X Y : List Bool → ℕ} (hN : PolyCount N) (hX : PolyCount X)
    (hY : PolyCount Y) (E : List (ℕ × ℕ)) : IsPolyTime fun s =>
      bitEncode (E.map fun e => (vtx (N s) (X s) (Y s) e.1, vtx (N s) (X s) (Y s) e.2)) := by
  induction E with
  | nil => exact polyConst _
  | cons e E ih => exact polyCons (polyEdge (polyVtx hN hX hY _) (polyVtx hN hX hY _)) ih

private theorem polyCellEdges {M N X Y : List Bool → ℕ} {B : List Bool → Bool} (hM : PolyCount M)
    (hN : PolyCount N) (hX : PolyCount X) (hY : PolyCount Y) (hB : IsPolyTime B) :
    IsPolyTime fun s => bitEncode ((cellAt (M s) (N s) (fun _ _ => B s) (X s) (Y s)).edges.map
      fun e => (vtx (N s) (X s) (Y s) e.1, vtx (N s) (X s) (Y s) e.2)) := by
  have hc := fun c : Cell => polyShifted hN hX hY c.edges
  have t1 := (hX.add (PolyCount.const 1)).le hM
  have t2 := hY.eq (PolyCount.const 0)
  have t3 := hY.eq (((PolyCount.const 2).mul hN).add (PolyCount.const 1))
  have t4 := polyOdd hY
  have h := polyIte t1
    (polyIte t2 (hc .bottom)
      (polyIte t3 (hc .top) (polyIte hB (hc (.tile true)) (hc (.tile false)))))
    (polyIte t2 (hc .blank) (polyIte t3 (hc .blank) (polyIte t4 (hc .lower) (hc .upper))))
  convert h using 2 with s
  simp only [decide_eq_true_eq]
  unfold cellAt
  by_cases h1 : X s < M s
  · rw [ite_eq_left h1, ite_eq_left (show X s + 1 ≤ M s from h1)]
    split_ifs with h2 h3 h4
    · rfl
    · rfl
    · rw [h4]
    · rw [Bool.not_eq_true] at h4
      rw [h4]
  · rw [ite_eq_right h1, ite_eq_right (show ¬X s + 1 ≤ M s from h1)]
    split_ifs <;> first | rfl | tauto

private theorem polyBlock {M N X Y : List Bool → ℕ} {B : List Bool → Bool} (hM : PolyCount M)
    (hN : PolyCount N) (hX : PolyCount X) (hY : PolyCount Y) (hB : IsPolyTime B) :
    IsPolyTime fun s => bitEncode (cellBlock (M s) (N s) (fun _ _ => B s) (X s) (Y s)) := by
  have hN2 := (PolyCount.const 2).mul hN
  have t1 := (hX.add (PolyCount.const 1)).le hM
  have t2 := (PolyCount.const 1).le hY
  have t3 := hY.le hN2
  have t4 := hX.eq hM
  have t5 := polyOdd hY
  have t6 := (hY.add (PolyCount.const 1)).le hN2
  have he := polyIte (IsPolyTime.combine and t1 (IsPolyTime.combine and t2 t3))
    (polyCons (polyEdge (polyVtx hN hX hY 2) (polyVtx hN (hX.add (PolyCount.const 1)) hY 3))
      (polyConst (bitEncode ([] : List (ℕ × ℕ))))) (polyConst (bitEncode ([] : List (ℕ × ℕ))))
  have hn := polyIte (IsPolyTime.combine or (IsPolyTime.combine and t1 t3)
      (IsPolyTime.combine and t4 (IsPolyTime.combine and t5 t6)))
    (polyCons (polyEdge (polyVtx hN hX hY 0) (polyVtx hN hX (hY.add (PolyCount.const 1)) 1))
      (polyConst (bitEncode ([] : List (ℕ × ℕ))))) (polyConst (bitEncode ([] : List (ℕ × ℕ))))
  have h := polyAppend (polyCellEdges hM hN hX hY hB) (polyAppend he hn)
  convert h using 2 with s
  rw [cellBlock, PolyTime.bitEncode_append, PolyTime.bitEncode_append]
  have e1 : (decide (X s + 1 ≤ M s) && (decide (1 ≤ Y s) && decide (Y s ≤ 2 * N s))) = true ↔
      EastLink (M s) (N s) (X s) (Y s) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, EastLink]
    rfl
  have e2 : ((decide (X s + 1 ≤ M s) && decide (Y s ≤ 2 * N s)) ||
      (decide (X s = M s) && (decide (Y s % 2 = 1) && decide (Y s + 1 ≤ 2 * N s)))) = true ↔
      NorthLink (M s) (N s) (X s) (Y s) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, NorthLink]
    rfl
  simp only [e1, e2]
  congr 2
  · split_ifs <;> rfl
  · split_ifs <;> rfl

private theorem polyInputBit {z : List Bool → List Bool} {i c : List Bool → ℕ} (hz : IsPolyTime z)
    (hi : PolyCount i) (hc : PolyCount c) : IsPolyTime fun s => inputBit (z s) (i s) (c s) :=
  polyHead (polyCountIterate polyTail (fun u => by simp)
    ((hi.mul ((PolyCount.const 2).mul (count_comp polyNumVars hz))).add hc)
    ((hz.comp polyAfterZero).comp polyAfterZero))

private theorem bitEncode_flatMap {α β : Type} [BitstringEncoding β] (l : List α)
    (f : α → List β) : bitEncode (l.flatMap f) = l.flatMap fun a => bitEncode (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_cons, PolyTime.bitEncode_append, ih]

/-! ### Writing the instance -/

/- The encoding of the instance of an input. -/
def writeInstance (z : List Bool) : List Bool :=
  bitEncode (cellInstance (numClauses z) (numVars z) (inputBit z))

theorem polyWriteInstance : IsPolyTime writeInstance := by
  have hz : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have hX : PolyCount fun s => (firstFrame (afterFrame s)).length :=
    PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hY : PolyCount fun s => (firstFrame s).length := PolyCount.length polyFirstFrame
  have hblock : IsPolyTime fun s => bitEncode (cellBlock (numClauses (afterFrame (afterFrame s)))
      (numVars (afterFrame (afterFrame s))) (inputBit (afterFrame (afterFrame s)))
      (firstFrame (afterFrame s)).length (firstFrame s).length) := by
    have := polyBlock (count_comp polyNumClauses hz) (count_comp polyNumVars hz) hX hY
      (polyInputBit hz hX (count_pred hY))
    exact this
  have hrow : IsPolyTime fun s =>
      (List.range (2 * numVars (afterFrame s) + 2)).flatMap fun Y =>
        bitEncode (cellBlock (numClauses (afterFrame s)) (numVars (afterFrame s))
          (inputBit (afterFrame s)) (firstFrame s).length Y) :=
    polyFlatMapRange (n := fun s => 2 * numVars (afterFrame s) + 2)
      (f := fun s Y => bitEncode (cellBlock (numClauses (afterFrame s)) (numVars (afterFrame s))
        (inputBit (afterFrame s)) (firstFrame s).length Y))
      (((PolyCount.const 2).mul (count_comp polyNumVars polyAfterFrame)).add (PolyCount.const 2))
      hblock
  have hedges : IsPolyTime fun z => (List.range (numClauses z + 1)).flatMap fun X =>
      (List.range (2 * numVars z + 2)).flatMap fun Y =>
        bitEncode (cellBlock (numClauses z) (numVars z) (inputBit z) X Y) :=
    polyFlatMapRange (n := fun z => numClauses z + 1)
      (f := fun z X => (List.range (2 * numVars z + 2)).flatMap fun Y =>
        bitEncode (cellBlock (numClauses z) (numVars z) (inputBit z) X Y))
      (polyNumClauses.add (PolyCount.const 1)) hrow
  have hcount : PolyCount fun z => vertexCount (numClauses z) (numVars z) :=
    ((polyNumClauses.add (PolyCount.const 1)).mul
      (((PolyCount.const 2).mul polyNumVars).add (PolyCount.const 2))).mul (PolyCount.const 77)
  have h := polyPack hcount.binary hedges
  convert h using 2 with z
  rw [writeInstance, cellInstance, PolyTime.bitEncode_pair, edgeList, bitEncode_flatMap]
  simp only [bitEncode_flatMap]

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
