/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ReedSolomonErrorsErasures
public import CSLibExt.Computability.Decidability.RAMMachines
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Cubic-time Reed–Solomon decoding with errors and erasures

On distinct evaluation points in a labeled finite field, a fixed RAM program recovers the message
coefficients whenever twice the number of errors plus the number of erasures is at most `n - k`,
for dimension `k ≤ n`. It halts within `2571 * (n + 1)^3` steps even without this radius bound.

## References

* [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*
  (§14.2, Theorems 14.2.1–14.2.2, p. 292)][guruswami2025coding].
-/

open Cslib.Decidability

namespace Cslib.CodingTheory.ReedSolomon

-- Registers 0–4 hold the word length, dimension, field order, saved-input pointer and unit label.
-- Variables use 5–99, address arithmetic uses 100, and nested loops count down from register 110.
private abbrev Var := Fin 95
private def v (i : Var) : RAMAddr := .dir (5 + i.val)
private abbrev lit := RAMAddr.imm

private inductive Op where
  | set (dst : Var) (a : RAMAddr)
  | add (dst : Var) (a b : RAMAddr)
  | sub (dst : Var) (a b : RAMAddr)
  | peek (dst : Var) (addr : RAMAddr)
  | poke (addr a : RAMAddr)

private def Op.code : Op → List RAMInstr
  | .set d a => [.load a, .store (.dir (5 + d.val))]
  | .add d a b => [.load a, .add b, .store (.dir (5 + d.val))]
  | .sub d a b => [.load a, .sub b, .store (.dir (5 + d.val))]
  | .peek d a => [.load a, .store (.dir 100), .load (.ind 100), .store (.dir (5 + d.val))]
  | .poke addr a => [.load addr, .sub (.imm 128), .add (.imm 128), .store (.dir 100),
      .load a, .store (.ind 100)]

private inductive Cmd where
  | skip
  | atom (op : Op)
  | seq (a b : Cmd)
  | cond (test : RAMAddr) (onZero onNonzero : Cmd)
  | forLength (body : Cmd)

private def Cmd.size : Cmd → ℕ
  | .skip => 0
  | .atom op => op.code.length
  | .seq a b => a.size + b.size
  | .cond _ z nz => 3 + nz.size + z.size
  | .forLength b => 9 + b.size

private def Cmd.compile (c : Cmd) (pc counter : ℕ) : List RAMInstr :=
  match c with
  | .skip => []
  | .atom op => op.code
  | .seq a b => a.compile pc counter ++ b.compile (pc + a.size) counter
  | .cond test z nz => [.load test, .jz (pc + 3 + nz.size)] ++
      nz.compile (pc + 2) counter ++ [.jump (pc + c.size)] ++
      z.compile (pc + 3 + nz.size) counter
  | .forLength body => [.load (.dir 0), .add (.imm 1), .store (.dir counter),
      .load (.dir counter), .jz (pc + c.size)] ++ body.compile (pc + 5) (counter + 1) ++
      [.load (.dir counter), .sub (.imm 1), .store (.dir counter), .jump (pc + 3)]

private def seqs (cs : List Cmd) : Cmd := cs.foldr Cmd.seq .skip
private def setR (d : Var) (a : RAMAddr) : Cmd := .atom (.set d a)
private def addR (d : Var) (a b : RAMAddr) : Cmd := .atom (.add d a b)
private def subR (d : Var) (a b : RAMAddr) : Cmd := .atom (.sub d a b)
private def peek (d : Var) (a : RAMAddr) : Cmd := .atom (.peek d a)
private def poke (a b : RAMAddr) : Cmd := .atom (.poke a b)
private def inc (d : Var) : Cmd := addR d (v d) (lit 1)

-- Save the low input words before using the corresponding registers as scratch. Recover the zero
-- label from row 0 of the field table: the column for the additive inverse gives x + (-x).
private def setup : List RAMInstr :=
  [.load (.dir 0), .add (.dir 0), .add (.dir 2), .add (.imm 4), .store (.dir 3),
   .load (.ind 3), .add (.dir 2), .add (.dir 2), .add (.imm 130), .store (.dir 3)] ++
  (List.range 128).flatMap (fun j => [.load (.dir j), .store (.ind 3), .load (.dir 3),
    .add (.imm 1), .store (.dir 3)]) ++
  [.load (.dir 3), .sub (.imm 128), .store (.dir 3),
   .load (.dir 0), .add (.dir 0), .add (.imm 5), .store (.dir 1), .load (.ind 1),
   .store (.dir 1), .load (.ind 1), .add (.dir 1), .add (.imm 2), .store (.dir 1),
   .load (.ind 1), .store (.dir 5), .load (.dir 3), .add (.imm 3), .store (.dir 6),
   .load (.dir 5), .store (.ind 6), .load (.dir 3), .add (.imm 1), .store (.dir 6),
   .load (.ind 6), .store (.dir 1)]

private abbrev ifLt (a b : RAMAddr) (yes no : Cmd) : Cmd :=
  seqs [subR 93 b a, .cond (v 93) no yes]

private def ifEq (a b : RAMAddr) (yes no : Cmd) : Cmd :=
  seqs [subR 93 a b, subR 94 b a, addR 93 (v 93) (v 94), .cond (v 93) yes no]

private def scan (i : Var) (body : Cmd) : Cmd :=
  seqs [setR i (lit 0), .forLength (seqs [body, inc i])]

-- Low input words were copied during setup; all higher addresses remain in their original places.
private def fromInput (dst : Var) (addr : RAMAddr) : Cmd :=
  ifLt addr (lit 128) (seqs [addR 90 (.dir 3) addr, peek dst (v 90)]) (peek dst addr)

private def getAt (dst : Var) (base idx : RAMAddr) : Cmd :=
  seqs [addR 89 base idx, peek dst (v 89)]

private def putAt (base idx value : RAMAddr) : Cmd :=
  seqs [addR 89 base idx, poke (v 89) value]

-- Field op 0, 1, 2, 3 is negation, inverse, addition, multiplication, respectively.
private def fieldOp (op : Fin 4) (dst : Var) (a : RAMAddr) (b : RAMAddr := lit 0) : Cmd :=
  seqs [addR 85 (v 2) a, fromInput 86 (v 85),
    match op.val with
    | 0 => .skip
    | 1 => inc 86
    | 2 => seqs [addR 86 (v 86) (lit 2), addR 86 (v 86) b]
    | _ => seqs [addR 86 (v 86) (lit 2), addR 86 (v 86) (.dir 2), addR 86 (v 86) b],
    fromInput dst (v 86)]

private def minusF (dst : Var) (x y : RAMAddr) : Cmd :=
  seqs [fieldOp 0 84 y, fieldOp 2 dst x (v 84)]

-- Frame-relative regions: output (3), row pointers (4), pivot pointers (5), solution (6), matrix
-- rows (7). Only pointers and loop indices are natural numbers; field zeros use the supplied label.
private def prepareWorkspace : Cmd := seqs [
  addR 2 (.dir 0) (.dir 0), addR 2 (v 2) (lit 5), addR 8 (.dir 0) (lit 1),
  addR 3 (.dir 3) (lit 128), addR 4 (v 3) (v 8), addR 5 (v 4) (v 8),
  addR 6 (v 5) (v 8), addR 7 (v 6) (v 8), addR 13 (.dir 0) (lit 5), setR 9 (lit 0),
  scan 14 (ifLt (v 14) (.dir 0) (seqs [addR 15 (v 13) (v 14), fromInput 16 (v 15),
    ifLt (v 16) (.dir 2) (inc 9) .skip]) .skip),
  subR 17 (v 9) (.dir 1), setR 10 (lit 0),
  .forLength (ifLt (lit 1) (v 17) (seqs [subR 17 (v 17) (lit 2), inc 10]) .skip),
  addR 12 (.dir 1) (v 10), addR 11 (v 12) (v 10)]

-- One affine row is [1,x,... | -w,-wx,... | w x^e]. Erased points give the zero equation.
private def makeRows : Cmd := seqs [setR 18 (v 7), scan 14 (seqs [
  putAt (v 4) (v 14) (v 18), putAt (v 5) (v 14) (lit 0),
  scan 19 (putAt (v 18) (v 19) (v 0)),
  ifLt (v 14) (.dir 0) (seqs [addR 15 (v 13) (v 14), fromInput 16 (v 15),
    ifLt (v 16) (.dir 2) (seqs [addR 15 (v 14) (lit 5), fromInput 20 (v 15),
      setR 21 (.dir 4), scan 19 (ifLt (v 19) (v 12)
        (seqs [putAt (v 18) (v 19) (v 21), fieldOp 3 21 (v 21) (v 20)]) .skip),
      setR 21 (v 16), scan 19 (ifLt (v 19) (v 10) (seqs [addR 22 (v 12) (v 19),
        fieldOp 0 23 (v 21), putAt (v 18) (v 22) (v 23), fieldOp 3 21 (v 21) (v 20)]) .skip),
      putAt (v 18) (v 11) (v 21)]) .skip]) .skip, addR 18 (v 18) (v 8)])]

-- Logical row r ranges from 0 to n; swapping two pointers leaves the pivot rows in place in memory.
private def pivotStep : Cmd := seqs [setR 26 (lit 0), scan 27 (ifLt (v 27) (v 24) .skip
  (.cond (v 26) (seqs [getAt 28 (v 4) (v 27), getAt 29 (v 28) (v 25),
    ifEq (v 29) (v 0) .skip (seqs [setR 26 (v 28), setR 30 (v 27), fieldOp 1 31 (v 29)])])
    .skip)),
  .cond (v 26) .skip (seqs [getAt 28 (v 4) (v 24), putAt (v 4) (v 30) (v 28),
    putAt (v 4) (v 24) (v 26), putAt (v 5) (v 25) (v 26),
    scan 27 (seqs [getAt 28 (v 4) (v 27), ifEq (v 28) (v 26) .skip (seqs [
      getAt 29 (v 28) (v 25), fieldOp 3 32 (v 29) (v 31),
      ifEq (v 32) (v 0) .skip (scan 33 (seqs [getAt 34 (v 26) (v 33),
        fieldOp 3 35 (v 32) (v 34), getAt 36 (v 28) (v 33), minusF 36 (v 36) (v 35),
        putAt (v 28) (v 33) (v 36)]))])]), inc 24])]

private def solveRows : Cmd := seqs [setR 24 (lit 0), scan 25 (ifLt (v 25) (v 11) pivotStep .skip),
  scan 25 (seqs [getAt 26 (v 5) (v 25), .cond (v 26) (setR 37 (v 0)) (seqs [
    getAt 37 (v 26) (v 11), getAt 38 (v 26) (v 25), fieldOp 1 38 (v 38),
    fieldOp 3 37 (v 37) (v 38)]), putAt (v 6) (v 25) (v 37)])]

-- Descending monic division; the lower e coefficients of the divisor follow Q in the solution.
private def quotient : Cmd := seqs [setR 39 (.dir 1), .forLength (.cond (v 39) .skip (seqs [
  subR 39 (v 39) (lit 1), addR 40 (v 39) (v 10), getAt 41 (v 6) (v 40),
  putAt (v 3) (v 39) (v 41), scan 42 (ifLt (v 42) (v 10) (seqs [
    addR 43 (v 12) (v 42), getAt 44 (v 6) (v 43), fieldOp 3 44 (v 41) (v 44),
    addR 43 (v 39) (v 42), getAt 45 (v 6) (v 43), minusF 45 (v 45) (v 44),
    putAt (v 6) (v 43) (v 45)]) .skip)]))]

private def decodeCmd : Cmd := seqs [prepareWorkspace, makeRows, solveRows, quotient,
  scan 46 (ifLt (v 46) (.dir 1) (ifLt (v 46) (lit 128) .skip
    (seqs [getAt 47 (v 3) (v 46), poke (v 46) (v 47)])) .skip)]

private def finish : List RAMInstr := [.load (v 3), .store (.dir 127)] ++
  (List.range 127).flatMap (fun j => [.load (.ind 127), .store (.dir j), .load (.dir 127),
    .add (.imm 1), .store (.dir 127)]) ++ [.load (.ind 127), .store (.dir 127), .halt]

private def decoder : List RAMInstr := setup ++ decodeCmd.compile setup.length 110 ++ finish

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def AtCode (p : List RAMInstr) (pc : ℕ) (xs : List RAMInstr) : Prop :=
  ∀ i < xs.length, p[pc + i]? = xs[i]?

private theorem AtCode.left {p xs ys : List RAMInstr} {pc : ℕ}
    (h : AtCode p pc (xs ++ ys)) : AtCode p pc xs := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

private theorem AtCode.right {p xs ys : List RAMInstr} {pc : ℕ}
    (h : AtCode p pc (xs ++ ys)) : AtCode p (pc + xs.length) ys := by
  intro i hi
  rw [Nat.add_assoc, h (xs.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp

private theorem AtCode.first {p xs : List RAMInstr} {pc : ℕ} {op : RAMInstr}
    (h : AtCode p pc (op :: xs)) : p[pc]? = some op := by simpa using h 0 (by simp)

private theorem AtCode.tail {p xs : List RAMInstr} {pc : ℕ} {op : RAMInstr}
    (h : AtCode p pc (op :: xs)) : AtCode p (pc + 1) xs := by
  intro i hi
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by simp; omega)

private def stepStraight (s : RAMState) (i : RAMInstr) : RAMState :=
  let z := ramStep [i] {s with pc := 0}
  {z with pc := s.pc + 1}

private def Straight : RAMInstr → Prop
  | .load _ | .add _ | .sub _ | .store _ => True
  | _ => False

private def AllStraight (xs : List RAMInstr) : Prop := ∀ x ∈ xs, Straight x

private lemma straight_run {p xs : List RAMInstr} (s : RAMState) (h : AtCode p s.pc xs)
    (hs : AllStraight xs) : ramExecN p xs.length s = xs.foldl stepStraight s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have ha := hs a (.head _)
    have hstep : ramStep p s = stepStraight s a := by
      cases a with
      | load u | add u | sub u => cases u <;> simp [ramStep, h.first, stepStraight, ramResolve]
      | store u => cases u <;> simp [ramStep, h.first, stepStraight, ramDestIndex]
      | jump _ | jz _ | halt => exact False.elim ha
    change ramExecN p xs.length (ramStep p s) = _
    rw [hstep, ih _ h.tail (fun x hx => hs x (.tail _ hx))]
    rfl

private lemma foldStraight_pc (xs : List RAMInstr) (s : RAMState) :
    (xs.foldl stepStraight s).pc = s.pc + xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simpa [List.foldl_cons, stepStraight, Nat.add_assoc, Nat.add_comm 1] using ih (stepStraight s a)

private lemma op_straight (a : Op) : AllStraight a.code := by
  cases a <;> simp [AllStraight, Op.code, Straight]

private def Protected (c r : ℕ) : Prop := r = 0 ∨ 110 ≤ r ∧ r < c
private def Keeps (c : ℕ) (s t : RAMState) : Prop := ∀ r, Protected c r → t.regs r = s.regs r

private lemma op_keeps (op : Op) (s : RAMState) (c : ℕ) (hc : c ≤ 128) :
    Keeps c s (op.code.foldl stepStraight s) := by
  intro r hr
  obtain ⟨hr, hlo⟩ : r < 128 ∧ (r = 0 ∨ 110 ≤ r) := by unfold Protected at hr; omega
  cases op with
  | set d a | add d a b | sub d a b | peek d a =>
    have hd : r ≠ 5 + d.val := by have := d.isLt; omega
    simp [Op.code, stepStraight, ramStep, ramDestIndex, ramResolve, hd,
      show r ≠ 100 by omega, Function.update_of_ne]
  | poke a b =>
    simp only [Op.code, List.foldl_cons, stepStraight, ramStep, List.length_cons, List.length_nil,
      zero_add, Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero, ramResolve, ramDestIndex,
      Function.update_self, List.foldl_nil]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private lemma run_add (p : List RAMInstr) (a b : ℕ) (s : RAMState) :
    ramExecN p (a + b) s = ramExecN p b (ramExecN p a s) := by
  rw [Nat.add_comm a b, ramExecN, Function.iterate_add_apply]; rfl

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def Hits (p : List RAMInstr) (s t : RAMState) (k : ℕ) : Prop :=
  ∃ i ≤ k, ramExecN p i s = t

private lemma Hits.trans {p : List RAMInstr} {s t u : RAMState} {a b : ℕ}
    (h : Hits p s t a) (g : Hits p t u b) : Hits p s u (a + b) := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := g
  exact ⟨i + j, by omega, run_add ..⟩

private lemma Hits.mono {p : List RAMInstr} {s t : RAMState} {a b : ℕ}
    (h : Hits p s t a) (hle : a ≤ b) : Hits p s t b := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, hi.trans hle, h⟩

private lemma Keeps.trans {c : ℕ} {s t u : RAMState} (h : Keeps c s t) (g : Keeps c t u) :
    Keeps c s u := fun r hr => (g r hr).trans (h r hr)

private lemma jump_hit {p : List RAMInstr} {s : RAMState} {dst : ℕ}
    (h : p[s.pc]? = some (.jump dst)) : Hits p s {s with pc := dst} 1 :=
  ⟨1, le_rfl, by change ramStep p s = _; simp [ramStep, h]⟩

private def guardState (s : RAMState) (a : RAMAddr) (dst : ℕ) : RAMState :=
  {s with acc := ramResolve s a, pc := if ramResolve s a = 0 then dst else s.pc + 2}

private lemma guard_hit {p : List RAMInstr} {s : RAMState} {a : RAMAddr} {dst : ℕ}
    (h : AtCode p s.pc [.load a, .jz dst]) : Hits p s (guardState s a dst) 2 := by
  refine ⟨2, le_rfl, ?_⟩
  change ramStep p (ramStep p s) = _
  simp [ramStep, h.first, h.tail.first, guardState]

private def scope (s : RAMState) (counter pc m : ℕ) : RAMState :=
  { pc := pc, acc := m, regs := Function.update s.regs counter m }

private lemma scope_keeps {s : RAMState} {c pc m : ℕ} (hc : 110 ≤ c) :
    Keeps c s (scope s c pc m) := by
  intro r hr
  unfold Protected at hr
  simp [scope, Function.update_of_ne (show r ≠ c by omega)]

private lemma enter_hit {p : List RAMInstr} {s : RAMState} {c : ℕ}
    (h : AtCode p s.pc [.load (.dir 0), .add (.imm 1), .store (.dir c)]) :
    Hits p s (scope s c (s.pc + 3) (s.regs 0 + 1)) 3 := by
  refine ⟨3, le_rfl, ?_⟩
  change ramStep p (ramStep p (ramStep p s)) = _
  simp [ramStep, h.first, h.tail.first, h.tail.tail.first, ramResolve, ramDestIndex, scope]

private lemma back_hit {p : List RAMInstr} {s : RAMState} {c dst : ℕ}
    (h : AtCode p s.pc [.load (.dir c), .sub (.imm 1), .store (.dir c), .jump dst]) :
    Hits p s (scope s c dst (s.regs c - 1)) 4 := by
  refine ⟨4, le_rfl, ?_⟩
  change ramStep p (ramStep p (ramStep p (ramStep p s))) = _
  simp [ramStep, h.first, h.tail.first, h.tail.tail.first, h.tail.tail.tail.first,
    ramResolve, ramDestIndex, scope]

private def Cmd.depth : Cmd → ℕ
  | .skip | .atom _ => 0
  | .seq a b | .cond _ a b => max a.depth b.depth
  | .forLength b => b.depth + 1

private def Cmd.cost (c : Cmd) (n : ℕ) : ℕ :=
  match c with
  | .skip => 0
  | .atom op => op.code.length
  | .seq a b => a.cost n + b.cost n
  | .cond _ a b => 3 + a.cost n + b.cost n
  | .forLength b => 5 + (n + 1) * (6 + b.cost n)

private lemma compile_length (c : Cmd) (pc counter : ℕ) :
    (c.compile pc counter).length = c.size := by
  induction c generalizing pc counter <;> simp_all [Cmd.compile, Cmd.size] <;> omega

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

-- Cubic because the deepest nest has three loops; the sum counts all constants, not just field ops.
private def Cmd.factor : Cmd → ℕ
  | .skip => 0
  | .atom op => op.code.length
  | .seq a b => a.factor + b.factor
  | .cond _ a b => 3 + a.factor + b.factor
  | .forLength b => 11 + b.factor

private theorem cost_le (b : Cmd) (n : ℕ) : b.cost n ≤ b.factor * (n + 1) ^ b.depth := by
  have lift (c : Cmd) {d : ℕ} (h : c.depth ≤ d) (g : c.cost n ≤ c.factor * (n + 1) ^ c.depth) :
      c.cost n ≤ c.factor * (n + 1) ^ d :=
    g.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h))
  induction b with
  | skip | atom => simp [Cmd.cost, Cmd.factor, Cmd.depth]
  | seq a b ha hb =>
    have := lift a (le_max_left _ b.depth) ha
    have := lift b (le_max_right a.depth _) hb
    simp only [Cmd.cost, Cmd.factor, Cmd.depth, Nat.add_mul]; omega
  | cond test a b ha hb =>
    have := lift a (le_max_left _ b.depth) ha
    have := lift b (le_max_right a.depth _) hb
    have hpos : 0 < (n + 1) ^ (max a.depth b.depth) := pow_pos (by omega) _
    simp only [Cmd.cost, Cmd.factor, Cmd.depth, Nat.add_mul]; omega
  | forLength b hb =>
    have hpos : 0 < (n + 1) ^ b.depth := pow_pos (by omega) _
    have h := Nat.mul_le_mul_left (n + 1) hb
    simp only [Cmd.cost, Cmd.factor, Cmd.depth, pow_succ]
    nlinarith only [h, hpos, Nat.mul_le_mul_left (n + 1) (show 1 ≤ (n + 1) ^ b.depth by omega),
      show 1 ≤ n + 1 by omega]

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private abbrev Regs := ℕ → ℕ
private abbrev put (R : Regs) (i x : ℕ) : Regs := Function.update R i x
private def valOf (R : Regs) : RAMAddr → ℕ
  | .imm i => i
  | .dir j => R j
  | .ind j => R (R j)

private def Op.applyRegs (op : Op) (R : Regs) := match op with
  | .set d a => put R (5 + d.val) (valOf R a)
  | .add d a b => put R (5 + d.val) (valOf R a + valOf R b)
  | .sub d a b => put R (5 + d.val) (valOf R a - valOf R b)
  | .peek d a =>
    let i := valOf R a
    let R' := put R 100 i
    put R' (5 + d.val) (R' i)
  | .poke a b =>
    let i := valOf R a - 128 + 128
    let R' := put R 100 i
    put R' i (valOf R' b)

private theorem resolve_val (s : RAMState) (a : RAMAddr) : ramResolve s a = valOf s.regs
    a := by cases a <;> rfl

private theorem regs_op (s : RAMState) (op : Op) :
    (op.code.foldl stepStraight s).regs = op.applyRegs s.regs := by
  cases op with
  | set _ a | peek _ a => cases a <;> rfl
  | add _ a b | sub _ a b | poke a b => cases a <;> cases b <;> rfl

private def runCount (f : Regs → Regs) (c : ℕ) : ℕ → Regs → Regs
  | 0, R => R
  | j + 1, R => runCount f c j (put (f R) c j)

private def Cmd.exec (cmd : Cmd) (n c : ℕ) (R : Regs) : Regs := match cmd with
  | .skip => R
  | .atom op => op.applyRegs R
  | .seq a b => b.exec n c (a.exec n c R)
  | .cond a z nz => if valOf R a = 0 then z.exec n c R else nz.exec n c R
  | .forLength body => runCount (body.exec n (c + 1)) c (n + 1) (put R c (n + 1))

private def Sim (p : List RAMInstr) (pc c size budget n : ℕ) (f : Regs → Regs) : Prop :=
  ∀ (s : RAMState), s.pc = pc → s.regs 0 = n →
    ∃ t, Hits p s t budget ∧ t.pc = pc + size ∧ Keeps c s t ∧ t.regs = f s.regs

private theorem loop_sim {p : List RAMInstr} {pc c dst size budget n : ℕ} {f : Regs → Regs}
    (gc : AtCode p pc [.load (.dir c), .jz dst]) (body : Sim p (pc + 2) (c + 1) size budget n f)
    (bc : AtCode p (pc + 2 + size) [.load (.dir c), .sub (.imm 1), .store (.dir c), .jump pc])
    (hc : 110 ≤ c) (rem : ℕ) (s : RAMState) (hpc : s.pc = pc) (hn : s.regs 0 = n)
    (hrem : s.regs c = rem) :
    ∃ t, Hits p s t (rem * (6 + budget) + 2) ∧ t.pc = dst ∧ Keeps c s t ∧ t.regs = runCount f c rem
      s.regs := by
  induction rem generalizing s with
  | zero =>
    let g := guardState s (.dir c) dst
    have hg : Hits p s g 2 := guard_hit (hpc ▸ gc)
    exact ⟨g, by simpa using hg, by simp [g, guardState, ramResolve, hrem], fun _ _ => rfl, rfl⟩
  | succ rem ih =>
    let g := guardState s (.dir c) dst
    have hg : Hits p s g 2 := guard_hit (hpc ▸ gc)
    have hgp : g.pc = pc + 2 := by simp [g, guardState, ramResolve, hrem, hpc]
    obtain ⟨x, hx, hxp, hxk, hxf⟩ := body g hgp hn
    have hxn : x.regs 0 = n := (hxk 0 (Or.inl rfl)).trans hn
    have hxr : x.regs c = rem + 1 := (hxk c (Or.inr ⟨hc, by omega⟩)).trans hrem
    let y := scope x c pc (x.regs c - 1)
    have hy : Hits p x y 4 := back_hit (hxp ▸ bc)
    have hyg : Keeps c x y := scope_keeps hc
    obtain ⟨z, hz, hzp, hzk, hzf⟩ := ih y rfl ((hyg 0 (Or.inl rfl)).trans hxn) (by simp [y, scope,
      hxr])
    refine ⟨z, (((hg.trans hx).trans hy).trans hz).mono (by rw [Nat.succ_mul]; omega), hzp, ?_, ?_⟩
    · intro j hj
      exact ((hyg.trans hzk) j hj).trans (hxk j (hj.imp_right (fun h => ⟨h.1, by omega⟩)))
    · simpa only [y, scope, hxr, Nat.add_sub_cancel, hxf, g, guardState, runCount, put] using hzf

private theorem cmd_sim (cmd : Cmd) {p : List RAMInstr} {pc c n : ℕ}
    (hc : 110 ≤ c) (hd : c + cmd.depth ≤ 128) (code : AtCode p pc (cmd.compile pc c)) :
    Sim p pc c cmd.size (cmd.cost n) n (cmd.exec n c) := by
  induction cmd generalizing pc c with
  | skip =>
    intro s hp _
    exact ⟨s, ⟨0, Nat.zero_le _, rfl⟩, hp, fun _ _ => rfl, rfl⟩
  | atom op =>
    intro s hp _
    exact ⟨_, ⟨_, le_rfl, straight_run s (hp ▸ code) (op_straight op)⟩,
      hp ▸ foldStraight_pc .., op_keeps op s c hd, regs_op s op⟩
  | seq a b iha ihb =>
    simp only [Cmd.depth] at hd
    intro s hp hn
    obtain ⟨t, ht, htp, htk, htf⟩ := iha hc (by omega) code.left s hp hn
    obtain ⟨z, hz, hzp, hzk, hzf⟩ := ihb hc (by omega)
      (by simpa only [compile_length] using code.right) t htp ((htk 0 (Or.inl rfl)).trans hn)
    exact ⟨z, ht.trans hz, by simpa [Cmd.size, Nat.add_assoc] using hzp, htk.trans hzk, by simpa
      only [Cmd.exec, htf] using hzf⟩
  | cond test z nz ihz ihnz =>
    simp only [Cmd.depth] at hd
    intro s hp hn
    let g := guardState s test (pc + 3 + nz.size)
    have hg : Hits p s g 2 := guard_hit (hp ▸ code.left.left.left)
    by_cases hzero : ramResolve s test = 0
    · obtain ⟨t, ht, htp, htk, htf⟩ := ihz (pc := pc + 3 + nz.size) hc (by omega) (by
        convert code.right using 1; simp [compile_length]; omega) g (by simp [g, guardState,
          hzero]) hn
      exact ⟨t, (hg.trans ht).mono (by simp [Cmd.cost]; omega), by simp [Cmd.size] at *; omega, htk,
        by simpa [Cmd.exec, ← resolve_val, hzero, g, guardState] using htf⟩
    · have hp' : g.pc = pc + 2 := by simp [g, guardState, hzero, hp]
      obtain ⟨t, ht, htp, htk, htf⟩ := ihnz hc (by omega) code.left.left.right g hp' hn
      have hj : p[t.pc]? = some (.jump (pc + (Cmd.cond test z nz).size)) := by
        simpa only [htp, List.length_append, List.length_cons, List.length_nil, compile_length,
          Nat.add_assoc] using code.left.right.first
      exact ⟨_, ((hg.trans ht).trans (jump_hit hj)).mono (by simp [Cmd.cost]; omega), rfl, htk,
        by simpa [Cmd.exec, ← resolve_val, hzero, g, guardState] using htf⟩
  | forLength b ih =>
    simp only [Cmd.depth] at hd
    intro s hp hn
    let first : List RAMInstr := [.load (.dir 0), .add (.imm 1), .store (.dir c)]
    let gate : List RAMInstr := [.load (.dir c), .jz (pc + (Cmd.forLength b).size)]
    have preCode : AtCode p pc (first ++ gate) := code.left.left
    let t := scope s c (s.pc + 3) (s.regs 0 + 1)
    have ent : Hits p s t 3 := enter_hit (hp ▸ preCode.left)
    have htk : Keeps c s t := scope_keeps hc
    have body := ih (c := c + 1) (pc := pc + 5) (by omega) (by omega) code.left.right
    obtain ⟨z, hz, hzp, hzk, hzf⟩ := loop_sim (pc := pc + 3) (dst := pc + (Cmd.forLength b).size)
      (size := b.size) (budget := b.cost n) preCode.right body (by
        convert code.right using 1; simp [compile_length]; omega) hc (n + 1) t (by simp [t, scope,
          hp])
      ((htk 0 (Or.inl rfl)).trans hn) (by simp [t, scope, hn])
    exact ⟨z, (ent.trans hz).mono (by simp [Cmd.cost]; omega), hzp, htk.trans hzk,
      by simpa only [Cmd.exec, t, scope, hn, put] using hzf⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def bootHead : List RAMInstr := [.load (.dir 0), .add (.dir 0), .add (.dir 2),
  .add (.imm 4), .store (.dir 3), .load (.ind 3), .add (.dir 2), .add (.dir 2), .add (.imm 130),
  .store (.dir 3)]
private def saveOne (j : ℕ) : List RAMInstr := [.load (.dir j), .store (.ind 3), .load (.dir 3),
  .add (.imm 1), .store (.dir 3)]
private def bootTail : List RAMInstr := [.load (.dir 3), .sub (.imm 128), .store (.dir 3),
  .load (.dir 0), .add (.dir 0), .add (.imm 5), .store (.dir 1), .load (.ind 1),
  .store (.dir 1), .load (.ind 1), .add (.dir 1), .add (.imm 2), .store (.dir 1),
  .load (.ind 1), .store (.dir 5), .load (.dir 3), .add (.imm 3), .store (.dir 6),
  .load (.dir 5), .store (.ind 6), .load (.dir 3), .add (.imm 1), .store (.dir 6),
  .load (.ind 6), .store (.dir 1)]
private lemma setup_split : setup = bootHead ++ (List.range 128).flatMap saveOne ++ bootTail := rfl

private lemma straight_append {a b : List RAMInstr} (ha : AllStraight a) (hb : AllStraight b) :
    AllStraight (a ++ b) := fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)

private lemma straight_flat {b : ℕ → List RAMInstr} (h : ∀ j, AllStraight (b j)) (js : List ℕ) :
    AllStraight (js.flatMap b) := by
  intro i hi
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
  exact h j i hj

private lemma setup_straight : AllStraight setup := by
  rw [setup_split]
  exact straight_append (straight_append (by simp [bootHead, AllStraight, Straight])
    (straight_flat (b := saveOne) (by intro j; simp [saveOne, AllStraight, Straight]) _))
    (by simp [bootTail, AllStraight, Straight])

private lemma saved_length (js : List ℕ) (s : RAMState) (h : 128 ≤ s.regs 3) :
    ((js.flatMap saveOne).foldl stepStraight s).regs 0 = s.regs 0 := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons, List.foldl_append]
    have h0 : s.regs 3 ≠ 0 := by omega
    have h3 : s.regs 3 ≠ 3 := by omega
    rw [ih]
    · simp [saveOne, stepStraight, ramStep, ramResolve, ramDestIndex, Function.update_of_ne,
        Ne.symm h0]
    · simp [saveOne, stepStraight, ramStep, ramResolve, ramDestIndex, Function.update_of_ne,
        Ne.symm h3]; omega

set_option maxRecDepth 8000 in
private lemma setup_length_reg (s : RAMState) : (setup.foldl stepStraight s).regs 0 = s.regs 0 := by
  rw [setup_split, List.foldl_append, List.foldl_append]
  let x := bootHead.foldl stepStraight s
  let y := ((List.range 128).flatMap saveOne).foldl stepStraight x
  have hx : 128 ≤ x.regs 3 := by
    simp [x, bootHead, stepStraight, ramStep, ramResolve, ramDestIndex]
  have hx0 : x.regs 0 = s.regs 0 := by simp [x, bootHead, stepStraight, ramStep, ramDestIndex]
  have hy : y.regs 0 = s.regs 0 := (saved_length _ x hx).trans hx0
  change (bootTail.foldl stepStraight y).regs 0 = _
  simpa [bootTail, stepStraight, ramStep, ramDestIndex, ramResolve, Function.update_of_ne,
    show 0 ≠ y.regs 3 - 128 + 3 by omega] using hy

private def finishBlock : List RAMInstr := [.load (v 3), .store (.dir 127)] ++
  (List.range 127).flatMap (fun j => [.load (.ind 127), .store (.dir j), .load (.dir 127),
    .add (.imm 1), .store (.dir 127)]) ++ [.load (.ind 127), .store (.dir 127)]

private lemma finish_split : finish = finishBlock ++ [.halt] := by
  simp [finish, finishBlock, List.append_assoc]

private lemma finish_straight : AllStraight finishBlock := by
  exact straight_append (straight_append (by simp [AllStraight, Straight])
    (straight_flat (by intro j; simp [AllStraight, Straight]) _)) (by simp [AllStraight, Straight])

private def timeFactor := setup.length + decodeCmd.factor + finish.length

set_option maxRecDepth 8000 in
private theorem decoder_halts (xs : List ℕ) :
    let s := ramInit xs
    decoder.length ≤ (ramExecN decoder (timeFactor * (s.regs 0 + 1) ^ 3) s).pc := by
  let s := ramInit xs
  let n := s.regs 0
  have code : AtCode decoder 0 decoder := fun i _ => by simp
  let b := setup.foldl stepStraight s
  have hb : Hits decoder s b setup.length := ⟨_, le_rfl, straight_run s code.left.left
    setup_straight⟩
  have hbp : b.pc = setup.length := by simpa [b, s, ramInit] using foldStraight_pc setup s
  have hdep : decodeCmd.depth = 3 := by decide
  obtain ⟨t, ht, htp, _, _⟩ := cmd_sim decodeCmd (p := decoder) (pc := setup.length) (c := 110)
    (n := n) (by decide) (by rw [hdep]; decide) code.left.right b hbp (setup_length_reg s)
  have hfin : AtCode decoder t.pc finish := by
    rw [htp]; simpa only [List.length_append, compile_length, Nat.zero_add] using code.right
  rw [finish_split] at hfin
  let u := finishBlock.foldl stepStraight t
  have hu : Hits decoder t u finishBlock.length :=
    ⟨_, le_rfl, straight_run t hfin.left finish_straight⟩
  have hh : decoder[u.pc]? = some .halt := by simpa [u, foldStraight_pc] using hfin.right.first
  have hh' : Hits decoder u {u with pc := decoder.length} 1 :=
    ⟨1, le_rfl, by change ramStep decoder u = _; simp [ramStep, hh]⟩
  obtain ⟨i, hi, h⟩ := ((hb.trans ht).trans hu).trans hh'
  have hbnd := cost_le decodeCmd n
  rw [hdep] at hbnd
  have hpos : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hf : finish.length = finishBlock.length + 1 := by rw [finish_split]; simp
  have hi' : i ≤ timeFactor * (n + 1) ^ 3 := by
    unfold timeFactor
    rw [Nat.add_mul, Nat.add_mul]
    have := Nat.mul_le_mul_left setup.length hpos
    have := Nat.mul_le_mul_left finish.length hpos
    omega
  change decoder.length ≤ (ramExecN decoder (timeFactor * (n + 1) ^ 3) s).pc
  rw [ramExecN_eq_of_halted (t₁ := i) (by rw [h]) hi', h]

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial

-- Finite field elements have arbitrary distinct labels below q; q labels an erasure.
-- The field tables model unit-cost arithmetic, not part of the received-word preprocessing:
-- a pointer per left operand allows constant-time access without address multiplication.
/-- The RAM input with evaluation points, received symbols, and indexed field-operation tables. -/
@[expose] public def decoderInput {F : Type*} [Field F] {n q : ℕ} (label : F ≃ Fin q) (k : ℕ)
    (a : Fin n → F) (S : Finset (Fin n)) (w : Fin n → F) : List ℕ :=
  let header := [n, k, q, (label 0).val, (label 1).val] ++ List.ofFn (fun i ↦ (label (a i)).val) ++
    List.ofFn (fun i ↦ if i ∈ S then (label (w i)).val else q)
  let rowStart := header.length + q
  let offsets := List.ofFn (fun i : Fin q ↦ rowStart + i.val * (2 + 2 * q))
  let rows := (List.finRange q).flatMap fun i ↦
    let x := label.symm i
    [(label (-x)).val, (label x⁻¹).val] ++ List.ofFn (fun j ↦ (label (x + label.symm j)).val) ++
      List.ofFn (fun j ↦ (label (x * label.symm j)).val)
  header ++ offsets ++ rows

private theorem flat_lookup {α β : Type*} (f : α → List β) (d : ℕ) (hf : ∀ a, (f a).length = d)
    (xs : List α) (i j : ℕ) (hi : i < xs.length) (hj : j < d) :
    (xs.flatMap f)[i * d + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.getElem?_append_left (hf x ▸ hj : j < (f x).length)]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, List.getElem?_append_right (by rw [hf]; omega), hf]
      rw [show i * d + d + j - d = i * d + j by omega]
      exact ih i (by simpa using hi)

private lemma list_left {α : Type*} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x)
    (m : List α) : (l++m)[i]? = some x := (List.getElem?_append_left (List.getElem?_eq_some_iff.mp
      h).choose).trans h

private lemma list_right {α : Type*} (l m : List α) (i : ℕ) :
    (l++m)[l.length + i]? = m[i]? := by rw [List.getElem?_append_right (by omega)]; simp

private def tableRow {F : Type*} [Field F] {q : ℕ} (label : F ≃ Fin q) (i : Fin q) :=
  let x := label.symm i
  [(label (-x)).val, (label x⁻¹).val] ++ List.ofFn (fun j ↦ (label (x + label.symm j)).val) ++
    List.ofFn (fun j ↦ (label (x * label.symm j)).val)

private def inputHeader {F : Type*} [Field F] {q n : ℕ} (label : F ≃ Fin q) (k : ℕ)
    (a w : Fin n → F) (S : Finset (Fin n)) :=
  [n, k, q, (label 0).val, (label 1).val] ++ List.ofFn (fun i ↦ (label (a i)).val) ++
    List.ofFn (fun i ↦ if i ∈ S then (label (w i)).val else q)

private def rowsOffset (n q : ℕ) (i : Fin q) := 5 + 2 * n + q + i.val * (2 + 2 * q)

variable {F : Type*} [Field F] {q n : ℕ} (label : F ≃ Fin q) (k : ℕ) (a w : Fin n → F)
  (S : Finset (Fin n))

private theorem input_cells :
    let xs := decoderInput label k a S w
    xs[0]? = some n ∧ xs[1]? = some k ∧ xs[2]? = some q ∧ xs[3]? = some (label 0).val ∧
    xs[4]? = some (label 1).val ∧ (∀ i : Fin n, xs[5 + i.val]? = some (label (a i)).val) ∧
    (∀ i : Fin n, xs[5 + n + i.val]? = some (if i ∈ S then (label (w i)).val else q)) ∧
    (∀ i : Fin q, xs[5 + 2 * n + i.val]? = some (rowsOffset n q i)) ∧
    ∀ (i : Fin q) (j : ℕ), j < 2 + 2 * q → xs[rowsOffset n q i + j]? = (tableRow label i)[j]? := by
  let H := inputHeader label k a w S
  let off := List.ofFn (rowsOffset n q)
  let rows := (List.finRange q).flatMap (tableRow label)
  have hlen : H.length = 5 + 2 * n := by simp [H, inputHeader]; omega
  have he : decoderInput label k a S w = H ++ off ++ rows := by
    change H ++ (List.ofFn fun i : Fin q => H.length + q + i.val * (2 + 2 * q)) ++ rows = _
    rw [hlen]; rfl
  dsimp only
  rw [he]
  have fromH (i x : ℕ) (h : H[i]? = some x) : (H++off++rows)[i]? = some x :=
    list_left (list_left h _) _
  refine ⟨fromH _ _ rfl, fromH _ _ rfl, fromH _ _ rfl, fromH _ _ rfl, fromH _ _ rfl, ?_, ?_, ?_, ?_⟩
  · intro i; apply fromH; apply list_left
    rw [show 5 + i.val = [n, k, q, (label 0).val, (label 1).val].length + i.val from rfl,
      list_right]
    simp [i.isLt]
  · intro i; apply fromH
    let p := [n, k, q, (label 0).val, (label 1).val] ++ List.ofFn (fun j ↦ (label (a j)).val)
    change (p ++ _)[5 + n + i.val]? = _
    rw [show 5 + n = p.length by simp [p]; omega, list_right]
    simp [i.isLt]
  · intro i; apply list_left
    rw [← hlen, list_right]; simp [off, i.isLt]
  · intro i j hj
    have hh : rowsOffset n q i + j = (H ++ off).length + (i.val * (2 + 2 * q) + j) := by
      simp [rowsOffset, off, hlen]; omega
    have hrow (x : Fin q) : (tableRow label x).length = 2 + 2 * q := by simp [tableRow]; omega
    rw [hh, list_right, flat_lookup (tableRow label) _ hrow _ _ _ (by simp) hj]
    simp [List.getElem_finRange]

private theorem decoder_halts_input : decoder.length ≤
    (ramExecN decoder (timeFactor * (n + 1) ^ 3) (ramInit (decoderInput label k a S w))).pc := by
  have h := decoder_halts (decoderInput label k a S w)
  simpa only [ramInit, List.getD_eq_getElem?_getD, (input_cells label k a w S).1,
    Option.getD_some] using h

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial
variable {F : Type*} [Field F] {q n : ℕ} (label : F ≃ Fin q)

private theorem row_cells (i : Fin q) : let R := tableRow label i; let x := label.symm i
    R[0]? = some (label (-x)).val ∧ R[1]? = some (label x⁻¹).val ∧
    (∀ j : Fin q, R[2 + j.val]? = some (label (x + label.symm j)).val) ∧
    ∀ j : Fin q, R[2 + q + j.val]? = some (label (x * label.symm j)).val := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro j; apply list_left
    rw [show 2 + j.val = [(label (-label.symm i)).val, (label (label.symm i)⁻¹).val].length + j.val
      from rfl,
      list_right]
    simp [j.isLt]
  · intro j
    let x := label.symm i
    let pref := [(label (-x)).val, (label x⁻¹).val] ++ List.ofFn fun l => (label (x + label.symm
      l)).val
    change (pref ++ _)[_]? = _
    rw [show 2 + q = pref.length by simp [pref]; omega, list_right]
    simp [j.isLt]

private structure Copied (orig now : RAMState) (base t : ℕ) : Prop where
  cursor : now.regs 3 = base + t
  outside : ∀ j, j ≠ 3 → (j < base ∨ base + t ≤ j) → now.regs j = orig.regs j
  inside : ∀ j < t, j ≠ 3 → now.regs (base + j) = orig.regs j

private theorem save_regs (s : RAMState) (j : ℕ) (h : s.regs 3 ≠ 3) :
    ((saveOne j).foldl stepStraight s).regs =
      Function.update (Function.update s.regs (s.regs 3) (s.regs j)) 3 (s.regs 3 + 1) := by
  simp [saveOne, stepStraight, ramStep, ramDestIndex, ramResolve, Function.update_of_ne h.symm]

private theorem save_prefix (s : RAMState) (base : ℕ) (hb : 128 ≤ base) (h : s.regs 3 = base)
    (t : ℕ) (ht : t ≤ 128) : Copied s (((List.range t).flatMap saveOne).foldl stepStraight s) base
      t := by
  induction t with
  | zero => exact ⟨h, fun _ _ _ => rfl, by simp⟩
  | succ t ih =>
    have old := ih (by omega)
    let z := ((List.range t).flatMap saveOne).foldl stepStraight s
    have hc : z.regs 3 = base + t := old.cursor
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.foldl_append]
    change Copied s ((saveOne t).foldl stepStraight z) base (t + 1)
    have he := save_regs z t (by omega)
    constructor
    · simp [he, hc, Nat.add_assoc]
    · intro j hj ho
      rw [he, Function.update_of_ne hj, Function.update_of_ne (show j ≠ z.regs 3 by omega)]
      exact old.outside j hj (by omega)
    · intro j hj hj3
      rw [he, Function.update_of_ne (show base + j ≠ 3 by omega), hc]
      by_cases heq : j = t
      · subst j; simpa using old.outside t hj3 (Or.inl (by omega))
      · rw [Function.update_of_ne (show base + j ≠ base + t by omega)]
        exact old.inside _ (by omega) hj3

private def heapStart (n q : ℕ) := 5 + 2 * n + q + q * (2 + 2 * q) + 128

private lemma read_initial {xs : List ℕ} {i x : ℕ} (h : xs[i]? = some x) :
    (ramInit xs).regs i = x := by simp [ramInit, h]

private theorem boot_base (k : ℕ) (a w : Fin n → F) (S : Finset (Fin n)) :
    let s := ramInit (decoderInput label k a S w)
    let z := bootHead.foldl stepStraight s
    z.regs 3 = heapStart n q ∧ ∀ j ≠ 3, z.regs j = s.regs j := by
  let xs := decoderInput label k a S w
  let s := ramInit xs
  have spec := input_cells label k a w S
  have hn : s.regs 0 = n := read_initial spec.1
  have hf : s.regs 2 = q := read_initial spec.2.2.1
  have hq := (label 0).isLt
  let i : Fin q := ⟨q - 1, by omega⟩
  have last : s.regs (5 + 2 * n + i.val) = rowsOffset n q i := read_initial (spec.2.2.2.2.2.2.2.1 i)
  have hh : s.regs (n + n + q + 4) = rowsOffset n q i := by
    rw [show n + n + q + 4 = 5 + 2 * n + i.val by dsimp [i]; omega]
    exact last
  change _ ∧ ∀ j ≠ 3, (bootHead.foldl stepStraight s).regs j = s.regs j
  constructor
  · change (bootHead.foldl stepStraight s).regs 3 = _
    simp only [bootHead, List.foldl_cons, stepStraight, ramStep, List.length_cons, List.length_nil,
      zero_add, Order.lt_one_iff, getElem?_pos, List.getElem_cons_zero, ramResolve, hn, hf,
      ramDestIndex, Function.update_self, ne_eq, show n + n + q + 4 ≠ 3 by omega, not_false_eq_true,
      Function.update_of_ne, hh, rowsOffset, Nat.reduceEqDiff, Function.update_idem, List.foldl_nil,
      heapStart, i]
    have hprod := Nat.succ_mul (q - 1) (2 + 2 * q)
    rw [show (q - 1).succ = q by omega] at hprod
    omega
  · intro j hj
    simp [bootHead, stepStraight, ramStep, ramDestIndex, Function.update_of_ne hj]

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial
variable {F : Type*} [Field F] {n k e : ℕ}

open scoped Classical in
private noncomputable def unpack (d : ℕ) (v : ℕ → F) : F[X] :=
  Polynomial.ofFn d (fun j => v j.val)

private theorem unpack_coeff (d i : ℕ) (v : ℕ → F) :
    (unpack d v).coeff i = if i < d then v i else 0 := by
  classical
  split_ifs with hi
  · exact ofFn_coeff_eq_val_of_lt (fun j : Fin d => v j.val) hi
  · exact ofFn_coeff_eq_zero_of_ge (fun j : Fin d => v j.val) (Nat.le_of_not_lt hi)

private theorem unpack_degree (d : ℕ) (v : ℕ → F) : (unpack d v).degree < d := by
  classical
  exact Polynomial.ofFn_degree_lt (fun j : Fin d => v j.val)

private theorem unpack_eq_sum (d : ℕ) (v : ℕ → F) :
    unpack d v = ∑ j ∈ range d, C (v j) * X ^ j := by
  classical
  rw [unpack, ofFn_eq_sum_monomial]
  simpa only [C_mul_X_pow_eq_monomial] using
    Fin.sum_univ_eq_sum_range (fun j => monomial j (v j)) d

private def Equations (a : Fin n → F) (w : Fin n → F) (S : Finset (Fin n))
    (k e : ℕ) (v : ℕ → F) : Prop := ∀ i ∈ S,
  (∑ j ∈ range (k + e), v j * a i ^ j) - w i * (∑ j ∈ range e, v (k + e + j) * a i ^ j) = w i * a i
    ^ e

private theorem unpack_eval (d : ℕ) (v : ℕ → F) (x : F) :
    (unpack d v).eval x = ∑ j ∈ range d, v j * x ^ j := by
  simp [unpack_eq_sum, eval_finsetSum]

private theorem key_of_rows {a : Fin n → F} {w : Fin n → F} {S : Finset (Fin n)}
    {v : ℕ → F} (hv : Equations a w S k e v) :
    let keep := S.orderEmbOfFin rfl
    IsKeySolution (a ∘ keep) k e (w ∘ keep) (unpack (k + e) v)
      (X ^ e + unpack e (fun j => v (k + e + j))) := by
  dsimp only
  refine ⟨monic_X_pow_add (unpack_degree ..), ?_,
    by simpa [Nat.add_comm e k] using unpack_degree (k + e) v, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact unpack_degree ..),
    natDegree_X_pow]
  · intro j
    simp only [Function.comp_apply, unpack_eval, eval_add, eval_pow, eval_X]
    have h := hv _ (S.orderEmbOfFin_mem rfl j)
    simpa [mul_add] using (sub_eq_iff_eq_add.mp h)

private theorem rows_of_key {a : Fin n → F} {w : Fin n → F} {S : Finset (Fin n)}
    {Q E : F[X]} (h : IsKeySolution (a ∘ S.orderEmbOfFin rfl) k e
      (w ∘ S.orderEmbOfFin rfl) Q E) : ∃ v, Equations a w S k e v := by
  obtain ⟨hm, he, hQ, hkey⟩ := h
  let v := fun j => if j < k + e then Q.coeff j else E.coeff (j - (k + e))
  have q : unpack (k + e) v = Q := by
    ext j
    rw [unpack_coeff]
    split_ifs with hj
    · simp [v, hj]
    · symm; exact (degree_lt_iff_coeff_zero Q _).mp hQ j (by omega)
  have den : X ^ e + unpack e (fun j => v (k + e + j)) = E := by
    ext j
    rw [coeff_add, coeff_X_pow, unpack_coeff]
    rcases lt_trichotomy j e with hj | rfl | hj
    · simp [v, hj, ne_of_lt hj]
    · simpa [← he] using hm.coeff_natDegree.symm
    · have hz := coeff_eq_zero_of_natDegree_lt (he ▸ hj : E.natDegree < j)
      simp [hz, not_lt.mpr hj.le, ne_of_gt hj]
  refine ⟨v, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := (show i ∈ Set.range (S.orderEmbOfFin rfl) by simpa using hi)
  have h := hkey j
  simp only [Function.comp_apply, ← q, ← den, unpack_eval, eval_add, eval_pow, eval_X] at h
  apply sub_eq_iff_eq_add.mpr
  simpa [mul_add] using h

private theorem correctable_rows [DecidableEq F] {a : Fin n ↪ F} {w : Fin n → F} {S : Finset
    (Fin n)}
    {p : F[X]} (hk : k ≤ n) (hp : p.degree < k)
    (h : 2 * (S.filter fun i ↦ w i ≠ encode a p i).card + (n - S.card) < n - k + 1) :
    let e := (S.card - k) / 2
    (∃ v, Equations a w S k e v) ∧ ∀ v, Equations a w S k e v →
      unpack (k + e) v = p * (X ^ e + unpack e (fun j => v (k + e + j))) := by
  let keep := S.orderEmbOfFin rfl
  let e := (S.card - k) / 2
  have hn : S.card ≤ n := by simpa using S.card_le_univ
  have h2 : 2 * e + k ≤ S.card := by dsimp [e]; omega
  have hbw := decodeWithErasures_eq_some a.injective hk S w p hp h
  change decode (KeySolver.ofChoice (a ∘ keep) k e) (w ∘ keep) = some p at hbw
  have he := ((decode_eq_some_iff (a.injective.comp keep.injective) h2 _).mp hbw).2
  obtain ⟨Q, E, hkey⟩ := exists_isKeySolution (a ∘ keep) hp he
  exact ⟨rows_of_key hkey, fun _ hv =>
    eq_mul_of_isKeySolution (a.injective.comp keep.injective) h2 hp he (key_of_rows hv)⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset
variable {F ρ κ : Type*} [Field F] [DecidableEq ρ] [DecidableEq κ] [Fintype κ]

private abbrev EqRow (κ F : Type*) := (κ → F) × F
private def Satisfies (A : ρ → EqRow κ F) (x : κ → F) := ∀ i, ∑ j, (A i).1 j * x j = (A i).2
private def Used (P : κ → Option ρ) (r : ρ) := ∃ j, P j = some r
private def clearAt (A : ρ → EqRow κ F) (r : ρ) (c : κ) (i : ρ) : EqRow κ F :=
  if i = r then A r else
    let f := (A i).1 c / (A r).1 c
    (fun j => (A i).1 j - f * (A r).1 j, (A i).2 - f * (A r).2)

omit [DecidableEq κ] in
private theorem clear_equiv (A : ρ → EqRow κ F) (r : ρ) (c : κ) (x : κ → F) :
    Satisfies (clearAt A r c) x ↔ Satisfies A x := by
  have keep : clearAt A r c r = A r := by simp [clearAt]
  have row {i : ρ} (hi : i ≠ r) (hr : ∑ j, (A r).1 j * x j = (A r).2) :
      (∑ j, (clearAt A r c i).1 j * x j = (clearAt A r c i).2) ↔
        (∑ j, (A i).1 j * x j = (A i).2) := by
    simp only [clearAt, ite_eq_right hi, sub_mul, sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hr,
      sub_left_inj]
  constructor <;> intro h i
  · have hr := h r
    rw [keep] at hr
    by_cases hi : i = r
    · simpa [hi] using hr
    · exact (row hi hr).mp (h i)
  · by_cases hi : i = r
    · simpa [hi, keep] using h r
    · exact (row hi (h r)).mpr (h i)

private structure Reduced (A : ρ → EqRow κ F) (P : κ → Option ρ) (done : Finset κ) : Prop where
  listed : ∀ j r, P j = some r → j ∈ done
  unique : ∀ j k r, P j = some r → P k = some r → j = k
  nz : ∀ j r, P j = some r → (A r).1 j ≠ 0
  off : ∀ j r, P j = some r → ∀ i ≠ r, (A i).1 j = 0
  tailZero : ∀ j ∈ done, ∀ i, ¬ Used P i → (A i).1 j = 0

omit [DecidableEq ρ] [Fintype κ] in
private theorem reduced_skip {A : ρ → EqRow κ F} {P : κ → Option ρ} {done : Finset κ}
    (h : Reduced A P done) (c : κ) (hz : ∀ i, ¬ Used P i → (A i).1 c = 0) :
    Reduced A P (insert c done) where
  listed j r hj := mem_insert_of_mem (h.listed j r hj)
  unique := h.unique
  nz := h.nz
  off := h.off
  tailZero j hj := (mem_insert.mp hj).elim (fun hj => hj ▸ hz) (h.tailZero j)

omit [Fintype κ] in
private theorem reduced_pivot {A : ρ → EqRow κ F} {P : κ → Option ρ} {done : Finset κ}
    (h : Reduced A P done) (c : κ) (hc : c ∉ done) (r : ρ) (hr : ¬ Used P r) (hn : (A r).1 c ≠ 0) :
    Reduced (clearAt A r c) (Function.update P c (some r)) (insert c done) := by
  let P' := Function.update P c (some r)
  have old {j : κ} {i : ρ} (hj : P j = some i) : j ≠ c := by
    rintro rfl; exact hc (h.listed _ _ hj)
  have prior {j : κ} (hj : j ∈ done) (i : ρ) : (clearAt A r c i).1 j = (A i).1 j := by
    by_cases he : i = r <;> simp [clearAt, he, h.tailZero j hj r hr]
  have now (i : ρ) (hi : i ≠ r) : (clearAt A r c i).1 c = 0 := by simp [clearAt, hi, hn]
  have cases' {j : κ} {i : ρ} (hj : P' j = some i) : (j = c ∧ i = r) ∨ P j = some i := by
    by_cases he : j = c
    · subst j; exact Or.inl ⟨rfl, (Option.some.inj (by simpa [P'] using hj)).symm⟩
    · exact Or.inr (by simpa [P', Function.update_of_ne he] using hj)
  have used' {i : ρ} (hu : Used P i) : Used P' i := by
    obtain ⟨j, hj⟩ := hu; exact ⟨j, by simpa [P', Function.update_of_ne (old hj)] using hj⟩
  have newUsed : Used P' r := ⟨c, by simp [P']⟩
  change Reduced _ P' _
  constructor
  · intro j i hj
    rcases cases' hj with ⟨rfl, rfl⟩ | hj
    · simp
    · exact mem_insert_of_mem (h.listed _ _ hj)
  · intro j l i hj hl
    rcases cases' hj with ⟨rfl, rfl⟩ | hj <;> rcases cases' hl with ⟨he, hv⟩ | hl
    · exact he.symm
    · exact False.elim (hr ⟨l, hl⟩)
    · subst i; exact False.elim (hr ⟨j, hj⟩)
    · exact h.unique _ _ _ hj hl
  · intro j i hj
    rcases cases' hj with ⟨rfl, rfl⟩ | hj
    · simpa [clearAt] using hn
    · rw [prior (h.listed _ _ hj)]; exact h.nz _ _ hj
  · intro j u hj i hi
    rcases cases' hj with ⟨rfl, rfl⟩ | hj
    · exact now i hi
    · rw [prior (h.listed _ _ hj)]; exact h.off _ _ hj _ hi
  · intro j hj i hi
    rcases mem_insert.mp hj with rfl | hj
    · exact now i (fun he => hi (he ▸ newUsed))
    · rw [prior hj]; exact h.tailZero _ hj _ (fun hu => hi (used' hu))

private def readSolution (A : ρ → EqRow κ F) (P : κ → Option ρ) (j : κ) : F :=
  match P j with
  | none => 0
  | some r => (A r).2 / (A r).1 j

omit [DecidableEq ρ] [DecidableEq κ] in
private theorem reduced_solve {A : ρ → EqRow κ F} {P : κ → Option ρ}
    (h : Reduced A P univ) (hex : ∃ x, Satisfies A x) : Satisfies A (readSolution A P) := by
  intro r
  by_cases hu : Used P r
  · obtain ⟨j, hj⟩ := hu
    rw [sum_eq_single j]
    · simp [readSolution, hj, h.nz _ _ hj, mul_div_cancel₀]
    · intro l _ hne
      cases hl : P l with
      | none => simp [readSolution, hl]
      | some s =>
        have hrs : r ≠ s := by rintro rfl; exact hne (h.unique _ _ _ hl hj)
        simp [h.off _ _ hl _ hrs]
    · simp
  · obtain ⟨x, hx⟩ := hex
    simpa [h.tailZero _ (mem_univ _) r hu] using hx r

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial Finset
variable {F : Type*} [Field F] [DecidableEq F] {n k e : ℕ}

private def keyRow (x y : F) (k e : ℕ) : EqRow (Fin ((k + e) + e)) F :=
  (fun j => if j.val < k + e then x ^ j.val else - (y * x ^ (j.val - (k + e))), y * x ^ e)

omit [DecidableEq F] in
private theorem keyRow_dot (x y : F) (v : ℕ → F) :
    ∑ j, (keyRow x y k e).1 j * v j.val =
      (∑ j ∈ range (k + e), v j * x ^ j) - y * ∑ j ∈ range e, v (k + e + j) * x ^ j := by
  rw [Fin.sum_univ_add]
  have hl (j : Fin (k + e)) : (keyRow x y k e).1 (j.castAdd e) * v (j.castAdd e) = v j * x ^
    j.val := by
    simp [keyRow, j.isLt, mul_comm]
  have hr (j : Fin e) : (keyRow x y k e).1 (j.natAdd (k + e)) * v (j.natAdd (k + e)) =
      -(y * (v (k + e + j) * x ^ j.val)) := by simp [keyRow, mul_left_comm, mul_comm]
  simp only [hl, hr, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_eq_add_neg]
  rw [Fin.sum_univ_eq_sum_range (fun j => v j * x ^ j), Fin.sum_univ_eq_sum_range (fun j => v
    (k + e + j) * x ^ j)]

private def augmentedRows (a w : Fin n → F) (S : Finset (Fin n)) (k e : ℕ) :
    Fin n → EqRow (Fin ((k + e) + e)) F := fun i => if i ∈ S then keyRow (a i) (w i) k e else 0

omit [DecidableEq F] in
private theorem keyRows_iff (a w : Fin n → F) (S : Finset (Fin n)) (v : ℕ → F) :
    Satisfies (augmentedRows a w S k e) (fun j => v j.val) ↔ Equations a w S k e v := by
  have rhs (x y : F) : (keyRow x y k e).2 = y * x ^ e := rfl
  constructor
  · intro h i hi
    simpa only [augmentedRows, ite_eq_left hi, keyRow_dot, rhs] using h i
  · intro h i
    by_cases hi : i ∈ S
    · simpa only [augmentedRows, ite_eq_left hi, keyRow_dot, rhs] using h i hi
    · simp [augmentedRows, hi]

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial Finset
variable {F : Type*} [Field F] {k e : ℕ}

private def lowerRow (e l : ℕ) (den rem : ℕ → F) (x : F) (j : ℕ) :=
  if l ≤ j ∧ j < l + e then rem j - x * den (j - l) else rem j

private def divideCoeffs (e : ℕ) (den : ℕ → F) : ℕ → (ℕ → F) → ℕ → F
  | 0, _ => fun _ => 0
  | l + 1, rem =>
    let x := rem (l + e)
    Function.update (divideCoeffs e den l (lowerRow e l den rem x)) l x

private theorem divideCoeffs_correct (den : ℕ → F) (p : F[X]) (k : ℕ) (rem : ℕ → F)
    (h : ∀ j < k + e, rem j = (unpack k p.coeff * (X ^ e + unpack e den)).coeff j) :
    ∀ j < k, divideCoeffs e den k rem j = p.coeff j := by
  induction k generalizing rem with
  | zero => simp
  | succ l ih =>
    let D := (X : F[X]) ^ e + unpack e den
    have hD : D.degree = e := by
      rw [show D = X ^ e + unpack e den from rfl, degree_add_eq_left_of_degree_lt (by
        rw [degree_X_pow]; exact unpack_degree ..), degree_X_pow]
    have hlow : (unpack l p.coeff * D).coeff (l + e) = 0 := by
      apply coeff_eq_zero_of_degree_lt
      rw [degree_mul, hD, Nat.cast_add]
      rcases eq_or_ne (unpack l p.coeff) 0 with hz | hz
      · simp [hz]
      · rw [degree_eq_natDegree hz]
        exact_mod_cast Nat.add_lt_add_right ((natDegree_lt_iff_degree_lt hz).mpr (unpack_degree
          ..)) e
    have expand (j : ℕ) (hj : j < l + 1 + e) :
        rem j = (unpack l p.coeff * D).coeff j +
          p.coeff l * (if l ≤ j then D.coeff (j - l) else 0) := by
      rw [h _ hj]
      change ((unpack (l + 1) p.coeff) * D).coeff j = _
      rw [show unpack (l + 1) p.coeff = unpack l p.coeff + C (p.coeff l) * X ^ l by
        simp [unpack_eq_sum, Finset.sum_range_succ], add_mul, coeff_add, mul_assoc, coeff_C_mul,
          coeff_X_pow_mul']
    have head : rem (l + e) = p.coeff l := by
      rw [expand _ (by omega), hlow]; simp [D, unpack_coeff]
    have hlower (j : ℕ) (hj : j < l + e) : lowerRow e l den rem (rem (l + e)) j =
        (unpack l p.coeff * D).coeff j := by
      by_cases hl : l ≤ j
      · have hd : j - l < e := by omega
        rw [lowerRow, ite_eq_left ⟨hl, hj⟩, head, expand _ (by omega), ite_eq_left hl]
        simp [D, unpack_coeff, hd, hd.ne]
      · simp [lowerRow, hl, expand j (by omega)]
    intro j hj
    by_cases he : j = l
    · simpa [divideCoeffs, he] using head
    · simpa [divideCoeffs, Function.update_of_ne he] using ih _ hlower j (by omega)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial

-- The RAM solver may select a different pivot row than solveField in a rank-deficient system.
-- It suffices to produce *any* solution and divide that solution's monic denominator.
private theorem output_of_any_solution {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {a : Fin n ↪ F} {w : Fin n → F} {S : Finset (Fin n)} {p : F[X]} (hk : k ≤ n)
    (hp : p.degree < k)
    (h : 2 * (S.filter fun i ↦ w i ≠ encode a p i).card + (n - S.card) < n - k + 1) :
    let e := (S.card - k) / 2
    ∀ v : ℕ → F, Equations a w S k e v →
      ∀ j : Fin k, divideCoeffs e (fun i => v (k + e + i)) k v j = p.coeff j := by
  let e := (S.card - k) / 2
  obtain ⟨_, hread⟩ := correctable_rows hk hp h
  change ∀ v, Equations a w S k e v → ∀ j : Fin k, _
  intro v hv j
  have hq : unpack k p.coeff = p := by
    ext i
    rw [unpack_coeff]
    split_ifs with hi
    · rfl
    · exact ((degree_lt_iff_coeff_zero ..).mp hp i (by omega)).symm
  refine divideCoeffs_correct _ _ _ _ ?_ j j.isLt
  intro i hi
  rw [hq, ← hread v hv, unpack_coeff, ite_eq_left hi]

-- The concrete program extracts and divides a solution whenever the affine system is consistent.
private def RAMRefinesRows : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F] {q n k : ℕ} (label : F ≃ Fin q) (a : Fin n ↪ F),
    k ≤ n → ∀ (S : Finset (Fin n)) (w : Fin n → F),
      let e := (S.card - k) / 2
      (∃ v, Equations a w S k e v) → ∃ v, Equations a w S k e v ∧ ∀ j : Fin k,
        (ramExecN decoder (timeFactor * (n + 1) ^ 3) (ramInit (decoderInput label k a S w))).regs j
          =
          (label (divideCoeffs e (fun i => v (k + e + i)) k v j)).val

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

-- Observation keeps the low program variables and the entire high-address memory, omitting only
-- the bounded range of scratch registers allocated by the compiler.
private def Obs (cut j : ℕ) := j < cut ∨ 128 ≤ j
private def Ag (cut : ℕ) (R S : Regs) := ∀ j, Obs cut j → R j = S j
private def reg (d : Var) := 5 + d.val
private def Simple (cut : ℕ) : RAMAddr → Prop
  | .imm _ => True
  | .dir i => i < cut
  | .ind _ => False

private theorem Ag.refl (cut : ℕ) (S : Regs) : Ag cut S S := fun _ _ => rfl
private theorem Ag.trans {cut : ℕ} {R S T : Regs} (h : Ag cut R S) (g : Ag cut S T) : Ag cut R T :=
  fun j hj => (h j hj).trans (g j hj)
private theorem Ag.mono {a b : ℕ} {R S : Regs} (h : Ag b R S) (hab : a ≤ b) : Ag a R S :=
  fun _ hj => h _ (hj.imp_left (fun x => x.trans_le hab))
private theorem Ag.write {cut : ℕ} {R S : Regs} (h : Ag cut R S) (j x : ℕ) :
    Ag cut (put R j x) (put S j x) := by
  intro l hl; by_cases he : l = j <;> simp [put, he, Function.update_of_ne, h _ hl]
private theorem Ag.hide {cut : ℕ} {R S : Regs} (h : Ag cut R S) {j x : ℕ} (ha : cut ≤ j) (hb : j <
    128) :
    Ag cut (put R j x) S := by
  intro l hl
  rw [put, Function.update_of_ne (show l ≠ j by unfold Obs at hl; omega)]
  exact h _ hl
private theorem Ag.arg {cut : ℕ} {R S : Regs} (h : Ag cut R S) {a : RAMAddr} (ha : Simple cut a) :
    valOf R a = valOf S a := by
  cases a with
  | imm => rfl
  | dir j => exact h j (Or.inl ha)
  | ind => exact ha.elim

private theorem set_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) {d : Var} {a : RAMAddr}
    (ha : Simple cut a) : Ag cut ((setR d a).exec n c R) (put S (reg d) (valOf S a)) := by
  change Ag _ (put R _ (valOf R a)) _; rw [h.arg ha]; exact h.write _ _
private theorem add_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) {d : Var} {a b : RAMAddr}
    (ha : Simple cut a) (hb : Simple cut b) :
    Ag cut ((addR d a b).exec n c R) (put S (reg d) (valOf S a + valOf S b)) := by
  change Ag _ (put R _ (valOf R a + valOf R b)) _; rw [h.arg ha, h.arg hb]; exact h.write _ _
private theorem sub_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) {d : Var} {a b : RAMAddr}
    (ha : Simple cut a) (hb : Simple cut b) :
    Ag cut ((subR d a b).exec n c R) (put S (reg d) (valOf S a - valOf S b)) := by
  change Ag _ (put R _ (valOf R a - valOf R b)) _; rw [h.arg ha, h.arg hb]; exact h.write _ _
private theorem peek_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) (hc : cut ≤ 100)
    {d : Var} {a : RAMAddr} (ha : Simple cut a) (hh : 128 ≤ valOf S a) :
    Ag cut ((peek d a).exec n c R) (put S (reg d) (S (valOf S a))) := by
  change Ag _ (put (put R 100 (valOf R a)) _ (put R 100 (valOf R a) (valOf R a))) _
  rw [h.arg ha]
  have h' : Ag cut (put R 100 (valOf S a)) S := h.hide hc (by decide)
  rw [h' _ (Or.inr hh)]; exact h'.write _ _
private theorem poke_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) (hc : cut ≤ 100)
    {a b : RAMAddr} (ha : Simple cut a) (hb : Simple cut b) (hh : 128 ≤ valOf S a) :
    Ag cut ((poke a b).exec n c R) (put S (valOf S a) (valOf S b)) := by
  change Ag _ (put (put R 100 (valOf R a - 128 + 128)) _ (valOf (put R 100 _) b)) _
  rw [h.arg ha, Nat.sub_add_cancel hh]
  have h' : Ag cut (put R 100 (valOf S a)) S := h.hide hc (by decide)
  rw [h'.arg hb]; exact h'.write _ _

-- Expose exact observable post-states using equations for primitive blocks; a test does not
-- change any observable register.
private lemma ifLt_exec {n c : ℕ} (a b : RAMAddr) (yes no : Cmd) (R : Regs) :
    let S := put R 98 (valOf R b - valOf R a)
    (ifLt a b yes no).exec n c R = if valOf R a < valOf R b then yes.exec n c S else no.exec n c
      S := by
  dsimp only
  change (if put R 98 (valOf R b - valOf R a) 98 = 0 then _ else _) = _
  simp only [put, Function.update_self, Nat.sub_eq_zero_iff_le]
  split_ifs <;> first | rfl | omega

private lemma low_input_exec {n c cut : ℕ} (d : Var) (a : RAMAddr) (R : Regs) (ha : Simple cut a)
    (hc : cut ≤ 95) (hb : 128 ≤ R 3) :
    Ag cut ((fromInput d a).exec n c R) (put R (reg d)
      (if valOf R a < 128 then R (R 3 + valOf R a) else R (valOf R a))) := by
  rw [fromInput, ifLt_exec]
  let x := valOf R a
  let S := put R 98 (128 - x)
  change Ag cut (if x < 128 then (seqs [addR 90 (.dir 3) a, peek d (v 90)]).exec n c S
    else (peek d a).exec n c S) (put R (reg d) (if x < 128 then R (R 3 + x) else R x))
  have hh98 : Ag cut S R := (Ag.refl cut R).hide (by omega) (by decide)
  have hs3 : S 3 = R 3 := by simp [S, put, Function.update_of_ne]
  by_cases hx : x < 128
  · rw [ite_eq_left hx, ite_eq_left hx]
    let T := put S 95 (R 3 + x)
    have hT : Ag cut T R := hh98.hide hc (by decide)
    have hbits : (addR 90 (.dir 3) a).exec n c S = T := by
      change put S 95 (S 3 + valOf S a) = _; rw [hs3, hh98.arg ha]
    change Ag _ ((peek d (v 90)).exec n c ((addR 90 (.dir 3) a).exec n c S)) _
    rw [hbits]
    change Ag _ (put (put T 100 (T 95)) (reg d) (put T 100 (T 95) (T 95))) _
    have hp : T 95 = R 3 + x := Function.update_self ..
    rw [hp]
    have h' : Ag cut (put T 100 (R 3 + x)) R := hT.hide (by omega) (by decide)
    rw [h' _ (Or.inr (by omega))]; exact h'.write _ _
  · rw [ite_eq_right hx, ite_eq_right hx]
    exact peek_obs hh98 (by omega) ha (by omega)

private theorem fromInput_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) (hc : cut ≤ 95) (hl : 3 <
    cut)
    {d : Var} {a : RAMAddr} (ha : Simple cut a) (hb : 128 ≤ S 3) :
    Ag cut ((fromInput d a).exec n c R) (put S (reg d)
      (if valOf S a < 128 then S (S 3 + valOf S a) else S (valOf S a))) := by
  have h3 := h 3 (Or.inl hl)
  apply (low_input_exec (cut := cut) d a R ha hc (h3 ▸ hb)).trans
  rw [h.arg ha, h3]
  by_cases hh : valOf S a < 128
  · rw [ite_eq_left hh, ite_eq_left hh, h _ (Or.inr (by omega))]; exact h.write _ _
  · rw [ite_eq_right hh, ite_eq_right hh, h _ (Or.inr (by omega))]; exact h.write _ _

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def bank (R : Regs) (i : ℕ) := R (if i < 128 then R 3 + i else i)
private theorem Ag.bank_eq {cut : ℕ} {R S : Regs} (h : Ag cut R S) (hl : 3 < cut) (hb : 128 ≤ S 3)
    (i : ℕ) :
    bank R i = bank S i := by
  simp only [bank, h 3 (Or.inl hl)]
  apply h; right; split_ifs <;> omega

private theorem input_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) (hc : cut ≤ 95) (hl : 3 < cut)
    {d : Var} {a : RAMAddr} (ha : Simple cut a) (hb : 128 ≤ S 3) :
    Ag cut ((fromInput d a).exec n c R) (put S (reg d) (bank S (valOf S a))) := by
  convert fromInput_obs h hc hl (d := d) ha hb using 3
  unfold bank; split_ifs <;> rfl

private theorem get_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) (hc : cut ≤ 94)
    {d : Var} {a b : RAMAddr} (ha : Simple cut a) (hb : Simple cut b) (hh : 128 ≤ valOf S a + valOf
      S b) :
    Ag cut ((getAt d a b).exec n c R) (put S (reg d) (S (valOf S a + valOf S b))) := by
  let i := valOf S a + valOf S b
  let T := put R 94 i
  have hT : Ag cut T S := h.hide hc (by decide)
  change Ag _ ((peek d (v 89)).exec n c (put R 94 (valOf R a + valOf R b))) _
  rw [h.arg ha, h.arg hb]
  have hptr : T 94 = i := Function.update_self ..
  change Ag _ (put (put T 100 (T 94)) _ (put T 100 (T 94) (T 94))) _
  rw [hptr]
  have h' : Ag cut (put T 100 i) S := hT.hide (by omega) (by decide)
  rw [h' i (Or.inr hh)]; exact h'.write _ _

private theorem put_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) (hc : cut ≤ 94)
    {a b x : RAMAddr} (ha : Simple cut a) (hb : Simple cut b) (hx : Simple cut x)
    (hh : 128 ≤ valOf S a + valOf S b) :
    Ag cut ((putAt a b x).exec n c R) (put S (valOf S a + valOf S b) (valOf S x)) := by
  let i := valOf S a + valOf S b
  let T := put R 94 i
  have hT : Ag cut T S := h.hide hc (by decide)
  change Ag _ ((poke (v 89) x).exec n c (put R 94 (valOf R a + valOf R b))) _
  rw [h.arg ha, h.arg hb]
  have hptr : T 94 = i := Function.update_self ..
  change Ag _ (put (put T 100 (T 94 - 128 + 128)) (T 94 - 128 + 128) (valOf (put T 100 (T 94 - 128
    + 128)) x)) _
  rw [hptr, Nat.sub_add_cancel hh]
  have h' : Ag cut (put T 100 i) S := hT.hide (by omega) (by decide)
  rw [h'.arg hx]; exact h'.write _ _

private def addressInRow (op : Fin 4) (q row y : ℕ) := match op.val with
  | 0 => row | 1 => row + 1 | 2 => row + 2 + y | _ => row + 2 + q + y
private def fieldCell (R : Regs) (op : Fin 4) (x y : ℕ) :=
  bank R (addressInRow op (R 2) (bank R (R 7 + x)) y)

private def rowMiddle (op : Fin 4) (b : RAMAddr) : Cmd := match op.val with
  | 0 => .skip | 1 => inc 86
  | 2 => seqs [addR 86 (v 86) (lit 2), addR 86 (v 86) b]
  | _ => seqs [addR 86 (v 86) (lit 2), addR 86 (v 86) (.dir 2), addR 86 (v 86) b]

private theorem middle_spec {cut n c : ℕ} {R S : Regs} (h : Ag cut R S) (hlo : 7 < cut) (hhi : cut
    ≤ 90)
    (op : Fin 4) (b : RAMAddr) (hb : Simple cut b) :
    let T := (rowMiddle op b).exec n c R
    Ag cut T S ∧ T 91 = addressInRow op (S 2) (R 91) (valOf S b) := by
  have h2 := h 2 (Or.inl (by omega))
  have hhide (T : Regs) (ht : Ag cut T S) (x : ℕ) : Ag cut (put T 91 x) S := ht.hide (by omega)
    (by decide)
  have part := hhide R h (R 91 + 2)
  have whole := hhide _ part (R 91 + 2 + S 2)
  have hw (T : Regs) (a : ℕ) : (put T 91 a) 91 = a := Function.update_self ..
  fin_cases op
  · exact ⟨h, rfl⟩
  · exact ⟨hhide R h _, hw R _⟩
  · constructor
    · exact hhide _ part _
    change put (put R 91 (R 91 + 2)) 91 (put R 91 (R 91 + 2) 91 + valOf (put R 91 (R 91 + 2)) b) 91
      = R 91 + 2 + valOf S b
    rw [hw, hw, part.arg hb]
  · let U := put R 91 (R 91 + 2)
    have hu : U 91 = R 91 + 2 := hw ..
    have hu2 : U 2 = S 2 := part 2 (Or.inl (by omega))
    let V := put U 91 (U 91 + U 2)
    have hv : Ag cut V S := hhide U part _
    change Ag cut (put V 91 (V 91 + valOf V b)) S ∧ put V 91 (V 91 + valOf V b) 91 = R 91 + 2 + S 2
      + valOf S b
    refine ⟨hhide _ hv _, ?_⟩
    rw [hw, hv.arg hb, show V 91 = U 91 + U 2 from hw U _, hu, hu2]

private theorem field_obs {n c cut : ℕ} {R S : Regs} (h : Ag cut R S) (hlo : 7 < cut) (hhi : cut ≤
    90)
    (op : Fin 4) (d : Var) (a b : RAMAddr) (ha : Simple cut a) (hb : Simple cut b) (hbase : 128 ≤ S
      3) :
    Ag cut ((fieldOp op d a b).exec n c R) (put S (reg d) (fieldCell S op (valOf S a) (valOf S
      b))) := by
  let i := S 7 + valOf S a
  let X := (addR 85 (v 2) a).exec n c R
  let Y := (fromInput 86 (v 85)).exec n c X
  let Z := (rowMiddle op b).exec n c Y
  have hx : X = put R 90 i := by
    change put R 90 (R 7 + valOf R a) = _; rw [h 7 (Or.inl hlo), h.arg ha]
  have hX : Ag cut X S := hx ▸ h.hide hhi (by decide)
  have hc3 := hX 3 (Or.inl (by omega))
  have hy := input_obs (n := n) (c := c) (cut := 95) (Ag.refl 95 X) le_rfl (by decide)
    (d := 86) (a := v 85) (by change 90 < 95; decide) (hc3 ▸ hbase)
  have hptr : valOf X (v 85) = i := by change X 90 = _; rw [hx]; exact Function.update_self ..
  rw [hptr, hX.bank_eq (by omega) hbase] at hy
  have hy91 : Y 91 = bank S i := (hy 91 (Or.inl (by decide))).trans (Function.update_self ..)
  have hY : Ag cut Y S := (hy.mono (by omega : cut ≤ 95)).trans
    (hX.hide (by change cut ≤ 91; omega) (by decide))
  obtain ⟨hZ, hz91⟩ := middle_spec (n := n) (c := c) hY hlo hhi op b hb
  have hz3 : Z 3 = S 3 := hZ 3 (Or.inl (by omega))
  have hz := input_obs (n := n) (c := c) (cut := 95) (Ag.refl 95 Z) le_rfl (by decide)
    (d := d) (a := v 86) (by change 91 < 95; decide) (hz3 ▸ hbase)
  change Ag 95 ((fromInput d (v 86)).exec n c Z) (put Z (reg d) (bank Z (Z 91))) at hz
  change Z 91 = _ at hz91
  rw [hz91, hy91, hZ.bank_eq (by omega) hbase] at hz
  exact (hz.mono (by omega : cut ≤ 95)).trans (hZ.write _ _)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

-- The last setup block reads fields at known addresses and restores the saved dimension.
private theorem restore_regs (s : RAMState) (base head row neg zlabel : ℕ) (hbase : 128 ≤ base)
    (hcursor : s.regs 3 = base + 128) (hhead : s.regs 0 + s.regs 0 + 5 = head)
    (hh : 5 ≤ head) (hr : 5 ≤ row) (hrow : s.regs head = row) (hneg : s.regs row = neg)
    (hzero : s.regs (neg + row + 2) = zlabel) :
    (bootTail.foldl stepStraight s).regs = put (put (put (put (put s.regs 3 base) 5 zlabel)
      (base + 3) zlabel) 6 (base + 1)) 1 (s.regs (base + 1)) := by
  let U := put (put (put s.regs 3 base) 1 (neg + row + 2)) 5 zlabel
  have hh1 : head ≠ 1 := by omega
  have hh3 : head ≠ 3 := by omega
  have hr1 : row ≠ 1 := by omega
  have hr3 : row ≠ 3 := by omega
  have hz1 : neg + row + 2 ≠ 1 := by omega
  have hz3 : neg + row + 2 ≠ 3 := by omega
  have h3n : base + 3 ≠ 6 := by omega
  have h3z : 3 ≠ base + 3 := by omega
  have h5z : 5 ≠ base + 3 := by omega
  have h1b : base + 1 ≠ 3 := by omega
  have h1f : base + 1 ≠ 5 := by omega
  have h1s : base + 1 ≠ 6 := by omega
  have h1o : base + 1 ≠ 1 := by omega
  ext j
  by_cases h1 : j = 1 <;> by_cases h6 : j = 6 <;> by_cases hp : j = base + 3 <;>
    by_cases h5 : j = 5 <;> by_cases h3 : j = 3 <;>
    simp_all [bootTail, stepStraight, ramStep, ramResolve, ramDestIndex, put, Function.update_of_ne]

private structure InputImage {F : Type*} [Field F] {q n : ℕ} (label : F ≃ Fin q)
    (k : ℕ) (a w : Fin n → F) (S : Finset (Fin n)) (R : Regs) : Prop where
  lengthWord : R 0 = n
  dimension : R 1 = k
  orderWord : R 2 = q
  baseWord : R 3 = heapStart n q
  unitWord : R 4 = (label 1).val
  zlabelWord : R 5 = (label 0).val
  input : ∀ j < heapStart n q, bank R j = (ramInit (decoderInput label k a S w)).regs j

set_option maxRecDepth 8000 in
private theorem setup_image {F : Type*} [Field F] {q n : ℕ} (label : F ≃ Fin q) (k : ℕ)
    (a w : Fin n → F) (S : Finset (Fin n)) :
    InputImage label k a w S (setup.foldl stepStraight (ramInit (decoderInput label k a S
      w))).regs := by
  let xs := decoderInput label k a S w
  let s := ramInit xs
  let base := heapStart n q
  let t := bootHead.foldl stepStraight s
  let u := ((List.range 128).flatMap saveOne).foldl stepStraight t
  have hbase : 128 ≤ base := by simp [base, heapStart]
  obtain ⟨ht3, hrest⟩ := boot_base label k a w S
  have saved := save_prefix t base hbase ht3 128 le_rfl
  have hout (j : ℕ) (hj : j ≠ 3) (hjb : j < base) : u.regs j = s.regs j :=
    (saved.outside j hj (Or.inl hjb)).trans (hrest j hj)
  have hins (j : ℕ) (hj : j ≠ 3) (hh : j < 128) : u.regs (base + j) = s.regs j :=
    (saved.inside j hh hj).trans (hrest j hj)
  have spec := input_cells label k a w S
  have hn : s.regs 0 = n := read_initial spec.1
  have hk : s.regs 1 = k := read_initial spec.2.1
  have hf : s.regs 2 = q := read_initial spec.2.2.1
  have hz : s.regs 3 = (label 0).val := read_initial spec.2.2.2.1
  have hu : s.regs 4 = (label 1).val := read_initial spec.2.2.2.2.1
  let i : Fin q := ⟨0, by have := (label 0).isLt; omega⟩
  let row := rowsOffset n q i
  let neg := (label (-label.symm i)).val
  have hrow : row = 5 + 2 * n + q := by simp [row, rowsOffset, i]
  have hi : row < base := by simp [hrow, base, heapStart]; omega
  have hneg := (label (-label.symm i)).isLt
  have hprod := Nat.mul_le_mul_right (2 + 2 * q) (show 1 ≤ q by have := i.isLt; omega)
  have hsafe : neg + row + 2 < base := by dsimp [neg, base, heapStart]; rw [hrow]; omega
  have hhead : 5 + 2 * n < base := by simp [base, heapStart]; omega
  have hi0 : s.regs (5 + 2 * n) = row := by simpa [i] using read_initial (spec.2.2.2.2.2.2.2.1 i)
  have hnegval : s.regs row = neg := by
    have h := spec.2.2.2.2.2.2.2.2 i 0 (by omega)
    simpa only [Nat.add_zero] using read_initial (h.trans (row_cells label i).1)
  have hsum : s.regs (neg + row + 2) = (label 0).val := by
    have h := spec.2.2.2.2.2.2.2.2 i (2 + neg) (by dsimp [neg]; omega)
    have g := read_initial (h.trans ((row_cells label i).2.2.1 (label (-label.symm i))))
    simpa [s, xs, neg, row, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using g
  have hu0 : u.regs 0 = n := (hout 0 (by decide) (by omega)).trans hn
  have he := restore_regs u base (5 + 2 * n) row neg (label 0).val hbase saved.cursor
    (by rw [hu0]; omega) (by omega) (by omega) ((hout _ (by omega) hhead).trans hi0)
    ((hout _ (by omega) hi).trans hnegval) ((hout _ (by omega) hsafe).trans hsum)
  rw [setup_split, List.foldl_append, List.foldl_append]
  change InputImage _ _ _ _ _ (bootTail.foldl stepStraight u).regs
  rw [he, hins 1 (by decide) (by decide), hk]
  let z := put (put (put (put (put u.regs 3 base) 5 (label 0).val) (base + 3) (label 0).val) 6
    (base + 1)) 1 k
  have zbase : z 3 = base := by
    simp only [put, ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, Function.update_of_ne,
      Nat.reduceEqDiff, z]
    rw [Function.update_of_ne (by omega)]; rfl
  change InputImage _ _ _ _ _ z
  refine ⟨?_, Function.update_self .., ?_, zbase, ?_, ?_, ?_⟩
  · simpa [z, put, Function.update_of_ne, show 0 ≠ base + 3 by omega] using hu0
  · simpa [z, put, Function.update_of_ne, show 2 ≠ base + 3 by omega] using (hout 2 (by decide)
    (by omega)).trans hf
  · simpa [z, put, Function.update_of_ne, show 4 ≠ base + 3 by omega] using (hout 4 (by decide)
    (by omega)).trans hu
  · simp [z, put, Function.update_of_ne, show 5 ≠ base + 3 by omega]
  · intro j hj
    change z (if j < 128 then z 3 + j else j) = s.regs j
    rw [zbase]
    by_cases hsmall : j < 128
    · rw [ite_eq_left hsmall]
      by_cases h3 : j = 3
      · subst j; simp [z, put, Function.update_of_ne, hz, show base + 3 ≠ 1 by omega, show base + 3
        ≠ 6 by omega]
      · simpa [z, put, Function.update_of_ne, show base + j ≠ 1 by omega, show base + j ≠
        3 by omega,
          show base + j ≠ 5 by omega, show base + j ≠ 6 by omega, h3] using hins j h3 hsmall
    · rw [ite_eq_right hsmall]
      simpa [z, put, Function.update_of_ne, show j ≠ 1 by omega, show j ≠ 3 by omega,
        show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ base + 3 by omega] using hout j
          (by omega) hj

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def opValue {F : Type*} [Field F] (op : Fin 4) (a b : F) : F := match op.val with
  | 0 => -a | 1 => a⁻¹ | 2 => a + b | _ => a * b

private def FieldGood {F : Type*} [Field F] {q : ℕ} (label : F ≃ Fin q) (R : Regs) : Prop :=
  ∀ op a b, fieldCell R op (label a).val (label b).val = (label (opValue op a b)).val

private theorem bank_of_ag {R S : Regs} (h : Ag 8 R S) (hb : 128 ≤ S 3) (op : Fin 4) (x y : ℕ) :
    fieldCell R op x y = fieldCell S op x y := by
  simp only [fieldCell, h 2 (Or.inl (by decide)), h 7 (Or.inl (by decide)), h.bank_eq (by decide)
    hb]

private theorem image_field {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q}
    {a w : Fin n → F} {S : Finset (Fin n)} {R : Regs} (img : InputImage lab k a w S R)
    (h7 : R 7 = 5 + 2 * n) : FieldGood lab R := by
  intro op x y
  let i := lab x
  let j := lab y
  let row := rowsOffset n q i
  have gr := img.input
  have hc := input_cells lab k a w S
  have hmul := Nat.mul_le_mul_right (2 + 2 * q) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hmul
  have hrange (t : ℕ) (ht : t < 2 + 2 * q) : row + t < heapStart n q := by
    simp only [row, rowsOffset, heapStart]; omega
  have hoff : bank R (5 + 2 * n + i.val) = row :=
    (gr _ (by unfold heapStart; have := i.isLt; omega)).trans (read_initial (hc.2.2.2.2.2.2.2.1 i))
  have cell {t z : ℕ} (h : t < 2 + 2 * q) (he : (tableRow lab i)[t]? = some z) : bank R (row + t) =
    z :=
    (gr _ (hrange t h)).trans (read_initial ((hc.2.2.2.2.2.2.2.2 i t h).trans he))
  obtain ⟨hneg, hinv, hadd, hm⟩ := row_cells lab i
  change bank R (addressInRow op (R 2) (bank R (R 7 + i.val)) j.val) = _
  rw [h7, hoff, img.orderWord]
  fin_cases op
  · simpa [addressInRow, opValue, i] using cell (t := 0) (by omega) hneg
  · simpa [addressInRow, opValue, i] using cell (t := 1) (by omega) hinv
  · simpa [addressInRow, opValue, i, j, Nat.add_assoc] using
      cell (by have := j.isLt; omega) (hadd j)
  · simpa [addressInRow, opValue, i, j, Nat.add_assoc] using cell (by have := j.isLt; omega) (hm j)

private theorem Ag.image {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q}
    {a w : Fin n → F} {S : Finset (Fin n)} {R T : Regs} (h : Ag 6 T R) (img : InputImage lab k a w
      S R) :
    InputImage lab k a w S T := by
  have hb : 128 ≤ R 3 := by rw [img.baseWord]; simp [heapStart]
  exact ⟨(h 0 (Or.inl (by decide))).trans img.lengthWord, (h 1 (Or.inl (by decide))).trans
    img.dimension,
    (h 2 (Or.inl (by decide))).trans img.orderWord, (h 3 (Or.inl (by decide))).trans img.baseWord,
    (h 4 (Or.inl (by decide))).trans img.unitWord, (h 5 (Or.inl (by decide))).trans img.zlabelWord,
    fun j hj => (h.bank_eq (by decide) hb j).trans (img.input j hj)⟩

private theorem image_put_data {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q}
    {a w : Fin n → F} {S : Finset (Fin n)} {R : Regs} (img : InputImage lab k a w S R) {p : ℕ}
    (hp : heapStart n q + 128 ≤ p) (x : ℕ) : InputImage lab k a w S (put R p x) := by
  have hb : 128 ≤ heapStart n q := by simp [heapStart]
  have saved (j : ℕ) (hj : j < heapStart n q + 128) : put R p x j = R j := Function.update_of_ne
    (by omega) ..
  refine ⟨(saved 0 (by omega)).trans img.lengthWord, (saved 1 (by omega)).trans img.dimension,
    (saved 2 (by omega)).trans img.orderWord, (saved 3 (by omega)).trans img.baseWord,
    (saved 4 (by omega)).trans img.unitWord, (saved 5 (by omega)).trans img.zlabelWord, ?_⟩
  intro j hj
  rw [← img.input j hj, bank, bank, saved 3 (by omega)]
  apply saved; split_ifs <;> first | omega | rw [img.baseWord]; omega

private theorem simple_var {cut : ℕ} (d : Var) (h : reg d < cut) : Simple cut (v d) := h
private theorem simple_down {cut : ℕ} {a : RAMAddr} (h : Simple cut a) {cut' : ℕ} (hg : cut ≤
    cut') : Simple cut' a := by
  cases a with
  | imm => trivial
  | dir i => exact Nat.lt_of_lt_of_le h hg
  | ind => exact h.elim

-- Subtraction composes the table-based negation and addition, hiding its temporary label.
private theorem minus_cell {n c cut : ℕ} {R T : Regs} (h : Ag cut R T) (hlo : 7 < cut) (hhi : cut ≤
    89)
    (d : Var) (a b : RAMAddr) (ha : Simple cut a) (hb : Simple cut b) (hbase : 128 ≤ T 3) :
    Ag cut ((minusF d a b).exec n c R) (put T (reg d)
      (fieldCell T 2 (valOf T a) (fieldCell T 0 (valOf T b) 0))) := by
  let X := (fieldOp 0 84 b).exec n c R
  have hr3 := h 3 (Or.inl (by omega))
  have hx := field_obs (n := n) (c := c) (Ag.refl 90 R) (by decide) le_rfl 0 84 b (lit 0)
    (simple_down hb (by omega)) trivial (hr3 ▸ hbase)
  have h8 := h.mono (by omega : 8 ≤ cut)
  change Ag 90 X (put R 89 (fieldCell R 0 (valOf R b) 0)) at hx
  rw [h.arg hb, bank_of_ag h8 hbase] at hx
  let z := fieldCell T 0 (valOf T b) 0
  have hxt : Ag cut X T := (hx.mono (by omega : cut ≤ 90)).trans (h.hide hhi (by decide))
  have hx89 : valOf X (v 84) = z := (hx 89 (Or.inl (by decide))).trans (Function.update_self ..)
  have hx3 := hxt 3 (Or.inl (by omega))
  have hy := field_obs (n := n) (c := c) (Ag.refl 90 X) (by decide) le_rfl 2 d a (v 84)
    (simple_down ha (by omega)) (simple_var _ (by decide)) (hx3 ▸ hbase)
  rw [hxt.arg ha, hx89, bank_of_ag (hxt.mono (by omega)) hbase] at hy
  exact (hy.mono (by omega : cut ≤ 90)).trans (hxt.write _ _)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private theorem count_invariant {N c : ℕ} {f : Regs → Regs} (P : ℕ → Regs → Prop)
    (step : ∀ j < N, ∀ T, P j T → P (j + 1) (put (f T) c (N - (j + 1))))
    (rem j : ℕ) (hj : j + rem = N) (R : Regs) (hp : P j R) : P N (runCount f c rem R) := by
  induction rem generalizing j R with
  | zero => simpa using hj ▸ hp
  | succ rem ih =>
    have h' := step j (by omega) R hp
    rw [show N - (j + 1) = rem by omega] at h'
    exact ih (j + 1) (by omega) _ h'

private theorem scan_invariant (n c : ℕ) (i : Var) (b : Cmd) (P : ℕ → Regs → Prop) (R : Regs)
    (hc : 110 ≤ c) (start : P 0 R)
    (frameC : ∀ j T z, P j T → P j (put T c z))
    (frameI : ∀ j T z, P j T → P j (put T (reg i) z))
    (step : ∀ j < n + 1, ∀ T, P j T → T (reg i) = j →
      let U := b.exec n (c + 1) T
      P (j + 1) U ∧ U (reg i) = j) : P (n + 1) ((scan i b).exec n c R) := by
  let f := (seqs [b, inc i]).exec n (c + 1)
  let T := put (put R (reg i) 0) c (n + 1)
  have hi : reg i ≠ c := by unfold reg; have := i.isLt; omega
  have ht : P 0 T ∧ T (reg i) = 0 := ⟨frameC _ _ _ (frameI _ _ _ start), by simp [T, put,
    Function.update_of_ne hi]⟩
  have st (j : ℕ) (hj : j < n + 1) (A : Regs) (hA : P j A ∧ A (reg i) = j) :
      let U := put (f A) c (n + 1 - (j + 1))
      P (j + 1) U ∧ U (reg i) = j + 1 := by
    let Z := b.exec n (c + 1) A
    obtain ⟨hP, hI⟩ := step j hj A hA.1 hA.2
    change P (j + 1) (put (put Z (reg i) (Z (reg i) + 1)) c _) ∧ _
    refine ⟨frameC _ _ _ (frameI _ _ _ hP), ?_⟩
    change put (put Z (reg i) (Z (reg i) + 1)) c _ (reg i) = _
    simp [put, Function.update_of_ne hi, show Z (reg i) = j from hI]
  exact (count_invariant (fun j A => P j A ∧ A (reg i) = j) st (n + 1) 0 (by omega) T ht).1

private def axpyCell := seqs [getAt 34 (v 26) (v 33), fieldOp 3 35 (v 32) (v 34),
  getAt 36 (v 28) (v 33), minusF 36 (v 36) (v 35), putAt (v 28) (v 33) (v 36)]

private theorem field_hidden {R : Regs} {p : ℕ} (hlo : 8 ≤ p) (hhi : p < 128) (x : ℕ) (hb : 128 ≤ R
    3) :
    fieldCell (put R p x) = fieldCell R := by
  funext op a b
  exact bank_of_ag ((Ag.refl 8 R).hide hlo hhi) hb op a b

private theorem axpy_cell_correct {F : Type*} [Field F] {q : ℕ} {lab : F ≃ Fin q} (n c : ℕ)
    (R : Regs)
    (hbase : 128 ≤ R 3) (good : FieldGood lab R) (a x y : F)
    (hp : 128 ≤ R 31) (hr : 128 ≤ R 33) (ha : R 37 = (lab a).val)
    (hx : R (R 31 + R 38) = (lab x).val) (hy : R (R 33 + R 38) = (lab y).val) :
    Ag 39 (axpyCell.exec n c R) (put R (R 33 + R 38) (lab (y - a * x)).val) := by
  let p := R 31 + R 38
  let r := R 33 + R 38
  let A := put R 39 (lab x).val
  let B := put A 40 (lab (a * x)).val
  let C := put B 41 (lab y).val
  let D := put C 41 (lab (y - a * x)).val
  let V := (getAt 34 (v 26) (v 33)).exec n c R
  have h1 : Ag 89 V A := by
    have h := get_obs (n := n) (c := c) (Ag.refl 89 R) (by decide) (d := 34) (a := v 26) (b := v 33)
      (simple_var _ (by decide)) (simple_var _ (by decide)) (by change 128 ≤ R 31 + R 38; omega)
    change Ag 89 V (put R 39 (R p)) at h
    simpa only [A, p, hx] using h
  let W := (fieldOp 3 35 (v 32) (v 34)).exec n c V
  have ha3 : A 3 = R 3 := rfl
  have h2 : Ag 89 W B := by
    have h := field_obs (n := n) (c := c) h1 (by decide) (by decide) 3 35 (v 32) (v 34)
      (simple_var _ (by decide)) (simple_var _ (by decide)) (ha3 ▸ hbase)
    change Ag 89 W (put A 40 (fieldCell A 3 (A 37) (A 39))) at h
    simpa only [B, show A 37 = (lab a).val from ha, show A 39 = (lab x).val from
      Function.update_self ..,
      show fieldCell A = fieldCell R from field_hidden (by decide : 8 ≤ 39) (by decide) _ hbase,
      show fieldCell R 3 (lab a).val (lab x).val = (lab (a * x)).val from good 3 a x] using h
  let X := (getAt 36 (v 28) (v 33)).exec n c W
  have h3 : Ag 89 X C := by
    have h := get_obs (n := n) (c := c) h2 (by decide) (d := 36) (a := v 28) (b := v 33)
      (simple_var _ (by decide)) (simple_var _ (by decide)) (by change 128 ≤ R 33 + R 38; omega)
    change Ag 89 X (put B 41 (B r)) at h
    have he : B r = R r := by dsimp [B, A, put]; rw [Function.update_of_ne (by dsimp [r]; omega),
      Function.update_of_ne (by dsimp [r]; omega)]
    simpa only [C, he, r, hy] using h
  let Y := (minusF 36 (v 36) (v 35)).exec n c X
  have h4 : Ag 89 Y D := by
    have h := minus_cell (n := n) (c := c) h3 (by decide) le_rfl 36 (v 36) (v 35)
      (simple_var _ (by decide)) (simple_var _ (by decide)) hbase
    change Ag 89 Y (put C 41 (fieldCell C 2 (C 41) (fieldCell C 0 (C 40) 0))) at h
    have he : fieldCell C = fieldCell R := (field_hidden (by decide : 8 ≤ 41) (by decide) _
      (R := B) hbase).trans
      ((field_hidden (by decide : 8 ≤ 40) (by decide) _ (R := A) hbase).trans
        (field_hidden (by decide : 8 ≤ 39) (by decide) _ (R := R) hbase))
    have hneg : fieldCell R 0 (lab (a * x)).val 0 = (lab (-(a * x))).val := by
      have h' := good 0 (a * x) (0:F)
      simpa [fieldCell, addressInRow, opValue] using h'
    have hsum : fieldCell R 2 (lab y).val (lab (-(a * x))).val = (lab (y - a * x)).val := by
      simpa [opValue, sub_eq_add_neg] using good 2 y (-(a * x))
    simpa only [D, he, show C 41 = (lab y).val from rfl, show C 40 = (lab (a * x)).val from rfl,
      hneg, hsum] using h
  have h5 := put_obs (n := n) (c := c) h4 (by decide) (a := v 28) (b := v 33) (x := v 36)
    (simple_var _ (by decide)) (simple_var _ (by decide)) (simple_var _ (by decide))
    (by change 128 ≤ R 33 + R 38; omega)
  have frame : Ag 39 D R := ((((Ag.refl 39 R).hide (by decide : 39 ≤ 39) (by decide)).hide
    (by decide : 39 ≤ 40) (by decide)).hide (by decide : 39 ≤ 41) (by decide)).hide (by decide : 39
      ≤ 41) (by decide)
  exact (h5.mono (by decide : 39 ≤ 89)).trans (frame.write _ _)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def patch (R : Regs) (p len : ℕ) (f : ℕ → ℕ) : Regs :=
  fun i => if p ≤ i ∧ i < p + len then f (i - p) else R i

private theorem patch_zero (R : Regs) (p : ℕ) (f : ℕ → ℕ) : patch R p 0 f = R := by
  funext j; simp [patch]
private theorem patch_out (R : Regs) (p len : ℕ) (f : ℕ → ℕ) (j : ℕ) (hj : j < p ∨ p + len ≤ j) :
    patch R p len f j = R j := by simp [patch, show ¬(p ≤ j ∧ j < p + len) by omega]
private theorem patch_in (R : Regs) (p len : ℕ) (f : ℕ → ℕ) (j : ℕ) (hj : j < len) :
    patch R p len f (p + j) = f j := by simp [patch, hj]
private theorem patch_succ (R : Regs) (p j : ℕ) (f : ℕ → ℕ) :
    patch R p (j + 1) f = put (patch R p j f) (p + j) (f j) := by
  funext l
  by_cases hh : l = p + j
  · subst l; simp [patch_in, put]
  · rw [put, Function.update_of_ne hh]; simp only [patch]; split_ifs <;> first | rfl | omega

private theorem image_patch {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q}
    {a w : Fin n → F} {S : Finset (Fin n)} {R : Regs} (img : InputImage lab k a w S R) {p : ℕ}
    (hp : heapStart n q + 128 ≤ p) (t : ℕ) (f : ℕ → ℕ) : InputImage lab k a w S (patch R p t f) :=
      by
  induction t with
  | zero => simpa [patch_zero] using img
  | succ j ih => rw [patch_succ]; exact image_put_data ih (by omega) _

private theorem axpy_row_correct {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q}
    {a w : Fin n → F} {S : Finset (Fin n)} {R : Regs} (img : InputImage lab k a w S R)
    (hdr : R 7 = 5 + 2 * n) {c : ℕ} (hc : 110 ≤ c) (hc' : c < 128) (factor : F) (x y : ℕ → F)
    (src : ℕ) (dest : ℕ) (hsrc : R 31 = src) (hdest : R 33 = dest) (hf : R 37 = (lab factor).val)
    (hs : heapStart n q + 128 ≤ src) (hd : heapStart n q + 128 ≤ dest)
    (sep : src + n + 1 ≤ dest ∨ dest + n + 1 ≤ src)
    (hx : ∀ j < n + 1, R (src + j) = (lab (x j)).val)
    (hy : ∀ j < n + 1, R (dest + j) = (lab (y j)).val) :
    Ag 38 ((scan 33 axpyCell).exec n c R) (patch R dest (n + 1) (fun j => (lab (y j - factor * x
      j)).val)) := by
  let f := fun j => (lab (y j - factor * x j)).val
  let B := fun j => patch R dest j f
  have hbase : 128 ≤ heapStart n q := by simp [heapStart]
  have low (t r : ℕ) (hr : r < 128) : B t r = R r := patch_out _ _ _ _ r (Or.inl (by omega))
  apply scan_invariant n c 33 axpyCell (fun j T => Ag 38 T (B j)) R hc
  · simpa [B, patch_zero] using Ag.refl 38 R
  · intro j T v h; exact h.hide (by omega) hc'
  · intro j T v h; exact h.hide (by decide) (by decide)
  · intro j hj T ht hidx
    let b := B j
    have hread (r : ℕ) (hr : r < 38) : T r = R r := (ht _ (Or.inl hr)).trans (low _ _ (by omega))
    have tp : T 31 = src := (hread 31 (by decide)).trans hsrc
    have tr : T 33 = dest := (hread 33 (by decide)).trans hdest
    have tf : T 37 = (lab factor).val := (hread 37 (by decide)).trans hf
    have ti : T 38 = j := hidx
    have imt := (ht.mono (by decide : 6 ≤ 38)).image (image_patch img hd j f)
    have srcj : T (T 31 + T 38) = (lab (x j)).val := by
      rw [tp, ti, ht _ (Or.inr (by omega))]; exact (patch_out _ _ _ _ _ (by omega)).trans (hx j hj)
    have dstj : T (T 33 + T 38) = (lab (y j)).val := by
      rw [tr, ti, ht _ (Or.inr (by omega))]; exact (patch_out _ _ _ _ _ (Or.inr le_rfl)).trans
        (hy j hj)
    have cell := axpy_cell_correct n (c + 1) T (imt.baseWord ▸ hbase)
      (image_field imt ((hread _ (by decide)).trans hdr)) factor (x j) (y j) (by omega) (by omega)
        tf srcj dstj
    rw [tr, ti] at cell
    constructor
    · change Ag 38 _ (patch R dest (j + 1) f)
      rw [patch_succ]; exact (cell.mono (by decide : 38 ≤ 39)).trans (ht.write _ _)
    · exact (cell 38 (Or.inl (by decide))).trans ((Function.update_of_ne (by omega) _ T).trans ti)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def outOne (j : ℕ) : List RAMInstr := [.load (.ind 127), .store (.dir j), .load (.dir 127),
  .add (.imm 1), .store (.dir 127)]
private def outStart : List RAMInstr := [.load (v 3), .store (.dir 127)]
private def outLast : List RAMInstr := [.load (.ind 127), .store (.dir 127)]
private theorem finish_parts : finishBlock = outStart ++ (List.range 127).flatMap outOne ++
    outLast := rfl

private theorem out_prefix (s : RAMState) (base : ℕ) (hb : 128 ≤ base) (h : s.regs 127 = base)
    (t : ℕ) (ht : t ≤ 127) : let z := ((List.range t).flatMap outOne).foldl stepStraight s
    z.regs 127 = base + t ∧ (∀ j < t, z.regs j = s.regs (base + j)) ∧
    ∀ j, t ≤ j → j ≠ 127 → z.regs j = s.regs j := by
  induction t with
  | zero => exact ⟨h, by simp, fun _ _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨hc, hold, hsame⟩ := ih (by omega)
    let z := ((List.range t).flatMap outOne).foldl stepStraight s
    let T := (outOne t).foldl stepStraight z
    have hreg : T.regs = put (put z.regs t (s.regs (base + t))) 127 (base + t + 1) := by
      have hc' : z.regs 127 = base + t := hc
      have hz : z.regs (base + t) = s.regs (base + t) := hsame _ (by omega) (by omega)
      simp [T, outOne, stepStraight, ramStep, ramResolve, ramDestIndex, put, hc', hz,
        Function.update_of_ne,
        show 127 ≠ t by omega]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.foldl_append]
    change T.regs 127 = _ ∧ _ ∧ _
    rw [hreg]
    refine ⟨by simp [put, Nat.add_assoc], ?_, ?_⟩
    · intro j hj
      by_cases he : j = t
      · subst j; simp [put, Function.update_of_ne, show t ≠ 127 by omega]
      · simpa [put, Function.update_of_ne he, Function.update_of_ne (show j ≠ 127 by omega)] using
        hold j (by omega)
    · intro j hj he
      simpa [put, Function.update_of_ne he, Function.update_of_ne (show j ≠ t by omega)] using
        hsame j (by omega) he

private lemma finish_tail (s a b : RAMState) (j : ℕ) (hbase : 128 ≤ s.regs 8)
    (same : ∀ l ≠ 127, a.regs l = s.regs l) (cb : b.regs 127 = s.regs 8 + 127)
    (low : ∀ j < 127, b.regs j = a.regs (s.regs 8 + j))
    (high : ∀ l, 127 ≤ l → l ≠ 127 → b.regs l = a.regs l) :
    (outLast.foldl stepStraight b).regs j = if j < 128 then s.regs (s.regs 8 + j) else s.regs j :=
      by
  change put b.regs 127 (b.regs (b.regs 127)) j = _
  rw [cb]
  rcases lt_trichotomy j 127 with hj | rfl | hj
  · rw [ite_eq_left (by omega), put, Function.update_of_ne hj.ne, low _ hj, same _ (by omega)]
  · simp only [put, Function.update_self, show 127 < 128 by decide, ↓reduceIte]
    exact (high _ (by omega) (by omega)).trans (same _ (by omega))
  · rw [ite_eq_right (by omega), put, Function.update_of_ne hj.ne', high j hj.le hj.ne',
    same _ hj.ne']

private theorem finish_regs (s : RAMState) (hbase : 128 ≤ s.regs 8) (j : ℕ) :
    (finishBlock.foldl stepStraight s).regs j = if j < 128 then s.regs (s.regs 8 + j) else s.regs
      j := by
  rw [finish_parts, List.foldl_append, List.foldl_append]
  let a := outStart.foldl stepStraight s
  have ha : a.regs = put s.regs 127 (s.regs 8) := rfl
  have same (l : ℕ) (h : l ≠ 127) : a.regs l = s.regs l := by rw [ha, put, Function.update_of_ne h]
  have copy := out_prefix a (s.regs 8) hbase (show a.regs 127 = s.regs 8 from rfl) 127 le_rfl
  exact finish_tail s a (((List.range 127).flatMap outOne).foldl stepStraight a) j hbase same
    copy.1 copy.2.1 copy.2.2

private def copyCase := ifLt (v 46) (.dir 1) (ifLt (v 46) (lit 128) .skip
  (seqs [getAt 47 (v 3) (v 46), poke (v 46) (v 47)])) .skip
private def copyHigh := scan 46 copyCase

private theorem copy_one (n c : ℕ) (R : Regs) (hb : 128 ≤ R 8) :
    Ag 52 (copyCase.exec n c R) (if R 51 < R 1 ∧ 128 ≤ R 51 then put R (R 51) (R (R 8 + R 51)) else
      R) := by
  rw [copyCase, ifLt_exec]
  let A := put R 98 (R 1 - R 51)
  have hA : Ag 89 A R := (Ag.refl 89 R).hide (by decide) (by decide)
  change Ag 52 (if R 51 < R 1 then (ifLt (v 46) (lit 128) .skip _).exec n c A else A) _
  by_cases hk : R 51 < R 1
  · rw [ite_eq_left hk, ifLt_exec]
    let B := put A 98 (128 - R 51)
    have hB : Ag 89 B R := hA.hide (by decide) (by decide)
    change Ag 52 (if R 51 < 128 then B else (seqs [getAt 47 (v 3) (v 46), poke (v 46) (v 47)]).exec
      n c B) _
    by_cases hs : R 51 < 128
    · rw [ite_eq_left hs, ite_eq_right (by omega)]; exact hB.mono (by decide)
    · rw [ite_eq_right hs, ite_eq_left ⟨hk, by omega⟩]
      have hg := get_obs (n := n) (c := c) hB (by decide) (d := 47) (a := v 3) (b := v 46)
        (simple_var _ (by decide)) (simple_var _ (by decide)) (by change 128 ≤ R 8 + R 51; omega)
      let U := put R 52 (R (R 8 + R 51))
      change Ag 89 _ U at hg
      have hw := poke_obs (n := n) (c := c) hg (by decide) (a := v 46) (b := v 47)
        (simple_var _ (by decide)) (simple_var _ (by decide)) (by change 128 ≤ R 51; omega)
      exact (hw.mono (by decide : 52 ≤ 89)).trans (((Ag.refl 52 R).hide le_rfl (by decide : 52 <
        128)).write _ _)
  · rw [ite_eq_right hk, ite_eq_right (by omega)]; exact hA.mono (by decide)

private theorem copy_high_correct (n c : ℕ) (R : Regs) (hc : 110 ≤ c) (hc' : c < 128) (hk : R 1 ≤ n)
    (hb : 128 ≤ R 8) (hn : n < R 8) : let Z := copyHigh.exec n c R
    Z 8 = R 8 ∧ ∀ j < R 1, (if j < 128 then Z (Z 8 + j) else Z j) = R (R 8 + j) := by
  let P := fun t (T : Regs) => T 8 = R 8 ∧ T 1 = R 1 ∧ (∀ j, T (R 8 + j) = R (R 8 + j)) ∧
    ∀ j, 128 ≤ j → j < R 1 → j < t → T j = R (R 8 + j)
  have frame {t : ℕ} {T U : Regs} (hp : P t T) (hA : Ag 9 U T) : P t U := by
    obtain ⟨hp8, hp1, hi, ho⟩ := hp
    exact ⟨(hA 8 (Or.inl (by decide))).trans hp8, (hA 1 (Or.inl (by decide))).trans hp1,
      fun j => (hA _ (Or.inr (by omega))).trans (hi j), fun j h1 h2 h3 => (hA _ (Or.inr h1)).trans
        (ho _ h1 h2 h3)⟩
  have hp := scan_invariant n c 46 copyCase P R hc ⟨rfl, rfl, fun _ => rfl, by simp⟩
    (fun _ T _ hg => frame hg ((Ag.refl 9 T).hide (by omega) hc'))
    (fun _ T _ hg => frame hg ((Ag.refl 9 T).hide (by decide) (by decide)))
  obtain ⟨hz8, _, hi, ho⟩ := hp (by
    intro j hj T ht hidx
    obtain ⟨ht8, ht1, hi, ho⟩ := ht
    change T 51 = j at hidx
    have hcase := copy_one n (c + 1) T (ht8 ▸ hb)
    rw [hidx, ht1, ht8, hi] at hcase
    split_ifs at hcase with hwr
    · let U := put T j (R (R 8 + j))
      have uh (l : ℕ) (hl : l ≠ j) : U l = T l := Function.update_of_ne hl ..
      have hP : P (j + 1) U := ⟨(uh _ (by omega)).trans ht8, (uh _ (by omega)).trans ht1,
        fun l => (uh _ (by omega)).trans (hi l), fun l hh hk' hlt => by
          by_cases he : l = j
          · subst l; exact Function.update_self ..
          · exact (uh l he).trans (ho l hh hk' (by omega))⟩
      exact ⟨frame hP (hcase.mono (by decide)), (hcase 51 (Or.inl (by decide))).trans ((uh _
        (by omega)).trans hidx)⟩
    · exact ⟨frame (T := T) ⟨ht8, ht1, hi, fun l hh hk' hlt => ho l hh hk' (by omega)⟩ (hcase.mono
      (by decide)),
        (hcase 51 (Or.inl (by decide))).trans hidx⟩)
  refine ⟨hz8, fun j hj => ?_⟩
  split_ifs with hs
  · change copyHigh.exec n c R ((scan 46 copyCase).exec n c R 8 + j) = _
    rw [hz8]; exact hi j
  · exact ho j (by omega) hj (by omega)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def coreCmd := seqs [prepareWorkspace, makeRows, solveRows, quotient]

private def HeapDecodes : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F] {q n k : ℕ} (label : F ≃ Fin q) (a : Fin n ↪ F),
    k ≤ n → ∀ (S : Finset (Fin n)) (w : Fin n → F) (R : Regs), InputImage label k a w S R →
      let e := (S.card - k) / 2
      let Z := coreCmd.exec n 110 R
      (∃ v, Equations a w S k e v) →
        Z 1 = k ∧ 128 ≤ Z 8 ∧ n < Z 8 ∧ ∃ v, Equations a w S k e v ∧ ∀ j : Fin k,
          Z (Z 8 + j) = (label (divideCoeffs e (fun i => v (k + e + i)) k v j)).val

private lemma eq_halt {p : List RAMInstr} {s : RAMState} {i j : ℕ}
    (hi : p.length ≤ (ramExecN p i s).pc) (hj : p.length ≤ (ramExecN p j s).pc) :
    ramExecN p i s = ramExecN p j s := by
  rcases le_total i j with h | h
  · exact (ramExecN_eq_of_halted hi h).symm
  · exact ramExecN_eq_of_halted hj h

set_option maxRecDepth 8000 in
private theorem fixed_machine_output (xs : List ℕ) (n : ℕ) (hlen : (ramInit xs).regs 0 = n) :
    let s := ramInit xs
    let b := setup.foldl stepStraight s
    let Z := decodeCmd.exec n 110 b.regs
    128 ≤ Z 8 → ∀ j, (ramExecN decoder (timeFactor * (n + 1) ^ 3) s).regs j =
      if j < 128 then Z (Z 8 + j) else Z j := by
  let s := ramInit xs
  let b := setup.foldl stepStraight s
  have code : AtCode decoder 0 decoder := fun i _ => by simp
  have hb : Hits decoder s b setup.length := ⟨_, le_rfl, straight_run s code.left.left
    setup_straight⟩
  have hbp : b.pc = setup.length := by simpa [b, s, ramInit] using foldStraight_pc setup s
  obtain ⟨t, ht, htp, _, htr⟩ := cmd_sim decodeCmd (p := decoder) (pc := setup.length) (c := 110)
    (n := n) (by decide) (by decide) code.left.right b hbp ((setup_length_reg s).trans hlen)
  have hfin : AtCode decoder t.pc finish := by
    rw [htp]; simpa only [List.length_append, compile_length, Nat.zero_add] using code.right
  rw [finish_split] at hfin
  let u := finishBlock.foldl stepStraight t
  have hu : Hits decoder t u finishBlock.length := ⟨_, le_rfl, straight_run t hfin.left
    finish_straight⟩
  have hh : decoder[u.pc]? = some .halt := by simpa [u, foldStraight_pc] using hfin.right.first
  have hh' : Hits decoder u {u with pc := decoder.length} 1 :=
    ⟨1, le_rfl, by change ramStep decoder u = _; simp [ramStep, hh]⟩
  obtain ⟨i, _, h⟩ := ((hb.trans ht).trans hu).trans hh'
  have halted : decoder.length ≤ (ramExecN decoder (timeFactor * (n + 1) ^ 3) s).pc := by
    simpa only [s, hlen] using decoder_halts xs
  dsimp only
  intro hbase j
  change (ramExecN decoder (timeFactor * (n + 1) ^ 3) s).regs j = _
  rw [eq_halt halted (j := i) (by rw [h]), h]
  change (finishBlock.foldl stepStraight t).regs j = _
  rw [finish_regs t (by rw [htr]; exact hbase), htr]

set_option maxRecDepth 8000 in
private theorem refines_of_heap (core : HeapDecodes) : RAMRefinesRows := by
  intro F _ _ q n k label a hk S w
  dsimp only
  intro hex
  let xs := decoderInput label k a S w
  let R := (setup.foldl stepStraight (ramInit xs)).regs
  let Z := coreCmd.exec n 110 R
  let U := copyHigh.exec n 110 Z
  have h1 : (ramInit xs).regs 0 = n := read_initial (input_cells label k a w S).1
  obtain ⟨hk', hb, hn, v, hv, hcoeff⟩ := core label a hk S w R (setup_image label k a w S) hex
  have hdim : Z 1 = k := hk'
  obtain ⟨h8, hc⟩ := copy_high_correct n 110 Z (by decide) (by decide) (hdim ▸ hk) hb hn
  change U 8 = Z 8 at h8
  have uh : 128 ≤ U 8 := h8 ▸ hb
  refine ⟨v, hv, fun j => ?_⟩
  have hr := fixed_machine_output xs n h1 uh j
  change (ramExecN decoder _ (ramInit xs)).regs j = (if j.val < 128 then U (U 8 + j) else U j) at hr
  exact hr.trans ((hc j (by rw [hdim]; exact j.isLt)).trans (hcoeff j))

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private inductive Prim where
  | set (d : Var) (a : RAMAddr)
  | add (d : Var) (a b : RAMAddr)
  | sub (d : Var) (a b : RAMAddr)
  | input (d : Var) (a : RAMAddr)
  | get (d : Var) (a b : RAMAddr)
  | write (a b x : RAMAddr)
  | field (op : Fin 4) (d : Var) (a b : RAMAddr)
  | minus (d : Var) (a b : RAMAddr)

private def Prim.cmd : Prim → Cmd
  | .set d a => setR d a | .add d a b => addR d a b | .sub d a b => subR d a b
  | .input d a => fromInput d a | .get d a b => getAt d a b | .write a b x => putAt a b x
  | .field op d a b => fieldOp op d a b | .minus d a b => minusF d a b
private def Prim.next (R : Regs) : Prim → Regs
  | .set d a => put R (reg d) (valOf R a)
  | .add d a b => put R (reg d) (valOf R a + valOf R b)
  | .sub d a b => put R (reg d) (valOf R a - valOf R b)
  | .input d a => put R (reg d) (bank R (valOf R a))
  | .get d a b => put R (reg d) (R (valOf R a + valOf R b))
  | .write a b x => put R (valOf R a + valOf R b) (valOf R x)
  | .field op d a b => put R (reg d) (fieldCell R op (valOf R a) (valOf R b))
  | .minus d a b => put R (reg d) (fieldCell R 2 (valOf R a) (fieldCell R 0 (valOf R b) 0))

private def Prim.valid (R : Regs) : Prim → Prop
  | .set _ a => Simple 89 a
  | .add _ a b | .sub _ a b => Simple 89 a ∧ Simple 89 b
  | .input _ a => Simple 89 a ∧ 128 ≤ R 3
  | .get _ a b => Simple 89 a ∧ Simple 89 b ∧ 128 ≤ valOf R a + valOf R b
  | .write a b x => Simple 89 a ∧ Simple 89 b ∧ Simple 89 x ∧ 128 ≤ valOf R a + valOf R b
  | .field _ _ a b | .minus _ a b => Simple 89 a ∧ Simple 89 b ∧ 128 ≤ R 3

private theorem prim_sound (op : Prim) (n c : ℕ) {R S : Regs} (h : Ag 89 R S) (ok : op.valid S) :
    Ag 89 (op.cmd.exec n c R) (op.next S) := by
  cases op with
  | set => exact set_obs h ok
  | add => exact add_obs h ok.1 ok.2
  | sub => exact sub_obs h ok.1 ok.2
  | input => exact input_obs h (by decide) (by decide) ok.1 ok.2
  | get => exact get_obs h (by decide) ok.1 ok.2.1 ok.2.2
  | write => exact put_obs h (by decide) ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | field => exact field_obs h (by decide) (by decide) _ _ _ _ ok.1 ok.2.1 ok.2.2
  | minus => exact minus_cell h (by decide) le_rfl _ _ _ ok.1 ok.2.1 ok.2.2

private def AllValid (R : Regs) : List Prim → Prop
  | [] => True
  | op::ops => op.valid R ∧ AllValid (op.next R) ops
private def block (ops : List Prim) := seqs (ops.map Prim.cmd)
private theorem block_sound (ops : List Prim) (n c : ℕ) {R S : Regs} (h : Ag 89 R S) (ok : AllValid
    S ops) :
    Ag 89 ((block ops).exec n c R) (ops.foldl Prim.next S) := by
  induction ops generalizing R S with
  | nil => exact h
  | cons op ops ih => exact ih (prim_sound op n c h ok.1) ok.2

private theorem lt_dispatch (a b : RAMAddr) (z nz : Cmd) (n c : ℕ) (R : Regs) :
    ∃ T, Ag 89 T R ∧ (ifLt a b z nz).exec n c R =
      (if valOf R a < valOf R b then z.exec n c T else nz.exec n c T) := by
  rw [ifLt_exec]; exact ⟨_, (Ag.refl 89 R).hide (by decide : 89 ≤ 98) (by decide), rfl⟩

private theorem eq_dispatch (a b : RAMAddr) (z nz : Cmd) (n c : ℕ) (R : Regs) (ha : Simple 89 a)
    (hb : Simple 89 b) :
    ∃ T, Ag 89 T R ∧ (ifEq a b z nz).exec n c R =
      (if valOf R a = valOf R b then z.exec n c T else nz.exec n c T) := by
  let x := valOf R a; let y := valOf R b
  let A := put R 98 (x - y)
  let B := put A 99 (y - x)
  let T := put B 98 (x - y + (y - x))
  have hA : Ag 89 A R := (Ag.refl 89 R).hide (by decide) (by decide)
  have hB : Ag 89 B R := hA.hide (by decide) (by decide)
  have hb' : (subR 94 b a).exec n c A = B := by
    change put A 99 (valOf A b - valOf A a) = _
    rw [hA.arg hb, hA.arg ha]
  have hc' : (addR 93 (v 93) (v 94)).exec n c B = T := rfl
  refine ⟨T, hB.hide (by decide) (by decide), ?_⟩
  change (Cmd.cond (v 93) z nz).exec n c ((addR 93 (v 93) (v 94)).exec n c ((subR 94 b a).exec n c
    A)) = _
  rw [hb', hc']
  change (if T 98 = 0 then z.exec n c T else nz.exec n c T) = (if x = y then _ else _)
  rw [show T 98 = x - y + (y - x) from rfl]; split_ifs <;> first | rfl | omega

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def inspectOps : List Prim := [.get 28 (v 4) (v 27), .get 29 (v 28) (v 25)]
private def takeOps : List Prim := [.set 26 (v 28), .set 30 (v 27), .field 1 31 (v 29) (lit 0)]
private def inspectOne := seqs [getAt 28 (v 4) (v 27), getAt 29 (v 28) (v 25),
  ifEq (v 29) (v 0) .skip (block takeOps)]
private def searchBody := ifLt (v 27) (v 24) .skip (.cond (v 26) inspectOne .skip)
private def searchPivot := seqs [setR 26 (lit 0), scan 27 searchBody]

private theorem inspect_correct {F : Type*} [Field F] {q : ℕ} {lab : F ≃ Fin q} (n c : ℕ) (R : Regs)
    (hb : 128 ≤ R 3) (good : FieldGood lab R) (hz : R 5 = (lab 0).val) (hp : 128 ≤ R 9)
    {ptr : ℕ} (hptr : R (R 9 + R 32) = ptr) (hh : 128 ≤ ptr) {x : F}
    (hx : R (ptr + R 30) = (lab x).val) : let T := inspectOne.exec n c R
    (x = 0 → Ag 33 T R) ∧ (x ≠ 0 → Ag 33 T (put R 31 ptr) ∧ T 35 = R 32 ∧ T 36 = (lab x⁻¹).val) :=
      by
  let G := (block inspectOps).exec n c R
  let A := put R 33 ptr
  let B := put A 34 (lab x).val
  have hG : Ag 89 G B := by
    have h := block_sound inspectOps n c (Ag.refl 89 R) (by
      change (_ ∧ _ ∧ 128 ≤ R 9 + R 32) ∧ (_ ∧ _ ∧ 128 ≤ R (R 9 + R 32) + R 30) ∧ True
      exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide), by omega⟩,
        ⟨simple_var _ (by decide), simple_var _ (by decide), by omega⟩, trivial⟩)
    change Ag 89 G (put (put R 33 (R (R 9 + R 32))) 34 ((put R 33 (R (R 9 + R 32))) (R (R 9 + R 32)
      + R 30))) at h
    rw [hptr, show put R 33 ptr (ptr + R 30) = R (ptr + R 30) from Function.update_of_ne (by omega)
      .., hx] at h
    exact h
  obtain ⟨V, hV, he⟩ := eq_dispatch (v 29) (v 0) .skip (block takeOps) n c G
    (simple_var _ (by decide)) (simple_var _ (by decide))
  have Vobs := hV.trans hG
  have obsB : Ag 33 B R := ((Ag.refl 33 R).hide le_rfl (by decide : 33 < 128)).hide (by decide : 33
    ≤ 34) (by decide)
  have hval : valOf G (v 29) = (lab x).val := (hG 34 (Or.inl (by decide))).trans rfl
  have hzero : valOf G (v 0) = (lab 0).val := (hG 5 (Or.inl (by decide))).trans hz
  change (x = 0 → Ag 33 ((ifEq (v 29) (v 0) .skip (block takeOps)).exec n c G) R) ∧ _
  change (x = 0 → _) ∧ (x ≠ 0 → (fun T : Regs => Ag 33 T (put R 31 ptr) ∧ T 35 = R 32 ∧ T 36 =
    (lab x⁻¹).val)
    ((ifEq (v 29) (v 0) .skip (block takeOps)).exec n c G))
  rw [he, hval, hzero]
  constructor
  · rintro rfl; simp only [ite_true]; exact (Vobs.mono (by decide)).trans obsB
  · intro hn
    have hne : (lab x).val ≠ (lab 0).val := fun he => hn (lab.injective (Fin.ext he))
    rw [ite_eq_right hne]
    have hT := block_sound takeOps n c Vobs (by
      exact ⟨simple_var _ (by decide), simple_var _ (by decide),
        ⟨simple_var _ (by decide), trivial, hb⟩, trivial⟩)
    let D := put (put B 31 ptr) 35 (R 32)
    change Ag 89 _ (put D 36 (fieldCell D 1 (lab x).val 0)) at hT
    have d8 : Ag 8 D R := ((((Ag.refl 8 R).hide (by decide : 8 ≤ 33) (by decide)).hide
      (by decide : 8 ≤ 34) (by decide)).hide (by decide : 8 ≤ 31) (by decide)).hide (by decide : 8
        ≤ 35) (by decide)
    rw [bank_of_ag d8 hb] at hT
    have hf : fieldCell R 1 (lab x).val 0 = (lab x⁻¹).val := by
      simpa [fieldCell, addressInRow, opValue] using good 1 x (0:F)
    rw [hf] at hT
    exact ⟨(hT.mono (by decide)).trans (((obsB.write 31 ptr).hide (by decide : 33 ≤ 35)
      (by decide)).hide (by decide : 33 ≤ 36) (by decide)),
      (hT 35 (Or.inl (by decide))).trans rfl, (hT 36 (Or.inl (by decide))).trans rfl⟩

-- The scan need not choose a canonical pivot: it either certifies that every unused row has a
-- zero in this column, or records one unused, nonzero row and its reciprocal.
private def Searched {F : Type*} {q : ℕ} [Field F] (lab : F ≃ Fin q) (rank t : ℕ)
    (addr : ℕ → ℕ) (x : ℕ → F) (T : Regs) :=
  (T 31 = 0 ∧ ∀ j, rank ≤ j → j < t → x j = 0) ∨
    ∃ j, rank ≤ j ∧ j < t ∧ x j ≠ 0 ∧ T 31 = addr j ∧ T 35 = j ∧ T 36 = (lab (x j)⁻¹).val

private theorem search_correct {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)} (R : Regs) (img : InputImage lab k a w S R) (h7 : R 7 = 5 + 2 * n)
    {c : ℕ} (hc : 110 ≤ c) (hc' : c < 128) (addr : ℕ → ℕ) (x : ℕ → F)
    (hp : 128 ≤ R 9) (hh : ∀ j < n + 1, 128 ≤ addr j) (hm : ∀ j < n + 1, R (R 9 + j) = addr j)
    (hx : ∀ j < n + 1, R (addr j + R 30) = (lab (x j)).val) :
    let T := searchPivot.exec n c R
    Ag 31 T R ∧ Searched lab (R 29) (n + 1) addr x T := by
  let P := fun t T => Ag 31 T R ∧ Searched lab (R 29) t addr x T
  let A := put R 31 0
  have start : P 0 A := ⟨(Ag.refl 31 R).hide le_rfl (by decide), Or.inl ⟨rfl, by simp⟩⟩
  have frame {t : ℕ} {T U : Regs} (h : P t T) (hA : Ag 31 U T)
      (h31 : U 31 = T 31) (h35 : U 35 = T 35) (h36 : U 36 = T 36) : P t U := by
    refine ⟨hA.trans h.1, ?_⟩; unfold Searched; rw [h31, h35, h36]; exact h.2
  apply scan_invariant n c 27 searchBody P A hc start
  · intro t T z hg
    exact frame hg ((Ag.refl 31 T).hide (by omega) hc') (Function.update_of_ne (by omega) ..)
      (Function.update_of_ne (by omega) ..) (Function.update_of_ne (by omega) ..)
  · intro t T z hg
    exact frame hg ((Ag.refl 31 T).hide (by decide) (by decide)) rfl rfl rfl
  · intro j hj T ht idx
    change T 32 = j at idx
    obtain ⟨B, hB, he⟩ := lt_dispatch (v 27) (v 24) .skip (.cond (v 26) inspectOne .skip) n
      (c + 1) T
    change searchBody.exec n (c + 1) T = _ at he
    have br : Ag 31 B R := (hB.mono (by decide)).trans ht.1
    have idxB : B 32 = j := (hB 32 (Or.inl (by decide))).trans idx
    have bt : P j B := frame ht (hB.mono (by decide)) (hB 31 (Or.inl (by decide)))
      (hB 35 (Or.inl (by decide))) (hB 36 (Or.inl (by decide)))
    change (fun U => P (j + 1) U ∧ U 32 = j) (searchBody.exec n (c + 1) T)
    rw [he]
    change (fun U => P (j + 1) U ∧ U 32 = j) (if T 32 < T 29 then B else (Cmd.cond
      (v 26) inspectOne .skip).exec n (c + 1) B)
    rw [idx, ht.1 29 (Or.inl (by decide))]
    by_cases hsmall : j < R 29
    · rw [ite_eq_left hsmall]
      rcases bt.2 with ⟨h0, hz⟩ | ⟨i, hi, hit, _⟩
      · exact ⟨⟨br, Or.inl ⟨h0, fun i hi hit => hz i hi (by omega)⟩⟩, idxB⟩
      · omega
    · rw [ite_eq_right hsmall]
      change (fun U => P (j + 1) U ∧ U 32 = j) (if B 31 = 0 then inspectOne.exec n (c + 1) B else B)
      rcases bt.2 with ⟨h0, hz⟩ | ⟨i, hi, hit, hn, ptr, jj, inv⟩
      · rw [ite_eq_left h0]
        have ibi := (br.mono (by decide : 6 ≤ 31)).image img
        have hb : 128 ≤ B 3 := by rw [ibi.baseWord]; simp [heapStart]
        have hpB : B (B 9 + B 32) = addr j := by rw [br 9 (Or.inl (by decide)), idxB, br _ (Or.inr
          (by omega)), hm _ hj]
        have hxB : B (addr j + B 30) = (lab (x j)).val := by
          rw [br 30 (Or.inl (by decide)), br _ (Or.inr (by have := hh j hj; omega)), hx _ hj]
        obtain ⟨zeroCase, nonzero⟩ := inspect_correct n (c + 1) B hb (image_field ibi ((br 7
          (Or.inl (by decide))).trans h7))
          ibi.zlabelWord (by rw [br 9 (Or.inl (by decide))]; exact hp) hpB (hh _ hj) hxB
        by_cases hzj : x j = 0
        · have hz' := zeroCase hzj
          refine ⟨⟨(hz'.mono (by decide)).trans br, Or.inl ⟨(hz' 31 (Or.inl (by decide))).trans h0,
            fun i hi hit => ?_⟩⟩,
            (hz' 32 (Or.inl (by decide))).trans idxB⟩
          by_cases heq : i = j
          · simpa [heq] using hzj
          · exact hz i hi (by omega)
        · obtain ⟨hf, jj, inv⟩ := nonzero hzj
          have saved : Ag 31 (put B 31 (addr j)) R := br.hide le_rfl (by decide)
          exact ⟨⟨(hf.mono (by decide)).trans saved, Or.inr ⟨j, by omega, by omega, hzj,
            (hf 31 (Or.inl (by decide))).trans rfl, jj.trans idxB, inv⟩⟩, (hf 32 (Or.inl
              (by decide))).trans idxB⟩
      · rw [ite_eq_right (by have := hh i (by omega); omega)]
        exact ⟨⟨br, Or.inr ⟨i, hi, by omega, hn, ptr, jj, inv⟩⟩, idxB⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset
private def retained {n : ℕ} (S : Finset (Fin n)) (j : ℕ) := if h : j < n then if (⟨j, h⟩ : Fin n)
    ∈ S then 1 else 0 else 0
private theorem count_retained {n : ℕ} (S : Finset (Fin n)) : ∑ j ∈ range (n + 1), retained S j =
    S.card := by
  rw [sum_range_succ, ← Fin.sum_univ_eq_sum_range (retained S)]
  simp [retained]

private def tallyCase := ifLt (v 14) (.dir 0) (seqs [addR 15 (v 13) (v 14), fromInput 16 (v 15),
  ifLt (v 16) (.dir 2) (inc 9) .skip]) .skip

private theorem tally_cell {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)} {R : Regs} (img : InputImage lab k a w S R) (hword : R 18 = 5 + n)
      (c j : ℕ)
    (hj : R 19 = j) : Ag 20 (tallyCase.exec n c R) (put R 14 (R 14 + retained S j)) := by
  let ops : List Prim := [.add 15 (v 13) (v 14), .input 16 (v 15)]
  let next := ifLt (v 16) (.dir 2) (inc 9) .skip
  obtain ⟨U, hU, hu⟩ := lt_dispatch (v 14) (.dir 0) (seqs [addR 15 (v 13) (v 14), fromInput 16
    (v 15), next]) .skip n c R
  change tallyCase.exec n c R = (if R 19 < R 0 then next.exec n c ((block ops).exec n c U) else
    U) at hu
  rw [hu, hj, img.lengthWord]
  by_cases h : j < n
  · rw [ite_eq_left h]
    let i : Fin n := ⟨j, h⟩
    let pos := 5 + n + j
    let word := if i ∈ S then (lab (w i)).val else q
    let A := put R 20 pos
    let B := put A 21 word
    have hb : 128 ≤ R 3 := by rw [img.baseWord]; simp [heapStart]
    have hpos : pos < heapStart n q := by simp [pos, heapStart]; omega
    have hword' : bank R pos = word := (img.input _ hpos).trans (read_initial ((input_cells lab k a
      w S).2.2.2.2.2.2.1 i))
    have hcd := block_sound ops n c hU (by exact ⟨⟨simple_var _ (by decide), simple_var _
      (by decide)⟩,
      ⟨simple_var _ (by decide), hb⟩, trivial⟩)
    have epos : R 18 + R 19 = pos := by rw [hword, hj]
    change Ag 89 _ (put (put R 20 (R 18 + R 19)) 21 (bank (put R 20 (R 18 + R 19)) (R 18 + R
      19))) at hcd
    rw [epos, ((Ag.refl 8 R).hide (by decide : 8 ≤ 20) (by decide)).bank_eq (by decide) hb,
      hword'] at hcd
    let X := (block ops).exec n c U
    change Ag 89 X B at hcd
    obtain ⟨Y, hY, he⟩ := lt_dispatch (v 16) (.dir 2) (inc 9) .skip n c X
    change next.exec n c X = if X 21 < X 2 then (inc 9).exec n c Y else Y at he
    have he21 : X 21 = word := (hcd 21 (Or.inl (by decide))).trans rfl
    have hidden : Ag 20 B R := ((Ag.refl 20 R).hide le_rfl (by decide)).hide (by decide : 20 ≤ 21)
      (by decide)
    have old := ((hY.trans hcd).mono (by decide : 20 ≤ 89)).trans hidden
    rw [he, he21, (hcd 2 (Or.inl (by decide))).trans (show B 2 = q from img.orderWord)]
    by_cases hs : i ∈ S
    · rw [ite_eq_left (by simp [word, hs])]
      have hi := add_obs (n := n) (c := c) old (d := 9) (a := v 9) (b := lit 1) (simple_var _
        (by decide)) trivial
      rw [show retained S j = 1 by simp [retained, h, show (⟨j, h⟩ : Fin n) ∈ S from hs]]
      exact hi
    · rw [ite_eq_right (by simp [word, hs]), show retained S j = 0 by simp [retained, h, show (⟨j,
      h⟩ : Fin n) ∉ S from hs], Nat.add_zero, put, Function.update_eq_self 14 R]
      exact old
  · rw [ite_eq_right h, show retained S j = 0 by simp [retained, h], Nat.add_zero,
      put, Function.update_eq_self 14 R]
    exact hU.mono (by decide)

private theorem tally_scan {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)} {R : Regs} (img : InputImage lab k a w S R) (hword : R 18 = 5 + n) {c : ℕ}
    (hc : 110 ≤ c) (hc' : c < 128) (hz : R 14 = 0) :
    Ag 19 ((scan 14 tallyCase).exec n c R) (put R 14 S.card) := by
  let cnt := fun j => ∑ i ∈ range j, retained S i
  let shadow := fun j => put R 14 (cnt j)
  have h0 : shadow 0 = R := by
    rw [show shadow 0 = put R 14 0 by simp [shadow, cnt], ← hz, put, Function.update_eq_self 14 R]
  have ht := scan_invariant n c 14 tallyCase (fun j T => Ag 19 T (shadow j)) R hc (h0 ▸ Ag.refl 19
    R)
    (fun _ T _ h => h.hide (by omega) hc') (fun _ T _ h => h.hide (by decide) (by decide))
  have he := ht (by
    intro j hj T hT idx
    have hc := ((Ag.refl 6 R).hide (by decide : 6 ≤ 14) (by decide) (x := cnt j)).image img
    have hw : T 18 = 5 + n := (hT 18 (Or.inl (by decide))).trans hword
    have hcell := tally_cell ((hT.mono (by decide : 6 ≤ 19)).image hc) hw (c + 1) j idx
    have tr : T 14 = cnt j := (hT 14 (Or.inl (by decide))).trans rfl
    have hsucc : cnt j + retained S j = cnt (j + 1) := (sum_range_succ ..).symm
    rw [tr, hsucc] at hcell
    refine ⟨?_, (hcell 19 (Or.inl (by decide))).trans idx⟩
    have hstep := (hcell.mono (by decide : 19 ≤ 20)).trans (hT.write 14 (cnt (j + 1)))
    simpa [shadow, put, Function.update_idem] using hstep)
  simpa only [shadow, cnt, count_retained] using he

private def halfBody := ifLt (lit 1) (v 17) (seqs [subR 17 (v 17) (lit 2), inc 10]) .skip
private theorem half_correct (n c : ℕ) (R : Regs) (hc : 110 ≤ c) (hc' : c < 128) (d : ℕ)
    (hd : d ≤ n) (hr : R 22 = d) (hz : R 15 = 0) : let T := (Cmd.forLength halfBody).exec n c R
    Ag 15 T R ∧ T 18 = R 18 ∧ T 15 = d / 2 := by
  let P := fun j (T : Regs) => Ag 15 T R ∧ T 18 = R 18 ∧ T 15 = min j (d / 2) ∧ T 22 = d - 2 *
    (min j (d / 2))
  have hideC {j : ℕ} {T : Regs} (h : P j T) (x : ℕ) : P j (put T c x) := by
    exact ⟨h.1.hide (by omega) hc', (Function.update_of_ne (by omega) _ _).trans h.2.1,
      (Function.update_of_ne (by omega) _ _).trans h.2.2.1, (Function.update_of_ne (by omega) _
        _).trans h.2.2.2⟩
  have start : P 0 R := ⟨Ag.refl _ _, rfl, by simpa using hz, by simpa using hr⟩
  have st (j : ℕ) (_hj : j < n + 1) (T : Regs) (hT : P j T) : P (j + 1) ((halfBody.exec n (c + 1))
    T) := by
    obtain ⟨U, hU, he⟩ := lt_dispatch (lit 1) (v 17) (seqs [subR 17 (v 17) (lit 2), inc 10]) .skip
      n (c + 1) T
    change halfBody.exec n (c + 1) T = if 1 < T 22 then _ else U at he
    have hrem := hT.2.2.2
    have u15 := (hU 15 (Or.inl (by decide))).trans hT.2.2.1
    have u18 := (hU 18 (Or.inl (by decide))).trans hT.2.1
    have u22 := (hU 22 (Or.inl (by decide))).trans hrem
    have old := (hU.mono (by decide : 15 ≤ 89)).trans hT.1
    rw [he]; split_ifs with h
    · change P _ (put (put U 22 (U 22 - 2)) 15 (U 15 + 1))
      exact ⟨(old.hide (by decide : 15 ≤ 22) (by decide)).hide le_rfl (by decide), u18,
        (show put _ 15 (U 15 + 1) 15 = U 15 + 1 from Function.update_self ..).trans (by omega),
        (show put (put U 22 (U 22 - 2)) 15 (U 15 + 1) 22 = U 22 - 2 from rfl).trans (by omega)⟩
    · exact ⟨old, u18, by omega, by omega⟩
  have h := count_invariant (N := n + 1) (c := c) (f := halfBody.exec n (c + 1)) P
    (fun j hj T h => hideC (st j hj T h) _) (n + 1) 0 (by omega) _ (hideC start (n + 1))
  exact ⟨h.1, h.2.1, h.2.2.1.trans (Nat.min_eq_right (by omega))⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def region (n q t : ℕ) := heapStart n q + 128 + t * (n + 1)
private theorem region_succ (n q t : ℕ) : region n q (t + 1) = region n q t + (n + 1) := by
  simp [region, Nat.add_mul, Nat.add_assoc]
private def prepPrefix := seqs [addR 2 (.dir 0) (.dir 0), addR 2 (v 2) (lit 5), addR 8 (.dir 0)
    (lit 1),
  addR 3 (.dir 3) (lit 128), addR 4 (v 3) (v 8), addR 5 (v 4) (v 8),
  addR 6 (v 5) (v 8), addR 7 (v 6) (v 8), addR 13 (.dir 0) (lit 5), setR 9 (lit 0)]

private structure Prepared {F : Type*} [Field F] {q n : ℕ} (lab : F ≃ Fin q) (k : ℕ)
    (a w : Fin n → F) (S : Finset (Fin n)) (R : Regs) : Prop extends InputImage lab k a w S R where
  h7 : R 7 = 5 + 2 * n
  h8 : R 8 = region n q 0
  h9 : R 9 = region n q 1
  h10 : R 10 = region n q 2
  h11 : R 11 = region n q 3
  h12 : R 12 = region n q 4
  h13 : R 13 = n + 1
  h15 : R 15 = (S.card - k) / 2
  h16 : R 16 = (k + (S.card - k) / 2) + (S.card - k) / 2
  h17 : R 17 = k + (S.card - k) / 2
  h18 : R 18 = 5 + n

private theorem seqs_cons (a : Cmd) (cs : List Cmd) (n c : ℕ) (R : Regs) :
    (seqs (a::cs)).exec n c R = (seqs cs).exec n c (a.exec n c R) := rfl
private theorem seqs_nil (n c : ℕ) (R : Regs) : (seqs []).exec n c R = R := rfl
private theorem exec_set (d : Var) (a : RAMAddr) (n c : ℕ) (R : Regs) :
    (setR d a).exec n c R = put R (reg d) (valOf R a) := rfl
private theorem exec_add (d : Var) (a b : RAMAddr) (n c : ℕ) (R : Regs) :
    (addR d a b).exec n c R = put R (reg d) (valOf R a + valOf R b) := rfl

private theorem prefix_frame (n c : ℕ) (R : Regs) : Ag 6 (prepPrefix.exec n c R) R := by
  intro j h
  have H (i : ℕ) (ha : 6 ≤ i) (hb : i < 128) (T : Regs) (x : ℕ) : put T i x j = T j := by
    unfold Obs at h; exact Function.update_of_ne (by omega) ..
  simp only [prepPrefix, seqs_cons, seqs_nil, exec_set, exec_add]
  repeat rw [H _ (by decide) (by decide)]

private theorem prepared_correct {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F}
    {S : Finset (Fin n)} {R : Regs} (img : InputImage lab k a w S R) {c : ℕ} (hc : 110 ≤ c)
      (hc' : c < 128) :
    Prepared lab k a w S (prepareWorkspace.exec n c R) := by
  let A := prepPrefix.exec n c R
  let B := (scan 14 tallyCase).exec n c A
  let C := put (put B 22 (B 14 - B 1)) 15 0
  let D := (Cmd.forLength halfBody).exec n c C
  let Z := put (put D 17 (D 1 + D 15)) 16 ((D 1 + D 15) + D 15)
  have ai := (prefix_frame n c R).image img
  have aw : A 18 = 5 + n := by change R 0 + 5 = _; rw [img.lengthWord, Nat.add_comm]
  have hb : Ag 19 B (put A 14 S.card) := tally_scan ai aw hc hc' rfl
  have dim : B 1 = k := (hb 1 (Or.inl (by decide))).trans ai.dimension
  have count : B 14 = S.card := (hb 14 (Or.inl (by decide))).trans rfl
  have hdim : C 22 = S.card - k := by change B 14 - B 1 = _; rw [dim, count]
  have hsn : S.card ≤ n := by simpa using S.card_le_univ
  obtain ⟨hD, hword, hrad⟩ := half_correct n c C hc hc' (S.card - k) (by omega) hdim rfl
  have ha {i : ℕ} (hi : i < 14) : Z i = A i := by
    have he (T : Regs) {j : ℕ} (hh : 14 ≤ j) (x : ℕ) : put T j x i = T i := Function.update_of_ne
      (by omega) ..
    exact (he _ (by decide : 14 ≤ 16) _).trans ((he _ (by decide : 14 ≤ 17) _).trans
      ((hD i (Or.inl (by omega))).trans ((he _ (by decide : 14 ≤ 15) _).trans
        ((he _ (by decide : 14 ≤ 22) _).trans ((hb i (Or.inl (by omega))).trans (he _ le_rfl _))))))
  have hhigh (i : ℕ) (hi : 128 ≤ i) : Z i = A i := by
    have he (T : Regs) {j : ℕ} (hh : j < 128) (x : ℕ) : put T j x i = T i := Function.update_of_ne
      (by omega) ..
    exact (he _ (by decide : 16 < 128) _).trans ((he _ (by decide : 17 < 128) _).trans
      ((hD i (Or.inr hi)).trans ((he _ (by decide : 15 < 128) _).trans
        ((he _ (by decide : 22 < 128) _).trans ((hb i (Or.inr hi)).trans (he _ (by decide) _))))))
  have za : Ag 6 Z A := fun i hi => hi.elim (fun h => ha (by omega)) (hhigh i)
  have ze : Z 15 = (S.card - k) / 2 := hrad
  have zk : D 1 = k := (hD 1 (Or.inl (by decide))).trans dim
  change Prepared _ _ _ _ _ Z
  refine ⟨za.image ai, (ha (by decide)).trans ?_, (ha (by decide)).trans ?_, (ha (by decide)).trans
    ?_,
    (ha (by decide)).trans ?_, (ha (by decide)).trans ?_, (ha (by decide)).trans ?_, (ha
      (by decide)).trans ?_,
    ze, ?_, ?_, ?_⟩
  · change R 0 + R 0 + 5 = _; rw [img.lengthWord]; omega
  · change R 3 + 128 = _; simp [region, img.baseWord]
  · change R 3 + 128 + (R 0 + 1) = _; simp [region, img.baseWord, img.lengthWord]
  · change R 3 + 128 + (R 0 + 1) + (R 0 + 1) = _; simp [region, img.baseWord, img.lengthWord]; omega
  · change R 3 + 128 + (R 0 + 1) + (R 0 + 1) + (R 0 + 1) = _; simp [region, img.baseWord,
    img.lengthWord]; omega
  · change R 3 + 128 + (R 0 + 1) + (R 0 + 1) + (R 0 + 1) + (R 0 + 1) = _; simp [region,
    img.baseWord, img.lengthWord]; omega
  · change R 0 + 1 = _; rw [img.lengthWord]
  · change D 1 + D 15 + D 15 = _; rw [zk, show D 15 = (S.card - k) / 2 from hrad]
  · change D 1 + D 15 = _; rw [zk, show D 15 = (S.card - k) / 2 from hrad]
  · exact hword.trans ((hb 18 (Or.inl (by decide))).trans aw)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def divCellOps : List Prim := [.add 43 (v 12) (v 42), .get 44 (v 6) (v 43),
  .field 3 44 (v 41) (v 44), .add 43 (v 39) (v 42), .get 45 (v 6) (v 43),
  .minus 45 (v 45) (v 44), .write (v 6) (v 43) (v 45)]
private def divCase := ifLt (v 42) (v 10) (block divCellOps) .skip
private def divNonzero := seqs [subR 39 (v 39) (lit 1), addR 40 (v 39) (v 10), getAt 41 (v 6)
    (v 40),
  putAt (v 3) (v 39) (v 41), scan 42 divCase]
private def divBody := Cmd.cond (v 39) .skip divNonzero

private theorem div_cell {F : Type*} [Field F] {q : ℕ} {lab : F ≃ Fin q} (n c : ℕ) (R : Regs)
    (hb : 128 ≤ R 3) (hf : FieldGood lab R) (hh : 128 ≤ R 11) (a b y : F)
    (ha : R 46 = (lab a).val) (hden : R (R 11 + (R 17 + R 47)) = (lab b).val)
    (hy : R (R 11 + (R 44 + R 47)) = (lab y).val) :
    Ag 48 ((block divCellOps).exec n c R) (put R (R 11 + (R 44 + R 47)) (lab (y - a * b)).val) := by
  let idx := R 44 + R 47; let ix := R 17 + R 47
  let T := put R 48 ix
  let U := put T 49 (lab b).val
  let A := put U 49 (lab (a * b)).val
  let B := put A 48 idx
  let C := put B 50 (lab y).val
  let D := put C 50 (lab (y - a * b)).val
  let ops := divCellOps
  have ht : T (R 11 + ix) = (lab b).val := (Function.update_of_ne (by dsimp [ix]; omega) _ _).trans
    hden
  have hu : fieldCell U = fieldCell R := (field_hidden (by decide : 8 ≤ 49) (by decide) _ (R := T)
    hb).trans
    (field_hidden (by decide : 8 ≤ 48) (by decide) _ hb)
  have hab : fieldCell U 3 (U 46) (U 49) = (lab (a * b)).val := by
    rw [hu, show U 46 = (lab a).val from ha, show U 49 = (lab b).val from rfl]; exact hf 3 a b
  have fa : Ag 48 A R := (((Ag.refl 48 R).hide le_rfl (by decide : 48 < 128)).hide (by decide : 48
    ≤ 49) (by decide)).hide
    (by decide : 48 ≤ 49) (by decide)
  have fb : Ag 48 B R := fa.hide le_rfl (by decide)
  have fc : Ag 48 C R := fb.hide (by decide) (by decide)
  have byr : B (R 11 + idx) = (lab y).val := (fb _ (Or.inr (by omega))).trans hy
  have minus : fieldCell C 2 (C 50) (fieldCell C 0 (C 49) 0) = (lab (y - a * b)).val := by
    have he := bank_of_ag (fc.mono (by decide : 8 ≤ 48)) hb
    have hneg : fieldCell R 0 (lab (a * b)).val 0 = (lab (-(a * b))).val := by
      simpa [fieldCell, addressInRow, opValue] using hf 0 (a * b) (0:F)
    rw [he, he, show C 50 = (lab y).val from rfl, show C 49 = (lab (a * b)).val from rfl, hneg,
      sub_eq_add_neg]
    exact hf 2 y (-(a * b))
  have move (d : Var) (p x : RAMAddr) (S : Regs) (i : ℕ) (he : valOf S p + valOf S x = i) :
      (Prim.add d p x).next S = put S (reg d) i := by exact congrArg (put S _) he
  have get (d : Var) (p x : RAMAddr) (S : Regs) (i : ℕ) (he : S (valOf S p + valOf S x) = i) :
      (Prim.get d p x).next S = put S (reg d) i := by exact congrArg (put S _) he
  have g1 : (Prim.get 44 (v 6) (v 43)).next T = U := get _ _ _ _ _ ht
  have g2 : (Prim.field 3 44 (v 41) (v 44)).next U = A := congrArg (put U 49) hab
  have g3 : (Prim.get 45 (v 6) (v 43)).next B = C := get _ _ _ _ _ byr
  have g4 : (Prim.minus 45 (v 45) (v 44)).next C = D := congrArg (put C 50) minus
  have ok : AllValid R divCellOps := by
    change (_ ∧ _) ∧ AllValid T _
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide)⟩, ?_⟩
    change (_ ∧ _ ∧ 128 ≤ R 11 + ix) ∧ AllValid ((Prim.get 44 (v 6) (v 43)).next T) _
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), by omega⟩, ?_⟩
    rw [g1]
    change (_ ∧ _ ∧ 128 ≤ U 3) ∧ AllValid ((Prim.field 3 44 (v 41) (v 44)).next U) _
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), hb⟩, ?_⟩
    rw [g2]
    change (_ ∧ _) ∧ (_ ∧ _ ∧ 128 ≤ R 11 + idx) ∧ AllValid ((Prim.get 45 (v 6) (v 43)).next B) _
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide)⟩, ⟨simple_var _ (by decide),
      simple_var _ (by decide), by omega⟩, ?_⟩
    rw [g3]
    change (_ ∧ _ ∧ 128 ≤ C 3) ∧ AllValid ((Prim.minus 45 (v 45) (v 44)).next C) _
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), hb⟩, ?_⟩
    rw [g4]; exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _
      (by decide), by change 128 ≤ R 11 + idx; omega⟩, trivial⟩
  have he : divCellOps.foldl Prim.next R = put D (R 11 + idx) (lab (y - a * b)).val := by
    simp only [divCellOps, List.foldl_cons, List.foldl_nil]
    change Prim.next (Prim.next (Prim.next (Prim.next (Prim.next ((Prim.get 44 (v 6) (v 43)).next
      T) _) _) _) _) _ = _
    rw [g1, g2]; change Prim.next (Prim.next ((Prim.get 45 (v 6) (v 43)).next B) _) _ = _; rw [g3,
      g4]; rfl
  have h := block_sound divCellOps n c (Ag.refl 89 R) ok
  rw [he] at h
  exact (h.mono (by decide : 48 ≤ 89)).trans ((fc.hide (by decide : 48 ≤ 50) (by decide)).write _ _)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

variable {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F} {S : Finset (Fin n)}
private theorem Prepared.withImage {R T : Regs} (h : Prepared lab k a w S R) (im : InputImage lab k
    a w S T)
    (lo : ∀ i < 19, T i = R i) : Prepared lab k a w S T :=
  ⟨im, (lo _ (by decide)).trans h.h7, (lo _ (by decide)).trans h.h8, (lo _ (by decide)).trans h.h9,
    (lo _ (by decide)).trans h.h10, (lo _ (by decide)).trans h.h11, (lo _ (by decide)).trans h.h12,
    (lo _ (by decide)).trans h.h13, (lo _ (by decide)).trans h.h15, (lo _ (by decide)).trans h.h16,
    (lo _ (by decide)).trans h.h17, (lo _ (by decide)).trans h.h18⟩
private theorem Ag.prepared {R T : Regs} (h : Ag 19 T R) (p : Prepared lab k a w S R) : Prepared
    lab k a w S T :=
  p.withImage ((h.mono (by decide : 6 ≤ 19)).image p.toInputImage) (fun i hi => h i (Or.inl hi))
private theorem prepared_data {R : Regs} (p : Prepared lab k a w S R) {j : ℕ} (h : heapStart n q +
    128 ≤ j) (x : ℕ) :
    Prepared lab k a w S (put R j x) := p.withImage (image_put_data p.toInputImage h x)
      (fun i hi => Function.update_of_ne (by omega) ..)
private theorem prepared_patch {R : Regs} (p : Prepared lab k a w S R) {j : ℕ} (h : heapStart n q +
    128 ≤ j) (t : ℕ) (f : ℕ → ℕ) :
    Prepared lab k a w S (patch R j t f) := p.withImage (image_patch p.toInputImage h t f)
      (fun i hi => patch_out _ _ _ _ _ (Or.inl (by omega)))
private theorem region_min (n q t : ℕ) : heapStart n q + 128 ≤ region n q t := by simp [region]
private theorem region_before {s t : ℕ} (h : s < t) (n q : ℕ) : region n q s + (n + 1) ≤ region n q
    t := by
  rw [← region_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (show s + 1 ≤ t by omega)) _

private theorem div_scan {R : Regs} (p : Prepared lab k a w S R) (c : ℕ) (hc : 110 ≤ c) (hc' : c <
    128)
    (l e L sol : ℕ) (lead : F) (den rem : ℕ → F) (he : e ≤ n + 1) (hle : l + e ≤ L) (hsol : R 11 =
      sol)
    (hE : R 15 = e) (hL : R 17 = L) (hl : R 44 = l) (hp : R 46 = (lab lead).val)
    (hd : ∀ i < e, R (sol + (L + i)) = (lab (den i)).val)
    (hr : ∀ i < e, R (sol + (l + i)) = (lab (rem (l + i))).val) :
    Ag 47 ((scan 42 divCase).exec n c R)
      (patch R (sol + l) e (fun i => (lab (rem (l + i) - lead * den i)).val)) := by
  let f := fun i => (lab (rem (l + i) - lead * den i)).val
  let B := fun j => patch R (sol + l) (min j e) f
  have hs : sol = region n q 3 := hsol.symm.trans p.h11
  have hslo := region_min n q 3
  have hm : heapStart n q + 128 ≤ sol + l := by omega
  have low (j i : ℕ) (hi : i < 128) : B j i = R i := patch_out _ _ _ _ _ (Or.inl (by omega))
  have inv := scan_invariant n c 42 divCase (fun j T => Ag 47 T (B j)) R hc
    (by simpa [B, patch_zero] using Ag.refl 47 R) (fun _ T _ h => h.hide (by omega) hc')
    (fun _ T _ h => h.hide (by decide) (by decide))
  have out := inv (by
    intro j hj T ht idx
    change T 47 = j at idx
    obtain ⟨U, hu, hsplit⟩ := lt_dispatch (v 42) (v 10) (block divCellOps) .skip n (c + 1) T
    change divCase.exec n (c + 1) T = if T 47 < T 15 then _ else U at hsplit
    have h : Ag 47 U (B j) := (hu.mono (by decide)).trans ht
    have lo (i : ℕ) (hi : i < 47) : U i = R i := (h _ (Or.inl hi)).trans (low _ _ (by omega))
    have uidx : U 47 = j := (hu 47 (Or.inl (by decide))).trans idx
    have hte : T 15 = e := ((ht _ (Or.inl (by decide))).trans (low _ _ (by decide))).trans hE
    change (fun X : Regs => Ag 47 X (B (j + 1)) ∧ X 47 = j) (divCase.exec n (c + 1) T)
    rw [hsplit, idx, hte]
    by_cases je : j < e
    · rw [ite_eq_left je]
      have up := (h.mono (by decide : 19 ≤ 47)).prepared (prepared_patch p hm (min j e) f)
      have u11 := (lo 11 (by decide)).trans hsol
      have u17 := (lo 17 (by decide)).trans hL
      have u44 := (lo 44 (by decide)).trans hl
      have ud : U (U 11 + (U 17 + U 47)) = (lab (den j)).val := by
        rw [u11, u17, uidx, h _ (Or.inr (by omega))]; exact (patch_out _ _ _ _ _ (Or.inr
          (by omega))).trans (hd j je)
      have ur : U (U 11 + (U 44 + U 47)) = (lab (rem (l + j))).val := by
        rw [u11, u44, uidx, h _ (Or.inr (by omega))]; exact (patch_out _ _ _ _ _ (Or.inr
          (by omega))).trans (hr j je)
      have cell := div_cell n (c + 1) U (by rw [up.baseWord]; simp [heapStart]) (image_field
        up.toInputImage up.h7)
        (by omega) lead (den j) (rem (l + j)) ((lo _ (by decide)).trans hp) ud ur
      rw [u11, u44, uidx, ← Nat.add_assoc] at cell
      refine ⟨?_, (cell 47 (Or.inl (by decide))).trans ((Function.update_of_ne (by omega) _
        U).trans uidx)⟩
      change Ag _ _ (patch R (sol + l) (min (j + 1) e) f)
      rw [Nat.min_eq_left (by omega), patch_succ]
      have h' : Ag 47 U (patch R (sol + l) j f) := by simpa only [B, Nat.min_eq_left je.le] using h
      exact (cell.mono (by decide : 47 ≤ 48)).trans (h'.write _ _)
    · rw [ite_eq_right je]; refine ⟨?_, uidx⟩
      simpa only [B, Nat.min_eq_right (by omega : e ≤ j), Nat.min_eq_right (by omega : e ≤ j +
        1)] using h)
  simpa only [B, Nat.min_eq_right he] using out

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon


private def divStartOps : List Prim := [.sub 39 (v 39) (lit 1), .add 40 (v 39) (v 10),
  .get 41 (v 6) (v 40), .write (v 3) (v 39) (v 41)]
private theorem div_step {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hk : k ≤ n) (c : ℕ) (hc : 110 ≤ c) (hc' : c < 128)
    (l e : ℕ) (hl : l < k) (hE : (S.card - k) / 2 = e) (hcounter : R 44 = l + 1)
    (den rem : ℕ → F) (hr : ∀ i < l + 1 + e, R (region n q 3 + i) = (lab (rem i)).val)
    (hd : ∀ i < e, R (region n q 3 + (k + e + i)) = (lab (den i)).val) :
    let U := divBody.exec n c R
    Prepared lab k a w S U ∧ U 44 = l ∧
      (∀ i < l + e, U (region n q 3 + i) = (lab (lowerRow e l den rem (rem (l + e)) i)).val) ∧
      (∀ i < e, U (region n q 3 + (k + e + i)) = (lab (den i)).val) ∧
      ∀ j < k, U (region n q 0 + j) = if j = l then (lab (rem (l + e))).val else R (region n q 0 +
        j) := by
  let out := region n q 0; let sol := region n q 3
  have hso : heapStart n q + 128 ≤ sol := region_min ..
  have hoo : heapStart n q + 128 ≤ out := region_min ..
  have sep : out + (n + 1) ≤ sol := region_before (by decide : 0 < 3) ..
  have sn : S.card ≤ n := by simpa using S.card_le_univ
  have he : e ≤ n + 1 := by omega
  have re : R 15 = e := p.h15.trans hE
  let lead := rem (l + e)
  let A := put R 44 l; let B := put A 45 (l + e); let C := put B 46 (lab lead).val
  let W := put C (out + l) (lab lead).val
  let X := (block divStartOps).exec n c R
  have unchanged : Ag 44 C R := (((Ag.refl 44 R).hide le_rfl (by decide : 44 < 128)).hide
    (by decide : 44 ≤ 45) (by decide)).hide (by decide : 44 ≤ 46) (by decide)
  have hX : Ag 89 X W := by
    have g0 : (Prim.sub 39 (v 39) (lit 1)).next R = A := by
      change put R 44 (R 44 - 1) = _
      rw [hcounter]; rfl
    have g1 : (Prim.add 40 (v 39) (v 10)).next A = B := congrArg (put A 45) (congrArg (l+·) re)
    have g2 : (Prim.get 41 (v 6) (v 40)).next B = C := by
      apply congrArg (put B 46); change B (R 11 + (l + e)) = _; rw [p.h11]
      have hhigh : Ag 44 B R := ((Ag.refl 44 R).hide le_rfl (by decide : 44 < 128)).hide
        (by decide) (by decide)
      exact (hhigh _ (Or.inr (by change 128 ≤ sol + (l + e); omega))).trans (hr _ (by omega))
    have g3 : (Prim.write (v 3) (v 39) (v 41)).next C = W := congrArg (fun t => put C (t + l)
      (lab lead).val) p.h8
    have ok : AllValid R divStartOps := by
      change (_ ∧ _) ∧ AllValid ((Prim.sub 39 (v 39) (lit 1)).next R) _; rw [g0]
      refine ⟨⟨simple_var _ (by decide), trivial⟩, ?_⟩
      change (_ ∧ _) ∧ AllValid ((Prim.add 40 (v 39) (v 10)).next A) _; rw [g1]
      refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide)⟩, ?_⟩
      change (_ ∧ _ ∧ 128 ≤ R 11 + (l + e)) ∧ AllValid ((Prim.get 41 (v 6) (v 40)).next B) _;
        rw [g2]
      exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide),
        by rw [p.h11]; change 128 ≤ sol + (l + e); omega⟩,
        ⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _ (by decide),
          by change 128 ≤ R 8 + l; rw [p.h8]; change 128 ≤ out + l; omega⟩, trivial⟩
    have h := block_sound divStartOps n c (Ag.refl 89 R) ok
    change Ag 89 X (divStartOps.foldl Prim.next R) at h
    simpa only [divStartOps, List.foldl_cons, List.foldl_nil, g0, g1, g2, g3] using h
  have im := (hX.mono (by decide : 19 ≤ 89)).prepared (prepared_data ((unchanged.mono
    (by decide)).prepared p) (by omega) (lab lead).val)
  have xx (i : ℕ) (hi : 128 ≤ i) (hno : i ≠ out + l) : X i = R i :=
    (hX i (Or.inr hi)).trans ((Function.update_of_ne hno _ C).trans (unchanged i (Or.inr hi)))
  have xs (i : ℕ) : X (sol + i) = R (sol + i) := xx _ (by omega) (by omega)
  have xl : X 44 = l := (hX _ (Or.inl (by decide))).trans ((Function.update_of_ne (by omega) _
    C).trans rfl)
  have xp : X 46 = (lab lead).val := (hX _ (Or.inl (by decide))).trans ((Function.update_of_ne
    (by omega) _ C).trans rfl)
  let f := fun i => (lab (rem (l + i) - lead * den i)).val
  have cell := div_scan im c hc hc' l e (k + e) sol lead den rem he (by omega) im.h11 (im.h15.trans
    hE)
    (by rw [im.h17, hE]) xl xp (fun i hi => (xs _).trans (hd i hi)) (fun i hi => (xs _).trans (hr _
      (by omega)))
  let U := (scan 42 divCase).exec n c X
  have hU : Ag 47 U (patch X (sol + l) e f) := cell
  have hh (i : ℕ) (hi : i < 128) : patch X (sol + l) e f i = X i := patch_out _ _ _ _ _ (Or.inl
    (by omega))
  have eq : divBody.exec n c R = U := by
    change (if R 44 = 0 then _ else _) = _; rw [ite_eq_right (by omega)]; rfl
  dsimp only; rw [eq]
  refine ⟨(hU.mono (by decide : 19 ≤ 47)).prepared (prepared_patch im (by omega) e f),
    (hU _ (Or.inl (by decide))).trans ((hh _ (by decide)).trans xl), ?_, ?_, ?_⟩
  · intro i hi
    rw [hU _ (Or.inr (by change 128 ≤ sol + i; omega))]
    by_cases hh : l ≤ i
    · change patch X (sol + l) e f (sol + i) = _
      rw [show sol + i = sol + l + (i - l) by omega, patch_in _ _ _ _ _ (by omega), lowerRow,
        ite_eq_left ⟨hh, hi⟩]
      simp [f, Nat.add_sub_cancel' hh, lead]
    · change patch X (sol + l) e f (sol + i) = _
      rw [patch_out _ _ _ _ _ (Or.inl (by omega)), xs, hr _ (by omega), lowerRow, ite_eq_right
        (by omega)]
  · intro i hi
    rw [hU _ (Or.inr (by change 128 ≤ sol + (k + e + i); omega))]
    exact (patch_out _ _ _ _ _ (Or.inr (by change sol + l + e ≤ sol + (k + e + i); omega))).trans
      ((xs _).trans (hd i hi))
  · intro j hj
    change U (out + j) = _
    rw [hU _ (Or.inr (by omega)), patch_out _ _ _ _ _ (Or.inl (by omega))]
    by_cases heq : j = l
    · subst j; rw [ite_eq_left rfl]; exact (hX _ (Or.inr (by omega))).trans (Function.update_self
      ..)
    · rw [ite_eq_right heq]; exact xx _ (by omega) (by omega)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private theorem div_counter_run {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F}
    {S : Finset (Fin n)} (hk : k ≤ n) (c : ℕ) (hc : 110 ≤ c) (hc' : c + 1 < 128) (den : ℕ → F)
    (e : ℕ) (hE : (S.card - k) / 2 = e) (steps l : ℕ) (hs : l ≤ steps) (hl : l ≤ k) (R : Regs)
    (p : Prepared lab k a w S R) (ctr : R 44 = l) (rem : ℕ → F)
    (hr : ∀ i < l + e, R (region n q 3 + i) = (lab (rem i)).val)
    (hd : ∀ i < e, R (region n q 3 + (k + e + i)) = (lab (den i)).val) :
    let U := runCount (divBody.exec n (c + 1)) c steps R
    Prepared lab k a w S U ∧ ∀ j < k, U (region n q 0 + j) =
      if j < l then (lab (divideCoeffs e den l rem j)).val else R (region n q 0 + j) := by
  have high (t i : ℕ) : 128 ≤ region n q t + i := by have := region_min n q t; omega
  induction steps generalizing l R rem with
  | zero =>
    have hh : l = 0 := by omega
    exact ⟨p, fun j _ => by simp [hh, runCount]⟩
  | succ steps ih =>
    rcases l with _ | l
    · let V := put R c steps
      have hV : Ag 89 V R := (Ag.refl 89 R).hide (by omega) (by omega)
      have hz : divBody.exec n (c + 1) R = R := by
        change (if R 44 = 0 then R else _) = R
        rw [ite_eq_left ctr]
      obtain ⟨pv, out⟩ := ih 0 (by omega) (by omega) V ((hV.mono (by decide)).prepared p)
        ((hV 44 (Or.inl (by decide))).trans ctr) rem
        (fun i hh => (hV _ (Or.inr (high 3 i))).trans (hr i hh))
        (fun i hi => (hV _ (Or.inr (high 3 (k + e + i)))).trans (hd i hi))
      dsimp only [runCount]; rw [hz]
      refine ⟨pv, fun j hj => ?_⟩
      simpa only [Nat.not_lt_zero, ↓reduceIte, hV _ (Or.inr (high 0 j))] using out j hj
    · let U := divBody.exec n (c + 1) R
      let V := put U c steps
      let lead := rem (l + e)
      let rem' := lowerRow e l den rem lead
      obtain ⟨pu, ct, ru, du, ou⟩ := div_step p hk (c + 1) (by omega) hc' l e (by omega) hE ctr den
        rem hr hd
      have hV : Ag 89 V U := (Ag.refl 89 U).hide (by omega) (by omega)
      obtain ⟨pv, out⟩ := ih l (by omega) (by omega) V ((hV.mono (by decide)).prepared pu)
        ((hV 44 (Or.inl (by decide))).trans ct) rem'
        (fun i hh => (hV _ (Or.inr (high 3 i))).trans (ru i hh))
        (fun i hi => (hV _ (Or.inr (high 3 (k + e + i)))).trans (du i hi))
      refine ⟨pv, fun j hj => ?_⟩
      change (runCount (divBody.exec n (c + 1)) c steps V) (region n q 0 + j) = _
      rw [out j hj, hV _ (Or.inr (high 0 j)), show U (region n q 0 + j) = _ from ou j hj]
      rcases lt_trichotomy j l with h | rfl | h
      · simp [divideCoeffs, h, show j < l + 1 by omega, Function.update_of_ne h.ne, rem', lead]
      · simp [divideCoeffs]
      · simp [show ¬ j < l by omega, show ¬ j < l + 1 by omega, h.ne']

private theorem quotient_correct {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F}
    {S : Finset (Fin n)} {R : Regs} (p : Prepared lab k a w S R) (hk : k ≤ n) (v : ℕ → F)
    (hsol : ∀ i < k + (S.card - k) / 2 + (S.card - k) / 2, R (region n q 3 + i) = (lab (v i)).val) :
    let e := (S.card - k) / 2
    let U := quotient.exec n 110 R
    Prepared lab k a w S U ∧ ∀ j : Fin k,
      U (region n q 0 + j) = (lab (divideCoeffs e (fun i => v (k + e + i)) k v j)).val := by
  let A := put (put R 44 k) 110 (n + 1)
  have low : Ag 19 A R := ((Ag.refl 19 R).hide (by decide : 19 ≤ 44) (by decide)).hide (by decide :
    19 ≤ 110) (by decide)
  have high (i : ℕ) : A (region n q 3 + i) = R (region n q 3 + i) :=
    low _ (Or.inr (by have := region_min n q 3; omega))
  obtain ⟨pu, hu⟩ := div_counter_run hk 110 (by decide) (by decide) (fun i => v (k + (S.card - k) /
    2 + i)) _ rfl
    (n + 1) k (by omega) le_rfl A (low.prepared p) rfl v (fun i hi => (high i).trans (hsol _
      (by omega)))
    (fun i hi => (high _).trans (hsol _ (by omega)))
  have he : quotient.exec n 110 R = runCount (divBody.exec n 111) 110 (n + 1) A := by
    change runCount (divBody.exec n 111) 110 (n + 1) (put (put R 44 (R 1)) 110 (n + 1)) = _
    rw [p.dimension]
  dsimp only; rw [he]
  exact ⟨pu, fun j => by simpa only [ite_eq_left j.isLt] using hu j j.isLt⟩

-- A solution in the coefficient buffer suffices for decoding.
private def SolvesOnHeap : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F] {q n k : ℕ} (lab : F ≃ Fin q) (a : Fin n ↪ F), k ≤ n →
    ∀ (S : Finset (Fin n)) (w : Fin n → F) (R : Regs), Prepared lab k a w S R →
      let e := (S.card - k) / 2
      let V := solveRows.exec n 110 (makeRows.exec n 110 R)
      (∃ x, Equations a w S k e x) → Prepared lab k a w S V ∧ ∃ v, Equations a w S k e v ∧
        ∀ i < k + e + e, V (region n q 3 + i) = (lab (v i)).val

private theorem refines_of_row_solver (solves : SolvesOnHeap) : RAMRefinesRows := by
  apply refines_of_heap
  intro F _ _ q n k lab a hk S w R img
  dsimp only
  intro hex
  let A := prepareWorkspace.exec n 110 R
  let B := solveRows.exec n 110 (makeRows.exec n 110 A)
  have p := prepared_correct img (by decide : 110 ≤ 110) (by decide : 110 < 128)
  obtain ⟨pb, v, hv, hm⟩ := solves lab a hk S w A p hex
  obtain ⟨pu, hu⟩ := quotient_correct pb hk v hm
  change Prepared _ _ _ _ _ (coreCmd.exec n 110 R) at pu
  refine ⟨pu.dimension, ?_, ?_, v, hv, fun j => ?_⟩
  · rw [pu.h8]; have := region_min n q 0; omega
  · rw [pu.h8]; simp [region, heapStart]; omega
  · rw [pu.h8]; exact hu j

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private abbrev Ix (n : ℕ) := Fin (n + 1)
private def rowAddr (n q : ℕ) (i : Ix n) := region n q 4 + i.val * (n + 1)
private def liftPivot {n q u : ℕ} (P : Fin u → Option (Ix n)) (j : Ix n) :=
  if h : j.val < u then ((P ⟨j, h⟩).map (rowAddr n q)).getD 0 else 0
private def equationsOf {F : Type*} {n u : ℕ} (M : Ix n → Ix n → F) (hu : u ≤ n) (i : Ix n) : EqRow
    (Fin u) F :=
  (fun j => M i ⟨j.val, by omega⟩, M i ⟨u, by omega⟩)

private structure Packed {F : Type*} [Field F] {q n k u : ℕ} (lab : F ≃ Fin q) (a w : Fin n → F)
    (S : Finset (Fin n))
    (M : Ix n → Ix n → F) (ord : Equiv.Perm (Ix n)) (P : Fin u → Option (Ix n)) (R : Regs) : Prop
      where
  layout : Prepared lab k a w S R
  dim : R 16 = u
  row : ∀ i j, R (rowAddr n q i + j.val) = (lab (M i j)).val
  order : ∀ j, R (region n q 1 + j.val) = rowAddr n q (ord j)
  pivot : ∀ j, R (region n q 2 + j.val) = liftPivot (q := q) P j

private theorem row_floor (n q : ℕ) (i : Ix n) : region n q 4 ≤ rowAddr n q i := by simp [rowAddr]
private theorem row_disjoint {n q : ℕ} {i j : Ix n} (h : i.val < j.val) : rowAddr n q i + (n + 1) ≤
    rowAddr n q j := by
  have hh := Nat.mul_le_mul_right (n + 1) (show i.val + 1 ≤ j.val by omega)
  rw [Nat.succ_mul] at hh; simp only [rowAddr]; omega
private theorem rowAddr_inj {n q : ℕ} : Function.Injective (rowAddr n q) := by
  intro i j h
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh | hh
  · have := row_disjoint (q := q) hh; omega
  · have := row_disjoint (q := q) hh; omega

private theorem Ag.packed {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R T : Regs}
    (h : Ag 19 T R) (r : Packed (k := k) lab a w S M o P R) : Packed (k := k) lab a w S M o P T :=
      by
  have higher (i d : ℕ) : 128 ≤ region n q i + d := by have := region_min n q i; omega
  refine ⟨h.prepared r.layout, (h _ (Or.inl (by decide))).trans r.dim, fun i j => ?_,
    fun j => (h _ (Or.inr (higher 1 j))).trans (r.order j), fun j => (h _ (Or.inr (higher 2
      j))).trans (r.pivot j)⟩
  exact (h _ (Or.inr (by have := higher 4 0; have := row_floor n q i; omega))).trans (r.row i j)

private def readPivotOps : List Prim := [.get 37 (v 26) (v 11), .get 38 (v 26) (v 25),
  .field 1 38 (v 38) (lit 0), .field 3 37 (v 37) (v 38)]
private def writeAnswer := putAt (v 6) (v 25) (v 37)
private def answerBody := seqs [getAt 26 (v 5) (v 25), .cond (v 26) (setR 37 (v 0))
    (block readPivotOps), writeAnswer]

private theorem read_pivot_value {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n
    → F} {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (r : Packed (k := k) lab a w S M o P R) (hu : u ≤ n) (i : Ix n) (j : Fin u) (hj : R 30 = j.val)
    (hp : R 31 = rowAddr n q i) (c : ℕ) :
    Ag 89 ((block readPivotOps).exec n c R) (put (put (put (put R 42 (lab ((equationsOf M hu
      i).2)).val)
      43 (lab ((equationsOf M hu i).1 j)).val) 43 (lab (((equationsOf M hu i).1 j)⁻¹)).val)
      42 (lab ((equationsOf M hu i).2 / (equationsOf M hu i).1 j)).val) := by
  let b := (equationsOf M hu i).2; let x := (equationsOf M hu i).1 j
  let A := put R 42 (lab b).val; let B := put A 43 (lab x).val; let C := put B 43 (lab x⁻¹).val
  have hb : 128 ≤ R 3 := by rw [r.layout.baseWord]; simp [heapStart]
  have hh : 128 ≤ R 31 := by rw [hp]; have := row_floor n q i; have := region_min n q 4; omega
  have h1 : (Prim.get 37 (v 26) (v 11)).next R = A := by
    apply congrArg (put R 42); change R (R 31 + R 16) = _; rw [hp, r.dim]; exact r.row i
      ⟨u, by omega⟩
  have h2 : (Prim.get 38 (v 26) (v 25)).next A = B := by
    apply congrArg (put A 43); change A (R 31 + R 30) = _
    rw [show A (R 31 + R 30) = R (R 31 + R 30) from Function.update_of_ne (by omega) .., hp,
      hj]; exact r.row i ⟨j.val, by omega⟩
  have b8 : Ag 8 B R := ((Ag.refl 8 R).hide (by decide : 8 ≤ 42) (by decide)).hide (by decide)
    (by decide)
  have good := image_field r.layout.toInputImage r.layout.h7
  have h3 : (Prim.field 1 38 (v 38) (lit 0)).next B = C := by
    apply congrArg (put B 43); change fieldCell B 1 (lab x).val 0 = _
    rw [bank_of_ag b8 hb]; simpa [fieldCell, addressInRow, opValue] using good 1 x (0:F)
  have h4 : (Prim.field 3 37 (v 37) (v 38)).next C = put C 42 (lab (b / x)).val := by
    apply congrArg (put C 42); change fieldCell C 3 (lab b).val (lab x⁻¹).val = _
    rw [bank_of_ag (b8.hide (by decide : 8 ≤ 43) (by decide)) hb, div_eq_mul_inv]; exact good 3 b
      x⁻¹
  have ok : AllValid R readPivotOps := by
    change (_ ∧ _ ∧ 128 ≤ R 31 + R 16) ∧ AllValid ((Prim.get 37 (v 26) (v 11)).next R) _; rw [h1]
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), by omega⟩, ?_⟩
    change (_ ∧ _ ∧ 128 ≤ R 31 + R 30) ∧ AllValid ((Prim.get 38 (v 26) (v 25)).next A) _; rw [h2]
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), by omega⟩, ?_⟩
    change (_ ∧ _ ∧ 128 ≤ B 3) ∧ AllValid ((Prim.field 1 38 (v 38) (lit 0)).next B) _; rw [h3]
    exact ⟨⟨simple_var _ (by decide), trivial, hb⟩, ⟨simple_var _ (by decide), simple_var _
      (by decide), hb⟩, trivial⟩
  have h := block_sound readPivotOps n c (Ag.refl 89 R) ok
  change Ag 89 ((block readPivotOps).exec n c R) (readPivotOps.foldl Prim.next R) at h
  simpa only [readPivotOps, List.foldl_cons, List.foldl_nil, h1, h2, h3, h4] using h

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def extendedSolution {F : Type*} [Field F] {n u : ℕ} (M : Ix n → Ix n → F)
    (hu : u ≤ n) (P : Fin u → Option (Ix n)) (j : ℕ) : F :=
  if h : j < u then readSolution (equationsOf M hu) P ⟨j, h⟩ else 0

private theorem answer_one {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (r : Packed (k := k) lab a w S M o P R) (hu : u ≤ n) (j : Ix n) (hj : R 30 = j.val) (c : ℕ) :
    Ag 31 (answerBody.exec n c R) (put R (region n q 3 + j.val) (lab (extendedSolution M hu P
      j.val)).val) := by
  let ptr := liftPivot (q := q) P j
  let G := (getAt 26 (v 5) (v 25)).exec n c R
  have hp := region_min n q 2
  have hs := region_min n q 3
  have hG : Ag 89 G (put R 31 ptr) := by
    have h := get_obs (n := n) (c := c) (Ag.refl 89 R) (by decide) (d := 26) (a := v 5) (b := v 25)
      (simple_var _ (by decide)) (simple_var _ (by decide))
      (by change 128 ≤ R 10 + R 30; rw [r.layout.h10]; omega)
    change Ag 89 G (put R 31 (R (R 10 + R 30))) at h
    rwa [r.layout.h10, hj, r.pivot] at h
  have rg : Ag 31 G R := (hG.mono (by decide)).trans ((Ag.refl 31 R).hide le_rfl (by decide))
  have gp : G 31 = ptr := (hG 31 (Or.inl (by decide))).trans rfl
  let V := (.cond (v 26) (setR 37 (v 0)) (block readPivotOps) : Cmd).exec n c G
  have cond : V = if ptr = 0 then put G 42 (G 5) else (block readPivotOps).exec n c G := by
    change (if G 31 = 0 then _ else _) = _; rw [gp]; rfl
  have gz : G 5 = (lab 0).val := (rg 5 (Or.inl (by decide))).trans r.layout.zlabelWord
  have emptyCase (hn : ptr = 0) (hv : extendedSolution M hu P j.val = 0) :
      Ag 31 V R ∧ V 42 = (lab (extendedSolution M hu P j.val)).val := by
    rw [cond, ite_eq_left hn, hv]; exact ⟨rg.hide (by decide) (by decide), (Function.update_self
      ..).trans gz⟩
  have result : Ag 31 V R ∧ V 42 = (lab (extendedSolution M hu P j.val)).val := by
    by_cases h : j.val < u
    · let col : Fin u := ⟨j.val, h⟩
      cases hc : P col with
      | none =>
        exact emptyCase (by simp [ptr, liftPivot, h, show P ⟨j.val, h⟩ = none from hc])
          (by simp [extendedSolution, h, readSolution, show P ⟨j.val, h⟩ = none from hc])
      | some i =>
        have hptr : ptr = rowAddr n q i := by simp [ptr, liftPivot, h, show P ⟨j.val, h⟩ = some i
          from hc]
        have floor := row_floor n q i
        have bound := region_min n q 4
        rw [cond, ite_eq_right (by omega)]
        let g := read_pivot_value ((rg.mono (by decide)).packed r) hu i col ((rg 30 (Or.inl
          (by decide))).trans hj) (gp.trans hptr) c
        let b := ((equationsOf M hu i).2); let x := (equationsOf M hu i).1 col
        have left : Ag 31 (put (put (put (put G 42 (lab b).val) 43 (lab x).val) 43 (lab x⁻¹).val)
          42 (lab (b / x)).val) R :=
          (((rg.hide (by decide : 31 ≤ 42) (by decide)).hide (by decide : 31 ≤ 43)
            (by decide)).hide (by decide : 31 ≤ 43) (by decide)).hide (by decide : 31 ≤ 42)
            (by decide)
        refine ⟨(g.mono (by decide : 31 ≤ 89)).trans left, (g 42 (Or.inl (by decide))).trans ?_⟩
        simp only [extendedSolution, dite_eq_left h, readSolution, show P ⟨j.val, h⟩ = some i from
          hc]
        rfl
    · exact emptyCase (by simp [ptr, liftPivot, h]) (by simp [extendedSolution, h])
  have wrote := put_obs (n := n) (c := c) (Ag.refl 89 V) (by decide) (a := v 6) (b := v 25)
    (x := v 37)
    (simple_var _ (by decide)) (simple_var _ (by decide)) (simple_var _ (by decide)) (by
      change 128 ≤ V 11 + V 30; rw [(result.1 11 (Or.inl (by decide))).trans r.layout.h11]; omega)
  change Ag 89 _ (put V (V 11 + V 30) (V 42)) at wrote
  rw [(result.1 11 (Or.inl (by decide))).trans r.layout.h11, (result.1 30 (Or.inl
    (by decide))).trans hj, result.2] at wrote
  exact (wrote.mono (by decide : 31 ≤ 89)).trans (result.1.write _ _)

private theorem output_solution {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n
    → F} {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (r : Packed (k := k) lab a w S M o P R) (hu : u ≤ n) (c : ℕ) (hc : 110 ≤ c) (hc' : c < 128) :
    let T := (scan 25 answerBody).exec n c R
    Prepared lab k a w S T ∧ ∀ j : Fin u, T (region n q 3 + j.val) = (lab (readSolution
      (equationsOf M hu) P j)).val := by
  let f := fun j => (lab (extendedSolution M hu P j)).val
  let B := fun t => patch R (region n q 3) t f
  have lo1 := region_before (by decide : 1 < 3) n q
  have lo2 := region_before (by decide : 2 < 3) n q
  have hi4 := region_before (by decide : 3 < 4) n q
  have hB (t : ℕ) (ht : t ≤ n + 1) : Packed (k := k) lab a w S M o P (B t) := by
    refine ⟨prepared_patch r.layout (region_min ..) t f, ?_, fun i j => ?_, fun j => ?_,
      fun j => ?_⟩
    · exact (patch_out _ _ _ _ _ (Or.inl (by have := region_min n q 3; omega))).trans r.dim
    · exact (patch_out _ _ _ _ _ (Or.inr (by have := row_floor n q i; omega))).trans (r.row i j)
    · exact (patch_out _ _ _ _ _ (Or.inl (by have := j.isLt; omega))).trans (r.order j)
    · exact (patch_out _ _ _ _ _ (Or.inl (by have := j.isLt; omega))).trans (r.pivot j)
  have inv := scan_invariant n c 25 answerBody (fun t T => Ag 30 T (B t)) R hc
    (by simpa [B, patch_zero] using Ag.refl 30 R)
    (fun _ _ _ h => h.hide (by omega) hc') (fun _ _ _ h => h.hide (by decide) (by decide))
  have g := inv (by
    intro j hj T ht idx
    have cell := answer_one ((ht.mono (by decide : 19 ≤ 30)).packed (hB j hj.le)) hu ⟨j, hj⟩ idx
      (c + 1)
    change Ag 31 _ (put T (region n q 3 + j) (f j)) at cell
    have hne : 30 ≠ region n q 3 + j := by have := region_min n q 3; omega
    refine ⟨?_, (cell 30 (Or.inl (by decide))).trans ((Function.update_of_ne hne _ T).trans idx)⟩
    change Ag _ _ (patch R (region n q 3) (j + 1) f)
    rw [patch_succ]; exact (cell.mono (by decide : 30 ≤ 31)).trans (ht.write _ _))
  refine ⟨(g.mono (by decide)).prepared (hB _ le_rfl).layout, fun j => ?_⟩
  rw [g _ (Or.inr (by have := region_min n q 3; omega))]
  change patch R (region n q 3) (n + 1) f (region n q 3 + j.val) = _
  rw [patch_in _ _ _ _ _ (by omega)]; simp [f, extendedSolution, j.isLt]

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def updatedMatrix {F : Type*} {n : ℕ} (M : Ix n → Ix n → F) (r : Ix n) (f : ℕ → F) :=
  Function.update M r (fun j => f j.val)
private theorem packed_row {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (h : Packed (k := k) lab a w S M o P R) (r : Ix n) (f : ℕ → F) :
    Packed (k := k) lab a w S (updatedMatrix M r f) o P (patch R (rowAddr n q r) (n + 1)
      (fun j => (lab (f j)).val)) := by
  have bound := row_floor n q r
  have hb := region_min n q 4
  have hr := region_before (by decide : 1 < 4) n q
  have hp := region_before (by decide : 2 < 4) n q
  refine ⟨prepared_patch h.layout (by omega) _ _, (patch_out _ _ _ _ _ (Or.inl (by omega))).trans
    h.dim, ?_,
    fun j => (patch_out _ _ _ _ _ (Or.inl (by have := j.isLt; omega))).trans (h.order j),
    fun j => (patch_out _ _ _ _ _ (Or.inl (by have := j.isLt; omega))).trans (h.pivot j)⟩
  intro i j
  rcases lt_trichotomy i.val r.val with hi | hi | hi
  · have hh := row_disjoint (q := q) hi
    rw [patch_out _ _ _ _ _ (Or.inl (by have := j.isLt; omega)), updatedMatrix,
      Function.update_of_ne (show i ≠ r from fun he => by subst r; omega)]
    exact h.row i j
  · have he := Fin.ext hi; subst r; rw [patch_in _ _ _ _ _ j.isLt, updatedMatrix,
    Function.update_self]
  · have hh := row_disjoint (q := q) hi
    rw [patch_out _ _ _ _ _ (Or.inr (by omega)), updatedMatrix, Function.update_of_ne (show i ≠ r
      from fun he => by subst r; omega)]
    exact h.row i j

private def swapping (R : Regs) (n q : ℕ) (r t : Ix n) (j : ℕ) (oldPtr newPtr : ℕ) :=
  put (put (put R (region n q 1 + t.val) oldPtr) (region n q 1 + r.val) newPtr) (region n q 2 + j)
    newPtr
private theorem packed_swap {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (h : Packed (k := k) lab a w S M o P R) (hu : u ≤ n) (r t : Ix n) (c : Fin u) :
    Packed (k := k) lab a w S M ((Equiv.swap r t).trans o) (Function.update P c (some (o t)))
      (swapping R n q r t c.val (rowAddr n q (o r)) (rowAddr n q (o t))) := by
  let ord := region n q 1; let piv := region n q 2
  have h1 : heapStart n q + 128 ≤ ord := region_min ..
  have h2 : heapStart n q + 128 ≤ piv := region_min ..
  have ho : ord + (n + 1) ≤ piv := region_before (by decide : 1 < 2) ..
  have hmat : piv + (n + 1) ≤ region n q 4 := region_before (by decide : 2 < 4) ..
  let newPtr := rowAddr n q (o t); let oldPtr := rowAddr n q (o r)
  let A := put R (ord + t) oldPtr; let B := put A (ord + r) newPtr; let C := put B (piv + c) newPtr
  change Packed _ _ _ _ _ _ _ C
  have same (i : ℕ) (hi : i ≠ piv + c) (hr : i ≠ ord + r) (ht : i ≠ ord + t) : C i = R i :=
    (Function.update_of_ne hi ..).trans ((Function.update_of_ne hr ..).trans (Function.update_of_ne
      ht ..))
  refine ⟨prepared_data (prepared_data (prepared_data h.layout (by omega : heapStart n q + 128 ≤
    ord + t) _) (by omega : heapStart n q + 128 ≤ ord + r) _) (by omega) _,
    (same 16 (by omega) (by omega) (by omega)).trans h.dim, ?_, ?_, ?_⟩
  · intro i j; have := row_floor n q i
    exact (same _ (by have := c.isLt; omega) (by have := r.isLt; omega)
      (by have := t.isLt; omega)).trans (h.row i j)
  · intro i
    have sep : ord + i.val ≠ piv + c.val := by have := i.isLt; omega
    change C (ord + i.val) = rowAddr n q (o ((Equiv.swap r t) i))
    rw [show C (ord + i) = B (ord + i) from Function.update_of_ne sep ..]
    by_cases ir : i = r
    · subst i; rw [Equiv.swap_apply_left]; exact Function.update_self ..
    · rw [show B (ord + i) = A (ord + i) from Function.update_of_ne (by exact fun he => ir (Fin.ext
      (Nat.add_left_cancel he))) ..]
      by_cases it : i = t
      · subst i; rw [Equiv.swap_apply_right]; exact Function.update_self ..
      · rw [Equiv.swap_apply_of_ne_of_ne ir it]
        have hne : ord + i.val ≠ ord + t.val := fun he => it (Fin.ext (Nat.add_left_cancel he))
        exact (Function.update_of_ne hne _ R).trans (h.order i)
  · intro i
    by_cases he : i.val = c.val
    · change C (piv + i.val) = _
      simp [liftPivot, he, C, put, newPtr]
    · have hs := same (piv + i) (by omega) (by have := r.isLt; omega) (by have := t.isLt; omega)
      rw [hs, h.pivot]; unfold liftPivot; split_ifs with hi
      · rw [Function.update_of_ne (show (⟨i.val, hi⟩ : Fin u) ≠ c from fun h => he (congrArg
        Fin.val h))]
      · rfl

private def swapOps : List Prim := [.get 28 (v 4) (v 24), .write (v 4) (v 30) (v 28),
  .write (v 4) (v 24) (v 26), .write (v 5) (v 25) (v 26)]
private theorem swap_correct {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F} {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (p : Packed (k := k) lab a w S M o P R) (hu : u ≤ n) (r t : Ix n) (j : Fin u) (c : ℕ)
    (hr : R 29 = r.val) (ht : R 35 = t.val) (hj : R 30 = j.val) (hp : R 31 = rowAddr n q (o t)) :
    let X := (block swapOps).exec n c R
    Packed (k := k) lab a w S M ((Equiv.swap r t).trans o) (Function.update P j (some (o t))) X ∧
      X 29 = r.val ∧ X 30 = j.val ∧ X 31 = rowAddr n q (o t) ∧ X 36 = R 36 := by
  let op := R 9; let pp := R 10
  have ho : 128 ≤ op := by change 128 ≤ R 9; rw [p.layout.h9]; have := region_min n q 1; omega
  have hv : 128 ≤ pp := by change 128 ≤ R 10; rw [p.layout.h10]; have := region_min n q 2; omega
  let old := rowAddr n q (o r); let newP := rowAddr n q (o t)
  let A := put R 33 old; let B := put A (op + t) old; let C := put B (op + r) newP; let D := put C
    (pp + j) newP
  have ord : R (op + r) = old := by change R (R 9 + r.val) = _; rw [p.layout.h9]; exact p.order r
  have lowB (i : ℕ) (h : i < 128) : B i = A i := Function.update_of_ne (by omega) ..
  have lowC (i : ℕ) (h : i < 128) : C i = A i := (Function.update_of_ne (by omega) _ B).trans
    (lowB i h)
  have lowD (i : ℕ) (h : i < 128) : D i = A i := (Function.update_of_ne (by omega) _ C).trans
    (lowC i h)
  have a1 : (Prim.get 28 (v 4) (v 24)).next R = A := by
    change put R 33 (R (op + R 29)) = _
    rw [hr, ord]
  have a2 : (Prim.write (v 4) (v 30) (v 28)).next A = B := by
    change put A (op + R 35) old = _
    rw [ht]
  have a3 : (Prim.write (v 4) (v 24) (v 26)).next B = C := by
    change put B (B 9 + B 29) (B 31) = _; rw [lowB 9 (by decide), lowB 29 (by decide), lowB 31
      (by decide), show A 29 = r.val from hr, show A 31 = newP from hp]; rfl
  have a4 : (Prim.write (v 5) (v 25) (v 26)).next C = D := by
    change put C (C 10 + C 30) (C 31) = _; rw [lowC 10 (by decide), lowC 30 (by decide), lowC 31
      (by decide), show A 30 = j.val from hj, show A 31 = newP from hp]; rfl
  have ok : AllValid R swapOps := by
    change (_ ∧ _ ∧ 128 ≤ op + R 29) ∧ AllValid ((Prim.get 28 (v 4) (v 24)).next R) _; rw [a1]
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), by omega⟩, ?_⟩
    change (_ ∧ _ ∧ _ ∧ 128 ≤ op + R 35) ∧ AllValid ((Prim.write (v 4) (v 30) (v 28)).next A) _;
      rw [a2]
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _
      (by decide), by omega⟩, ?_⟩
    change (_ ∧ _ ∧ _ ∧ 128 ≤ B 9 + B 29) ∧ AllValid ((Prim.write (v 4) (v 24) (v 26)).next B) _;
      rw [a3]
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _
      (by decide), by rw [lowB 9 (by decide)]; change 128 ≤ op + B 29; omega⟩, ?_⟩
    exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _ (by decide), by
      change 128 ≤ C 10 + C 30
      rw [lowC 10 (by decide)]; change 128 ≤ pp + C 30; omega⟩, trivial⟩
  let X := (block swapOps).exec n c R
  have hg := block_sound swapOps n c (Ag.refl 89 R) ok
  change Ag 89 X (swapOps.foldl Prim.next R) at hg
  have hX : Ag 89 X D := by simpa only [swapOps, List.foldl_cons, List.foldl_nil, a1, a2, a3,
    a4] using hg
  have hd : D = swapping A n q r t j.val old newP := by
    dsimp only [D, C, B, op, pp, swapping]
    rw [p.layout.h9, p.layout.h10]
  have ps := packed_swap (((Ag.refl 19 R).hide (by decide : 19 ≤ 33) (by decide) (x := old)).packed
    p) hu r t j
  rw [← hd] at ps
  exact ⟨(hX.mono (by decide)).packed ps, (hX 29 (Or.inl (by decide))).trans ((lowD _
    (by decide)).trans hr),
    (hX 30 (Or.inl (by decide))).trans ((lowD _ (by decide)).trans hj),
    (hX 31 (Or.inl (by decide))).trans ((lowD _ (by decide)).trans hp), (hX 36 (Or.inl
      (by decide))).trans ((lowD _ (by decide)).trans rfl)⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def matClear {F : Type*} [Field F] {n : ℕ} (M : Ix n → Ix n → F) (p c i : Ix n) : Ix n →
    F :=
  if i = p then M p else fun j => M i j - (M i c / M p c) * M p j
private def rowFn {F : Type*} [Zero F] {n : ℕ} (f : Ix n → F) (j : ℕ) : F := if h : j < n + 1 then
    f ⟨j, h⟩ else 0
private def factorOps : List Prim := [.get 29 (v 28) (v 25), .field 3 32 (v 29) (v 31)]
private def doAxpy := ifEq (v 32) (v 0) .skip (scan 33 axpyCell)
private def nonpivotRow := seqs [getAt 29 (v 28) (v 25), fieldOp 3 32 (v 29) (v 31), doAxpy]
private def sweepBody := seqs [getAt 28 (v 4) (v 27), ifEq (v 28) (v 26) .skip nonpivotRow]

set_option maxHeartbeats 1200000 in
-- Unfolding the three nested loops also checks the framing of their scratch registers.
private theorem sweep_row {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (pack : Packed (k := k) lab a w S M o P R) (c : ℕ) (hc : 110 ≤ c) (hc' : c < 128)
    (j col pivot : Ix n) (idx : R 32 = j.val) (column : R 30 = col.val) (pp : R 31 = rowAddr n q
      pivot)
    (inv : R 36 = (lab (M pivot col)⁻¹).val) : let T := sweepBody.exec n c R
    Packed (k := k) lab a w S (Function.update M (o j) (matClear M pivot col (o j))) o P T ∧
      (∀ l < 33, T l = R l) ∧ T 36 = R 36 := by
  let i := o j; let addr := rowAddr n q i; let piv := rowAddr n q pivot
  let A := (getAt 28 (v 4) (v 27)).exec n c R
  have ha := get_obs (n := n) (c := c) (Ag.refl 89 R) (by decide) (d := 28) (a := v 4) (b := v 27)
    (simple_var _ (by decide)) (simple_var _ (by decide))
    (by change 128 ≤ R 9 + R 32; rw [pack.layout.h9]; have := region_min n q 1; omega)
  change Ag 89 A (put R 33 (R (R 9 + R 32))) at ha
  rw [pack.layout.h9, idx, pack.order] at ha
  obtain ⟨B, hB, he⟩ := eq_dispatch (v 28) (v 26) .skip nonpivotRow n c A (simple_var _
    (by decide)) (simple_var _ (by decide))
  let S1 := put R 33 addr
  have b := hB.trans ha
  change Ag 89 B S1 at b
  have b33 : B 33 = addr := (b 33 (Or.inl (by decide))).trans rfl
  have fr : Ag 33 B R := (b.mono (by decide)).trans ((Ag.refl 33 R).hide le_rfl (by decide))
  have b36 : B 36 = R 36 := (b 36 (Or.inl (by decide))).trans rfl
  change (ifEq (v 28) (v 26) .skip nonpivotRow).exec n c A = (if A 33 = A 31 then B else
    nonpivotRow.exec n c B) at he
  rw [(ha 33 (Or.inl (by decide))).trans (show S1 33 = addr from rfl), (ha 31 (Or.inl
    (by decide))).trans pp] at he
  dsimp only; change (fun T : Regs => Packed _ _ _ _ _ _ _ T ∧ (∀ l < 33, T l = R l) ∧ T 36 = R 36)
    ((ifEq (v 28) (v 26) .skip nonpivotRow).exec n c A)
  rw [he]; by_cases hip : i = pivot
  · have hs : addr = rowAddr n q pivot := congrArg (rowAddr n q) hip
    rw [ite_eq_left hs]
    have same : Function.update M (o j) (matClear M pivot col (o j)) = M := by
      simp [matClear, show o j = pivot from hip]
    rw [same]; exact ⟨(fr.mono (by decide)).packed pack, fun l hl => fr l (Or.inl hl), b36⟩
  · rw [ite_eq_right (show addr ≠ rowAddr n q pivot from fun he => hip (rowAddr_inj he))]
    let entry := M i col; let y := M pivot col; let ratio := entry / y
    let X := put B 34 (lab entry).val; let Y := put X 37 (lab ratio).val
    have b31 : B 31 = piv := (fr 31 (Or.inl (by decide))).trans pp
    have b30 : B 30 = col.val := (fr 30 (Or.inl (by decide))).trans column
    have ba : heapStart n q + 128 ≤ addr := (region_min ..).trans (row_floor ..)
    have bp : heapStart n q + 128 ≤ piv := (region_min ..).trans (row_floor ..)
    have g1 : (Prim.get 29 (v 28) (v 25)).next B = X := by
      apply congrArg (put B 34); change B (B 33 + B 30) = _; rw [b33, b30, fr _ (Or.inr
        (by omega)), pack.row]
    have packB := (fr.mono (by decide)).packed pack
    have g2 : (Prim.field 3 32 (v 29) (v 31)).next X = Y := by
      apply congrArg (put X 37); change fieldCell X 3 (lab entry).val (B 36) = _
      rw [b36, inv, bank_of_ag ((Ag.refl 8 B).hide (by decide : 8 ≤ 34) (by decide))
        (by rw [packB.layout.baseWord]; simp [heapStart])]
      simpa [ratio, div_eq_mul_inv, opValue, y] using (image_field packB.layout.toInputImage
        packB.layout.h7) 3 entry y⁻¹
    let T := (block factorOps).exec n c B
    have hT := block_sound factorOps n c (Ag.refl 89 B) (by
      change (_ ∧ _ ∧ 128 ≤ B 33 + B 30) ∧ AllValid ((Prim.get 29 (v 28) (v 25)).next B) _; rw [g1]
      exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide), by omega⟩,
        ⟨simple_var _ (by decide), simple_var _ (by decide), by
          change 128 ≤ B 3; rw [packB.layout.baseWord]; simp [heapStart]⟩, trivial⟩)
    change Ag 89 T (factorOps.foldl Prim.next B) at hT
    simp only [factorOps, List.foldl_cons, List.foldl_nil, g1, g2] at hT
    obtain ⟨U, hU, hu⟩ := eq_dispatch (v 32) (v 0) .skip (scan 33 axpyCell) n c T (simple_var _
      (by decide)) (simple_var _ (by decide))
    have obs := hU.trans hT
    have uy : Ag 34 U B := (obs.mono (by decide)).trans (((Ag.refl 34 B).hide le_rfl (by decide :
      34 < 128)).hide (by decide : 34 ≤ 37) (by decide))
    have ur : Ag 33 U R := (uy.mono (by decide)).trans fr
    have u36 : U 36 = R 36 := (obs 36 (Or.inl (by decide))).trans b36
    have upack := (ur.mono (by decide)).packed pack
    change doAxpy.exec n c T = if T 37 = T 5 then U else (scan 33 axpyCell).exec n c U at hu
    rw [(hT 37 (Or.inl (by decide))).trans (show Y 37 = (lab ratio).val from rfl),
      (hT 5 (Or.inl (by decide))).trans (show Y 5 = (lab 0).val from packB.layout.zlabelWord)] at hu
    change (fun Z : Regs => Packed _ _ _ _ _ _ _ Z ∧ (∀ l < 33, Z l = R l) ∧ Z 36 = R 36)
      (doAxpy.exec n c T)
    rw [hu]; by_cases hz : ratio = 0
    · rw [ite_eq_left (congrArg (fun x => (lab x).val) hz)]
      have same : Function.update M (o j) (matClear M pivot col (o j)) = M := by
        have f : matClear M pivot col i = M i := by funext z; simp [matClear, hip, show M i col / M
          pivot col = 0 from hz]
        change Function.update M i (matClear M pivot col i) = M; rw [f]; simp
      rw [same]; exact ⟨upack, fun l hl => ur l (Or.inl hl), u36⟩
    · rw [ite_eq_right (fun h => hz (lab.injective (Fin.ext h)))]
      have sep : piv + n + 1 ≤ addr ∨ addr + n + 1 ≤ piv := by
        rcases lt_or_gt_of_ne (show pivot.val ≠ i.val from fun h => hip (Fin.ext h.symm)) with h | h
        · left; exact (Nat.add_assoc ..) ▸ row_disjoint (q := q) h
        · right; exact (Nat.add_assoc ..) ▸ row_disjoint (q := q) h
      have cell := axpy_row_correct upack.layout.toInputImage upack.layout.h7 hc hc' ratio
        (rowFn (M pivot)) (rowFn (M i)) piv addr ((ur _ (Or.inl (by decide))).trans pp)
        ((uy _ (Or.inl (by decide))).trans b33) ((obs _ (Or.inl (by decide))).trans rfl) bp ba sep
        (fun l hl => by simpa [piv, rowFn, hl] using upack.row pivot ⟨l, hl⟩)
        (fun l hl => by simpa [addr, rowFn, hl] using upack.row i ⟨l, hl⟩)
      let f := fun l => rowFn (M i) l - ratio * rowFn (M pivot) l
      have eqM : updatedMatrix M i f = Function.update M (o j) (matClear M pivot col (o j)) := by
        apply congrArg (Function.update M i); funext l
        change f l = matClear M pivot col i l
        simp only [f, rowFn, dite_eq_left l.isLt, matClear, ite_eq_right hip, ratio, entry, y]
      have pk := packed_row upack i f
      rw [eqM] at pk
      have low (l : ℕ) (hl : l < 38) : (scan 33 axpyCell).exec n c U l = U l := (cell l
        (Or.inl hl)).trans (patch_out _ _ _ _ _ (Or.inl (by omega)))
      exact ⟨(cell.mono (by decide)).packed pk, fun l hl => (low l (by omega)).trans (ur l
        (Or.inl hl)), (low _ (by decide)).trans u36⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private theorem sweep_matrix {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F} {S : Finset (Fin n)}
    {M : Ix n → Ix n → F} {o : Equiv.Perm (Ix n)} {P : Fin u → Option (Ix n)} {R : Regs}
    (pack : Packed (k := k) lab a w S M o P R) (c : ℕ) (hc : 110 ≤ c) (hc' : c + 1 < 128)
    (col pivot : Ix n) (column : R 30 = col.val) (pp : R 31 = rowAddr n q pivot) (inv : R 36 = (lab
      (M pivot col)⁻¹).val) :
    let T := (scan 27 sweepBody).exec n c R
    Packed (k := k) lab a w S (matClear M pivot col) o P T ∧ T 29 = R 29 ∧ T 30 = R 30 := by
  let A := fun (t : ℕ) (i : Ix n) => if (o.symm i).val < t then matClear M pivot col i else M i
  have az : A 0 = M := by funext i; simp [A]
  have afinal : A (n + 1) = matClear M pivot col := by funext i; simp [A, (o.symm i).isLt]
  have pivot_eq (t : ℕ) : A t pivot = M pivot := by simp [A, matClear]
  let I := fun t T => Packed (k := k) lab a w S (A t) o P T ∧ T 29 = R 29 ∧ T 30 = R 30 ∧ T 31 = R
    31 ∧ T 36 = R 36
  have frame {t : ℕ} {T : Regs} (h : I t T) (z i : ℕ) (hp : 19 ≤ i) (hi : i < 128)
      (a29 : i ≠ 29) (a30 : i ≠ 30) (a31 : i ≠ 31) (a36 : i ≠ 36) : I t (put T i z) :=
    ⟨((Ag.refl 19 T).hide hp hi).packed h.1, (Function.update_of_ne a29.symm _ T).trans h.2.1,
      (Function.update_of_ne a30.symm _ T).trans h.2.2.1, (Function.update_of_ne a31.symm _
        T).trans h.2.2.2.1,
      (Function.update_of_ne a36.symm _ T).trans h.2.2.2.2⟩
  have hrun := scan_invariant n c 27 sweepBody I R hc ⟨az ▸ pack, rfl, rfl, rfl, rfl⟩
    (fun _ _ z h => frame h z c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun _ _ z h => frame h z 32 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
  have g := hrun (by
    intro j hj T ht idx
    let jj : Ix n := ⟨j, hj⟩
    have src : A j (o jj) = M (o jj) := by simp [A, jj]
    have dm : Function.update (A j) (o jj) (matClear (A j) pivot col (o jj)) = A (j + 1) := by
      funext i
      by_cases he : i = o jj
      · subst i; rw [Function.update_self]; change _ = if (o.symm (o jj)).val < j + 1 then _ else _
        rw [o.symm_apply_apply, ite_eq_left (by change j < j + 1; omega)]
        by_cases h : o jj = pivot
        · simp [matClear, h, pivot_eq]
        · simp [matClear, h, src, pivot_eq]
      · have hne : (o.symm i).val ≠ j := by
          intro h; have hh : o.symm i = jj := Fin.ext h
          exact he (by rw [← hh, o.apply_symm_apply])
        rw [Function.update_of_ne he]; simp only [A]; split_ifs <;> first | rfl | omega
    obtain ⟨pk, lo, s36⟩ := sweep_row ht.1 (c + 1) (by omega) hc' jj col pivot idx
      (ht.2.2.1.trans column) (ht.2.2.2.1.trans pp) (by rw [pivot_eq]; exact ht.2.2.2.2.trans inv)
    rw [dm] at pk
    exact ⟨⟨pk, (lo _ (by decide)).trans ht.2.1, (lo _ (by decide)).trans ht.2.2.1, (lo _
      (by decide)).trans ht.2.2.2.1,
      s36.trans ht.2.2.2.2⟩, (lo _ (by decide)).trans idx⟩)
  exact ⟨afinal ▸ g.1, g.2.1, g.2.2.1⟩

private def Aligned {n u : ℕ} (P : Fin u → Option (Ix n)) (o : Equiv.Perm (Ix n)) (rank : ℕ) :=
  ∀ i : Ix n, Used P (o i) ↔ i.val < rank
private theorem aligned_swap {n u : ℕ} {P : Fin u → Option (Ix n)} {o : Equiv.Perm (Ix n)}
    {rank : ℕ} (aligned : Aligned P o rank) (r t : Ix n) (col : Fin u) (hr : r.val = rank)
    (ht : rank ≤ t.val) (fresh : P col = none) :
    Aligned (Function.update P col (some (o t))) ((Equiv.swap r t).trans o) (rank + 1) := by
  let P' := Function.update P col (some (o t))
  have hu (i : Ix n) : Used P' (o i) ↔ i = t ∨ Used P (o i) := by
    constructor
    · rintro ⟨j, hj⟩; by_cases hc : j = col
      · subst j; exact Or.inl (o.injective (Option.some.inj (by simpa [P'] using hj.symm)))
      · exact Or.inr ⟨j, by simpa [P', Function.update_of_ne hc] using hj⟩
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨col, Function.update_self ..⟩
      · have hn : j ≠ col := by rintro rfl; rw [fresh] at hj; contradiction
        exact ⟨j, by simpa [P', Function.update_of_ne hn] using hj⟩
  intro j
  change Used P' (o ((Equiv.swap r t) j)) ↔ _
  rw [hu, aligned]
  by_cases h : j = r
  · subst j; simp [hr]
  · by_cases h' : j = t
    · subst j; rw [Equiv.swap_apply_right, hr]; have ne : r.val ≠ t.val := fun H => h ((Fin.ext
      H).symm)
      exact ⟨fun hh => hh.elim (fun he => (h he.symm).elim) (fun hl => (lt_irrefl _ hl).elim),
        fun hl => (by omega : False).elim⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h h']; have := (show j.val ≠ r.val from fun h' => h (Fin.ext
      h')); simp [h']; omega

private theorem row_eq_clear {F : Type*} [Field F] {u n : ℕ} (M : Ix n → Ix n → F) (hu : u ≤ n)
    (r : Ix n) (c : Fin u) : equationsOf (matClear M r ⟨c.val, by omega⟩) hu = clearAt (equationsOf
      M hu) r c := by
  funext i
  by_cases h : i = r <;> simp [equationsOf, clearAt, matClear, h]

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset
private def beforeCols (u t : ℕ) := (univ : Finset (Fin u)).filter (fun j => j.val < t)
private theorem before_next {u : ℕ} (c : Fin u) : beforeCols u (c.val + 1) = insert c (beforeCols u
    c.val) := by
  ext j; simp [beforeCols, Fin.ext_iff]; omega
private theorem before_all {u t : ℕ} (h : u ≤ t) : beforeCols u t = univ := by
  ext j; simp [beforeCols]; omega

private def Phase {F : Type*} [Field F] {q n k u : ℕ} (lab : F ≃ Fin q) (a w : Fin n → F)
    (S : Finset (Fin n))
    (hu : u ≤ n) (orig : Ix n → EqRow (Fin u) F) (t : ℕ) (R : Regs) :=
  ∃ M ord P, Packed (k := k) lab a w S M ord P R ∧ Reduced (equationsOf M hu) P (beforeCols u t) ∧
    Aligned P ord (R 29) ∧ R 29 ≤ n + 1 ∧ ∀ x, Satisfies (equationsOf M hu) x ↔ Satisfies orig x
private theorem Ag.phase {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {hu : u ≤ n} {orig : Ix n → EqRow (Fin u) F} {t : ℕ} {R T : Regs} (h : Ag 30 T R) (p : Phase
      (k := k) lab a w S hu orig t R) :
    Phase (k := k) lab a w S hu orig t T := by
  obtain ⟨M, o, P, pack, red, al, rank, eqn⟩ := p
  refine ⟨M, o, P, (h.mono (by decide)).packed pack, red, ?_, ?_, eqn⟩ <;> rwa [h 29 (Or.inl
    (by decide))]

set_option maxHeartbeats 1500000 in
-- Relate the pivot search, permutation, and row updates to a single echelon invariant.
private theorem pivot_correct {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F} {S : Finset (Fin n)}
    {hu : u ≤ n} {orig : Ix n → EqRow (Fin u) F} {R : Regs} (j : Fin u) {c : ℕ} (hc : 110 ≤ c)
      (hc' : c + 1 < 128)
    (phase : Phase (k := k) lab a w S hu orig j.val R) (hj : R 30 = j.val) :
    let T := pivotStep.exec n c R
    Phase (k := k) lab a w S hu orig (j.val + 1) T ∧ T 30 = j.val := by
  obtain ⟨M, o, P, p, red, al, rank, eqn⟩ := phase
  let col : Ix n := ⟨j.val, by omega⟩
  let adr := rowFn (fun i => rowAddr n q (o i))
  let vals := rowFn (fun i => M (o i) col)
  let E := searchPivot.exec n c R
  have base := region_min n q 1
  have sr := search_correct R p.layout.toInputImage p.layout.h7 hc (by omega) adr vals
    (by rw [p.layout.h9]; omega)
    (by
      intro i hi
      simp [adr, rowFn, hi]
      have := row_floor n q (o ⟨i, hi⟩); have := region_min n q 4; omega)
    (by intro i hi; rw [p.layout.h9]; simpa [adr, rowFn, hi] using p.order ⟨i, hi⟩)
    (by intro i hi; rw [hj]; simpa [adr, vals, rowFn, hi, col] using p.row (o ⟨i, hi⟩) col)
  obtain ⟨low, found⟩ := sr
  change Ag 31 E R at low
  change Searched lab (R 29) (n + 1) adr vals E at found
  have ep := (low.mono (by decide)).packed p
  have jnew : j ∉ beforeCols u j.val := by simp [beforeCols]
  let success := seqs [getAt 28 (v 4) (v 24), putAt (v 4) (v 30) (v 28), putAt (v 4) (v 24) (v 26),
    putAt (v 5) (v 25) (v 26), scan 27 sweepBody, inc 24]
  have run : pivotStep.exec n c R = if E 31 = 0 then E else success.exec n c E := rfl
  dsimp only; rw [run]
  rcases found with ⟨hz, no⟩ | ⟨t, rt, bt, hn, ptr, idx, inv⟩
  · rw [ite_eq_left hz]
    have no' (i : Ix n) (unused : ¬ Used P i) : ((equationsOf M hu) i).1 j = 0 := by
      let s := o.symm i
      have hi : ¬s.val < R 29 := fun h => unused (by simpa [s] using (al s).mpr h)
      have hh := no s.val (by omega) s.isLt
      change rowFn (fun l => M (o l) col) s.val = 0 at hh
      rw [rowFn, dite_eq_left s.isLt] at hh
      change M i col = 0
      simpa only [s, o.apply_symm_apply] using hh
    refine ⟨⟨M, o, P, ep, ?_, ?_, ?_, eqn⟩, (low 30 (Or.inl (by decide))).trans hj⟩
    · rw [before_next]; exact reduced_skip red j no'
    · rwa [low 29 (Or.inl (by decide))]
    · rwa [low 29 (Or.inl (by decide))]
  · let t0 : Ix n := ⟨t, bt⟩
    let r0 : Ix n := ⟨R 29, by omega⟩
    let piv := o t0
    have hptr : E 31 = rowAddr n q piv := by simpa [adr, rowFn, bt, piv, t0] using ptr
    have nz : M piv col ≠ 0 := by simpa [vals, rowFn, bt, piv, t0] using hn
    have hrec : E 36 = (lab (M piv col)⁻¹).val := by simpa [vals, rowFn, bt, piv, t0] using inv
    rw [ite_eq_right (by have := row_floor n q piv; have := region_min n q 4; omega)]
    let X := (block swapOps).exec n c E
    obtain ⟨px, xr, xj, xp, xi⟩ := swap_correct ep hu r0 t0 j c (low 29 (Or.inl (by decide))) idx
      ((low 30 (Or.inl (by decide))).trans hj) hptr
    let Z := (scan 27 sweepBody).exec n c X
    obtain ⟨pz, zr, zj⟩ := sweep_matrix px c hc hc' col piv xj xp (xi.trans hrec)
    let T := put Z 29 (Z 29 + 1)
    have pc : Packed (k := k) lab a w S (matClear M piv col) ((Equiv.swap r0 t0).trans o)
      (Function.update P j (some piv)) T :=
      ((Ag.refl 19 Z).hide (by decide : 19 ≤ 29) (by decide)).packed pz
    have rank' : T 29 = R 29 + 1 := (Function.update_self ..).trans (congrArg (·+1) (zr.trans xr))
    have unused : ¬ Used P piv := fun h => Nat.not_lt.mpr rt ((al t0).mp h)
    have fresh : P j = none := by
      cases hp : P j with
      | none => rfl
      | some i => exact (jnew (red.listed _ _ hp)).elim
    have clr : equationsOf (matClear M piv col) hu = clearAt (equationsOf M hu) piv j :=
      row_eq_clear ..
    change Phase _ _ _ _ _ orig _ T ∧ T 30 = j.val
    refine ⟨⟨_, _, _, pc, ?_, ?_, ?_, ?_⟩, zj.trans xj⟩
    · rw [clr, before_next]; exact reduced_pivot red j jnew piv unused nz
    · rw [rank']; exact aligned_swap al r0 t0 j rfl rt fresh
    · rw [rank']; omega
    · intro x; rw [clr]; exact (clear_equiv _ piv j x).trans (eqn x)

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset
private def columnBody := ifLt (v 25) (v 11) pivotStep .skip
private theorem solve_packed {F : Type*} [Field F] {q n k u : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F} {S : Finset (Fin n)}
    {M₀ : Ix n → Ix n → F} {R : Regs} (hu : u ≤ n) (init : Packed (k := k) lab a w S M₀ (Equiv.refl
      _) (fun _ : Fin u => none) R)
    (consistent : ∃ x, Satisfies (equationsOf M₀ hu) x) : let U := solveRows.exec n 110 R
    Prepared lab k a w S U ∧ ∃ v : ℕ → F, Satisfies (equationsOf M₀ hu) (fun j => v j.val) ∧
      ∀ i < u, U (region n q 3 + i) = (lab (v i)).val := by
  let orig := equationsOf M₀ hu
  let A := put R 29 0
  have pa : Packed (k := k) lab a w S M₀ (Equiv.refl _) (fun _ : Fin u => none) A :=
    ((Ag.refl 19 R).hide (by decide : 19 ≤ 29) (by decide)).packed init
  have empty : beforeCols u 0 = ∅ := by ext j; simp [beforeCols]
  have st : Phase (k := k) lab a w S hu orig 0 A := by
    refine ⟨M₀, Equiv.refl _, fun _ => none, pa, ?_, ?_, by change 0 ≤ n + 1; omega,
      fun _ => Iff.rfl⟩
    · rw [empty]; constructor <;> simp
    · intro i; change (∃ j : Fin u, (none : Option (Ix n)) = some ((Equiv.refl _) i)) ↔ i.val < 0;
      simp
  have inv := scan_invariant n 110 25 columnBody (Phase (k := k) lab a w S hu orig) A (by decide) st
    (fun _ T x h => ((Ag.refl 30 T).hide (by decide : 30 ≤ 110) (by decide)).phase h)
    (fun _ T x h => ((Ag.refl 30 T).hide le_rfl (by decide : 30 < 128)).phase h)
  let B := (scan 25 columnBody).exec n 110 A
  have final : Phase (k := k) lab a w S hu orig (n + 1) B := inv (by
    intro j hj T hT idx
    obtain ⟨M, o, P, pack, red, al, rank, eqn⟩ := hT
    have hT : Phase (k := k) lab a w S hu orig j T := ⟨_, _, _, pack, red, al, rank, eqn⟩
    obtain ⟨V, fr, he⟩ := lt_dispatch (v 25) (v 11) pivotStep .skip n 111 T
    change columnBody.exec n 111 T = if T 30 < T 16 then pivotStep.exec n 111 V else V at he
    change T 30 = j at idx
    change (fun U => Phase (k := k) lab a w S hu orig (j + 1) U ∧ U 30 = j) (columnBody.exec n 111
      T)
    rw [he, idx, pack.dim]
    have hidx := (fr 30 (Or.inl (by decide))).trans idx
    by_cases hh : j < u
    · rw [ite_eq_left hh]; exact pivot_correct (⟨j, hh⟩ : Fin u) (by decide) (by decide) ((fr.mono
      (by decide)).phase hT) hidx
    · rw [ite_eq_right hh]; refine ⟨(fr.mono (by decide : 30 ≤ 89)).phase ?_, hidx⟩
      refine ⟨M, o, P, pack, ?_, al, rank, eqn⟩
      rw [before_all (by omega)]; rwa [before_all (by omega : u ≤ j)] at red)
  obtain ⟨M, o, P, p, red, _, _, eqn⟩ := final
  rw [before_all (by omega)] at red
  have read := reduced_solve red (consistent.imp fun x hx => (eqn x).mpr hx)
  have sol := (eqn _).mp read
  obtain ⟨prepared, stored⟩ := output_solution p hu 110 (by decide) (by decide)
  refine ⟨prepared, extendedSolution M hu P, ?_, fun j hj => ?_⟩
  · have hh : (fun j : Fin u => extendedSolution M hu P j.val) =
        readSolution (equationsOf M hu) P := by
      funext j; simp [extendedSolution, j.isLt]
    rw [hh]; exact sol
  · change (scan 25 answerBody).exec n 110 B (region n q 3 + j) = _
    simpa only [extendedSolution, dite_eq_left hj] using stored ⟨j, hj⟩

private def BuildsRows : Prop :=
  ∀ {F : Type} [Field F] [DecidableEq F] {q n k : ℕ} (lab : F ≃ Fin q) (a : Fin n ↪ F) (_ : k ≤ n)
    (S : Finset (Fin n)) (w : Fin n → F) (R : Regs), Prepared lab k a w S R →
      let e := (S.card - k) / 2
      let u := (k + e) + e
      ∃ (M : Ix n → Ix n → F) (hu : u ≤ n),
        Packed (k := k) lab a w S M (Equiv.refl _) (fun _ : Fin u => none) (makeRows.exec n 110 R) ∧
        ∀ v : ℕ → F, Satisfies (equationsOf M hu) (fun j => v j.val) ↔ Equations a w S k e v

private theorem refines_of_built_rows (builds : BuildsRows) : RAMRefinesRows := by
  apply refines_of_row_solver
  intro F _ _ q n k lab a hk S w R p
  dsimp only
  intro hex
  obtain ⟨M, hu, pack, he⟩ := builds lab a hk S w R p
  obtain ⟨x, hx⟩ := hex
  obtain ⟨pu, v, hv, hs⟩ := solve_packed hu pack ⟨_, (he x).mpr hx⟩
  exact ⟨pu, v, (he v).mp hv, hs⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset
private def bwMatrix {F : Type*} [Field F] {n : ℕ} (a w : Fin n → F) (S : Finset (Fin n)) (k e : ℕ)
    (i j : Ix n) : F :=
  if hi : i.val < n then
    let r : Fin n := ⟨i.val, hi⟩
    if r ∈ S then
      if j.val < k + e then a r ^ j.val else if j.val < k + e + e then - (w r * a r ^ (j.val -
        (k + e)))
      else if j.val = k + e + e then w r * a r ^ e else 0
    else 0
  else 0

private theorem bwMatrix_spec {F : Type*} [Field F] {n k e : ℕ} (hu : k + e + e ≤ n) (a w : Fin n →
    F)
    (S : Finset (Fin n)) (v : ℕ → F) : Satisfies (equationsOf (bwMatrix a w S k e) hu) (fun j => v
      j.val) ↔ Equations a w S k e v := by
  rw [← keyRows_iff]
  let mat := equationsOf (bwMatrix a w S k e) hu
  have inRange (i : Ix n) (hi : i.val < n) : mat i = augmentedRows a w S k e ⟨i.val, hi⟩ := by
    apply Prod.ext
    · funext j
      by_cases hm : (⟨i.val, hi⟩ : Fin n) ∈ S
      · simp only [mat, equationsOf, bwMatrix, dite_eq_left hi, ite_eq_left hm, augmentedRows,
        keyRow]
        split_ifs <;> first | rfl | omega
      · simp [mat, equationsOf, bwMatrix, hi, hm, augmentedRows]
    · by_cases hm : (⟨i.val, hi⟩ : Fin n) ∈ S <;>
        simp [mat, equationsOf, bwMatrix, hi, hm, augmentedRows, keyRow, show ¬ k + e + e < k +
          e by omega]
  have pad (i : Ix n) (hi : ¬ i.val < n) : mat i = 0 := by ext j <;> simp [mat, equationsOf,
    bwMatrix, hi]
  constructor
  · intro h i
    have hs := h (⟨i.val, by omega⟩ : Ix n)
    change ∑ j, (mat _).1 j * v j.val = (mat _).2 at hs
    rwa [inRange _ i.isLt] at hs
  · intro h i
    change ∑ j, (mat i).1 j * v j.val = (mat i).2
    by_cases hi : i.val < n
    · rw [inRange i hi]; exact h _
    · simp [pad i hi]

private def qBody := ifLt (v 19) (v 12) (seqs [putAt (v 18) (v 19) (v 21), fieldOp 3 21 (v 21)
    (v 20)]) .skip
private def eBody := ifLt (v 19) (v 10) (seqs [addR 22 (v 12) (v 19), fieldOp 0 23 (v 21),
  putAt (v 18) (v 22) (v 23), fieldOp 3 21 (v 21) (v 20)]) .skip
private def blankBody := putAt (v 18) (v 19) (v 0)

-- The zeroing pass uses the field's zero label rather than the natural number zero.
private theorem blank_row (n c : ℕ) (R : Regs) (hc : 110 ≤ c) (hc' : c < 128) (hp : 128 ≤ R 23) :
    Ag 24 ((scan 19 blankBody).exec n c R) (patch R (R 23) (n + 1) (fun _ => R 5)) := by
  let f := fun _ : ℕ => R 5
  let B := fun t => patch R (R 23) t f
  have inv := scan_invariant n c 19 blankBody (fun t T => Ag 24 T (B t)) R hc
    (by simpa [B, patch_zero] using Ag.refl 24 R) (fun _ T _ h => h.hide (by omega) hc') (fun _ T _
      h => h.hide (by decide) (by decide))
  exact inv (by
    intro j hj T h idx
    have low (i : ℕ) (hi : i < 24) : T i = R i := (h i (Or.inl hi)).trans (patch_out _ _ _ _ _
      (Or.inl (by omega)))
    have hw := put_obs (n := n) (c := c + 1) (Ag.refl 89 T) (by decide) (a := v 18) (b := v 19)
      (x := v 0)
      (simple_var _ (by decide)) (simple_var _ (by decide)) (simple_var _ (by decide))
      (by change 128 ≤ T 23 + T 24; rw [low _ (by decide)]; omega)
    change Ag 89 (blankBody.exec n (c + 1) T) (put T (T 23 + T 24) (T 5)) at hw
    change T 24 = j at idx
    rw [low 23 (by decide), idx, low 5 (by decide)] at hw
    constructor
    · change Ag _ _ (patch R (R 23) (j + 1) f)
      rw [patch_succ]
      exact (hw.mono (by decide)).trans (h.write _ _)
    · exact (hw 24 (Or.inl (by decide))).trans ((Function.update_of_ne (by omega) _ T).trans idx))

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def qOps : List Prim := [.write (v 18) (v 19) (v 21), .field 3 21 (v 21) (v 20)]
private def eOps : List Prim := [.add 22 (v 12) (v 19), .field 0 23 (v 21) (lit 0),
  .write (v 18) (v 22) (v 23), .field 3 21 (v 21) (v 20)]
private def seriesOps (neg : Bool) := if neg then eOps else qOps
private def signedVal {F : Type*} [Neg F] (neg : Bool) (x : F) := if neg then - x else x
private def seriesBody (neg : Bool) := if neg then eBody else qBody

private theorem series_cell {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hp : heapStart n q + 128 ≤ R 23) (neg : Bool) (x y : F)
    (hx : R 25 = (lab x).val) (hy : R 26 = (lab y).val) (c : ℕ) :
    let dst := R 23 + ((if neg then R 17 else 0) + R 24)
    Ag 27 ((block (seriesOps neg)).exec n c R) (put (put R dst (lab (signedVal neg y)).val) 26 (lab
      (y * x)).val) := by
  have hb : 128 ≤ R 3 := by rw [p.baseWord]; simp [heapStart]
  have mul {T : Regs} (tp : Prepared lab k a w S T) (ty : T 26 = (lab y).val) (tx : T 25 =
    (lab x).val) :
      (Prim.field 3 21 (v 21) (v 20)).next T = put T 26 (lab (y * x)).val := by
    apply congrArg (put T 26); change fieldCell T 3 (T 26) (T 25) = _; rw [ty, tx]
    exact image_field tp.toInputImage tp.h7 3 y x
  cases neg with
  | false =>
    let d := R 23 + R 24; let T := put R d (lab y).val
    have hd : heapStart n q + 128 ≤ d := by dsimp [d]; omega
    have g : (Prim.write (v 18) (v 19) (v 21)).next R = T := congrArg (put R d) hy
    have low (i : ℕ) (hi : i < 128) : T i = R i := Function.update_of_ne (by omega) ..
    have g' := mul (prepared_data p hd (lab y).val) ((low _ (by decide)).trans hy) ((low _
      (by decide)).trans hx)
    have ok : AllValid R qOps := by
      change (_ ∧ _ ∧ _ ∧ 128 ≤ d) ∧ AllValid ((Prim.write (v 18) (v 19) (v 21)).next R) _; rw [g]
      exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _
        (by decide), by omega⟩,
        ⟨simple_var _ (by decide), simple_var _ (by decide), (low 3 (by decide)) ▸ hb⟩, trivial⟩
    have hg := block_sound qOps n c (Ag.refl 89 R) ok
    have eq : qOps.foldl Prim.next R = put T 26 (lab (y * x)).val := by
      simp only [qOps, List.foldl_cons, List.foldl_nil, g]; exact g'
    rw [eq] at hg
    simp only [seriesOps, Bool.false_eq_true, ↓reduceIte, signedVal, Nat.zero_add]
    exact hg.mono (by decide)
  | true =>
    let j := R 17 + R 24; let d := R 23 + j
    let A := put R 27 j; let B := put A 28 (lab (-y)).val; let T := put B d (lab (-y)).val
    have hd : heapStart n q + 128 ≤ d := by dsimp [d]; omega
    have fB : Ag 27 B R := ((Ag.refl 27 R).hide le_rfl (by decide : 27 < 128)).hide (by decide)
      (by decide)
    have low (i : ℕ) (hi : i < 27) : T i = R i := (Function.update_of_ne (by omega) _ B).trans
      (fB i (Or.inl hi))
    have tp : Prepared lab k a w S T := prepared_data ((fB.mono (by decide)).prepared p) hd _
    have g1 : (Prim.add 22 (v 12) (v 19)).next R = A := rfl
    have g2 : (Prim.field 0 23 (v 21) (lit 0)).next A = B := by
      apply congrArg (put A 28); change fieldCell A 0 (R 26) 0 = _
      rw [hy, field_hidden (by decide : 8 ≤ 27) (by decide) _ hb]
      simpa [fieldCell, addressInRow, opValue] using image_field p.toInputImage p.h7 0 y (0:F)
    have g3 : (Prim.write (v 18) (v 22) (v 23)).next B = T := rfl
    have g4 := mul tp ((low _ (by decide)).trans hy) ((low _ (by decide)).trans hx)
    have ok : AllValid R eOps := by
      change (_ ∧ _) ∧ AllValid ((Prim.add 22 (v 12) (v 19)).next R) _; rw [g1]
      refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide)⟩, ?_⟩
      change (_ ∧ _ ∧ 128 ≤ A 3) ∧ AllValid ((Prim.field 0 23 (v 21) (lit 0)).next A) _; rw [g2]
      refine ⟨⟨simple_var _ (by decide), trivial, hb⟩, ?_⟩
      change (_ ∧ _ ∧ _ ∧ 128 ≤ d) ∧ AllValid ((Prim.write (v 18) (v 22) (v 23)).next B) _; rw [g3]
      exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _
        (by decide), by omega⟩,
        ⟨simple_var _ (by decide), simple_var _ (by decide), (low 3 (by decide)) ▸ hb⟩, trivial⟩
    have hg := block_sound eOps n c (Ag.refl 89 R) ok
    have eq : eOps.foldl Prim.next R = put T 26 (lab (y * x)).val := by simp only [eOps,
      List.foldl_cons, List.foldl_nil, g1, g2, g3, g4]
    rw [eq] at hg
    exact (hg.mono (by decide : 27 ≤ 89)).trans ((fB.write d _).write 26 _)

private theorem series_loop {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hp : heapStart n q + 128 ≤ R 23) (neg : Bool) (x y : F)
    (hx : R 25 = (lab x).val) (hy : R 26 = (lab y).val) (lim off : ℕ)
    (limit : (if neg then R 15 else R 17) = lim) (offset : (if neg then R 17 else 0) = off)
      (hl : lim ≤ n + 1)
    (c : ℕ) (hc : 110 ≤ c) (hc' : c < 128) :
    let T := (scan 19 (seriesBody neg)).exec n c R
    Ag 24 T (patch R (R 23 + off) lim (fun j => (lab (signedVal neg (y * x ^ j))).val)) ∧
      T 25 = R 25 ∧ T 26 = (lab (y * x ^ lim)).val := by
  let f := fun j : ℕ => (lab (signedVal neg (y * x ^ j))).val
  let B := fun j => patch R (R 23 + off) (min j lim) f
  let I := fun j (T : Regs) => Ag 24 T (B j) ∧ T 25 = R 25 ∧ T 26 = (lab (y * x ^ (min j lim))).val
  have start : I 0 R := ⟨by simpa [B, patch_zero] using Ag.refl 24 R, rfl, by simpa using hy⟩
  have frame {j : ℕ} {T : Regs} (h : I j T) (k z : ℕ) (ha : 24 ≤ k) (hb : k < 128) (h25 : 25 ≠ k)
    (h26 : 26 ≠ k) : I j (put T k z) :=
    ⟨h.1.hide ha hb, (Function.update_of_ne h25 ..).trans h.2.1, (Function.update_of_ne h26
      ..).trans h.2.2⟩
  have g := scan_invariant n c 19 (seriesBody neg) I R hc start (fun _ _ _ h => frame h _ _
    (by omega) hc' (by omega) (by omega))
    (fun _ _ _ h => frame h _ _ le_rfl (by decide) (by decide) (by decide)) (by
    intro j hj T h idx
    change T 24 = j at idx
    have low (s : ℕ) (hs : s < 24) : T s = R s := (h.1 s (Or.inl hs)).trans (patch_out _ _ _ _ _
      (Or.inl (by omega)))
    let b := if neg then v 10 else v 12
    have bval : valOf T b = lim := by
      cases neg <;> simpa [b, valOf, v, low _ (by decide : 15 < 24),
        low _ (by decide : 17 < 24)] using limit
    have hbody : seriesBody neg = ifLt (v 19) b (block (seriesOps neg)) .skip := by
      cases neg <;> rfl
    obtain ⟨U, fr, he⟩ := lt_dispatch (v 19) b (block (seriesOps neg)) .skip n (c + 1) T
    rw [← hbody] at he
    change (fun V => I (j + 1) V ∧ V 24 = j) ((seriesBody neg).exec n (c + 1) T)
    rw [he, bval, show valOf T (v 19) = j from idx]
    have ag : Ag 24 U (B j) := (fr.mono (by decide)).trans h.1
    have ul (s : ℕ) (hs : s < 24) : U s = R s := (fr s (Or.inl (by omega))).trans (low s hs)
    have ux := (fr 25 (Or.inl (by decide))).trans h.2.1
    have uy := (fr 26 (Or.inl (by decide))).trans h.2.2
    have uj := (fr 24 (Or.inl (by decide))).trans idx
    by_cases jl : j < lim
    · rw [ite_eq_left jl, Nat.min_eq_left jl.le] at *
      have up := (ag.mono (by decide : 19 ≤ 24)).prepared (prepared_patch p (by omega) (min j lim)
        f)
      have hh := series_cell up (by rw [ul 23 (by decide)]; exact hp) neg x (y * x ^ j) (ux.trans
        hx) uy (c + 1)
      have uoff : (if neg then U 17 else 0) = off := by rw [ul 17 (by decide), offset]
      dsimp only at hh
      rw [ul 23 (by decide), uoff, uj, ← Nat.add_assoc] at hh
      have d := R 23 + off + j
      have big : 128 ≤ R 23 + off + j := by omega
      have same (s : ℕ) (hs : s < 26) : ((block (seriesOps neg)).exec n (c + 1) U) s = U s :=
        (hh s (Or.inl (by omega))).trans ((Function.update_of_ne (by omega) ..).trans
          (Function.update_of_ne (by omega) ..))
      have dst : Ag 24 ((block (seriesOps neg)).exec n (c + 1) U) (patch R (R 23 + off)
        (j + 1) f) := by
        rw [patch_succ]
        have ag' : Ag 24 U (patch R (R 23 + off) j f) := by
          simpa only [B, Nat.min_eq_left jl.le] using ag
        exact (hh.mono (by decide : 24 ≤ 27)).trans ((ag'.write (R 23 + off + j) (f j)).hide
          (by decide : 24 ≤ 26) (by decide))
      refine ⟨⟨by simpa only [B, Nat.min_eq_left (by omega : j + 1 ≤ lim)] using dst, (same _
        (by decide)).trans ux, ?_⟩,
        (same _ (by decide)).trans uj⟩
      rw [hh 26 (Or.inl (by decide)), Nat.min_eq_left (by omega : j + 1 ≤ lim), pow_succ,
        ← mul_assoc]; rfl
    · rw [ite_eq_right jl]
      change I (j + 1) U ∧ U 24 = j
      have hm : min j lim = min (j + 1) lim := by omega
      exact ⟨⟨by simpa only [B, ← hm] using ag, ux, by simpa only [← hm] using uy⟩, uj⟩)
  simpa only [I, B, Nat.min_eq_right hl] using g

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private theorem Ag.patchRows {cut : ℕ} {R T : Regs} (h : Ag cut R T) (p len : ℕ) (f : ℕ → ℕ) :
    Ag cut (patch R p len f) (patch T p len f) := by
  intro i hi; unfold patch; split_ifs <;> first | rfl | exact h i hi
private def polyFill := seqs [scan 19 qBody, setR 21 (v 16), scan 19 eBody, putAt (v 18) (v 11)
    (v 21)]
private def activeInit := seqs [addR 15 (v 14) (lit 5), fromInput 20 (v 15), setR 21 (.dir 4)]
private def activeCase := seqs [activeInit, polyFill]
private def recOps : List Prim := [.add 15 (v 13) (v 14), .input 16 (v 15)]
private def decodeRow := ifLt (v 14) (.dir 0) (seqs [block recOps, ifLt (v 16) (.dir 2) activeCase
    .skip]) .skip
private def emitted {F : Type*} [Field F] {q : ℕ} (lab : F ≃ Fin q) (x y : F) (p L e : ℕ)
    (R : Regs) :=
  put (patch (patch R p L (fun j => (lab (x ^ j)).val)) (p + L) e (fun j => (lab (-(y * x ^
    j))).val)) (p + (L + e)) (lab (y * x ^ e)).val

private theorem poly_fill {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hk : k ≤ n) (hp : heapStart n q + 128 ≤ R 23) (x y : F)
    (hx : R 25 = (lab x).val) (hw : R 21 = (lab y).val) (h1 : R 26 = (lab 1).val) (c : ℕ) (hc : 110
      ≤ c) (hc' : c < 128) :
    Ag 24 (polyFill.exec n c R) (emitted lab x y (R 23) (k + (S.card - k) / 2) ((S.card - k) / 2)
      R) := by
  let e := (S.card - k) / 2; let L := k + e; let row := R 23
  let Q := (scan 19 qBody).exec n c R
  let A := put Q 26 (Q 21)
  let E := (scan 19 eBody).exec n c A
  let f := fun j : ℕ => (lab (x ^ j)).val
  let g := fun j : ℕ => (lab (-(y * x ^ j))).val
  have sn : S.card ≤ n := by simpa using S.card_le_univ
  have maxL : L + e ≤ n := by dsimp [L, e]; omega
  obtain ⟨hQ, qx, _⟩ := series_loop p hp false x 1 hx h1 L 0 p.h17 rfl (by omega) c hc hc'
  have q : Ag 24 Q (patch R row L f) := by simpa only [seriesBody, Bool.false_eq_true, ↓reduceIte,
    signedVal, one_mul, Nat.add_zero, Q, f, row] using hQ
  have qlow (i : ℕ) (hi : i < 24) : Q i = R i := (q i (Or.inl hi)).trans (patch_out _ _ _ _ _
    (Or.inl (by change i < R 23; omega)))
  have aObs : Ag 24 A (patch R row L f) := q.hide (by decide) (by decide)
  have pa := (aObs.mono (by decide : 19 ≤ 24)).prepared (prepared_patch p hp L f)
  have arow : A 23 = row := qlow _ (by decide)
  have a25 : A 25 = (lab x).val := qx.trans hx
  have a26 : A 26 = (lab y).val := (Function.update_self ..).trans ((qlow _ (by decide)).trans hw)
  obtain ⟨hE, _, ey⟩ := series_loop pa (arow ▸ hp) true x y a25 a26 e L pa.h15 pa.h17 (by omega) c
    hc hc'
  have eo : Ag 24 E (patch A (row + L) e g) := by simpa only [seriesBody, ↓reduceIte, signedVal,
    arow, g, E] using hE
  let B := patch (patch R row L f) (row + L) e g
  have eObs : Ag 24 E B := eo.trans (aObs.patchRows _ _ _)
  have elow (i : ℕ) (hi : i < 24) : E i = R i := (eObs i (Or.inl hi)).trans
    ((patch_out _ _ _ _ _ (Or.inl (by dsimp [row]; omega))).trans (patch_out _ _ _ _ _ (Or.inl
      (by dsimp [row]; omega))))
  have ws := put_obs (n := n) (c := c) (Ag.refl 89 E) (by decide) (a := v 18) (b := v 11)
    (x := v 21)
    (simple_var _ (by decide)) (simple_var _ (by decide)) (simple_var _ (by decide))
    (by change 128 ≤ E 23 + E 16; rw [elow 23 (by decide)]; omega)
  change Ag 89 _ (put E (E 23 + E 16) (E 26)) at ws
  rw [elow 23 (by decide), (elow 16 (by decide)).trans p.h16, show E 26 = (lab (y * x ^ e)).val
    from ey] at ws
  exact (ws.mono (by decide : 24 ≤ 89)).trans (eObs.write _ _)

private theorem active_values {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hk : k ≤ n) (hp : heapStart n q + 128 ≤ R 23) (i : Fin
      n) (hi : R 19 = i.val)
    (hw : R 21 = (lab (w i)).val) (c : ℕ) (hc : 110 ≤ c) (hc' : c < 128) :
    let Z := activeCase.exec n c R
    Ag 20 Z (emitted lab (a i) (w i) (R 23) (k + (S.card - k) / 2) ((S.card - k) / 2) R) ∧ Z 23 = R
      23 := by
  let ops : List Prim := [.add 15 (v 14) (lit 5), .input 20 (v 15), .set 21 (.dir 4)]
  let A := put R 20 (5 + i.val); let B := put A 25 (lab (a i)).val; let C := put B 26 (lab 1).val
  let X := activeInit.exec n c R
  have hb : 128 ≤ R 3 := by rw [p.baseWord]; simp [heapStart]
  have q1 : (Prim.add 15 (v 14) (lit 5)).next R = A := by change put R 20 (R 19 + 5) = _; rw [hi,
    Nat.add_comm]
  have q2 : (Prim.input 20 (v 15)).next A = B := by
    apply congrArg (put A 25); change bank A (5 + i.val) = _
    rw [((Ag.refl 8 R).hide (by decide : 8 ≤ 20) (by decide)).bank_eq (by decide) hb]
    exact (p.input _ (by unfold heapStart; omega)).trans (read_initial ((input_cells lab k a w
      S).2.2.2.2.2.1 i))
  have q3 : (Prim.set 21 (.dir 4)).next B = C := congrArg (put B 26) p.unitWord
  have ok : AllValid R ops := by
    change (_ ∧ _) ∧ AllValid ((Prim.add 15 (v 14) (lit 5)).next R) _; rw [q1]
    exact ⟨⟨simple_var _ (by decide), trivial⟩, ⟨simple_var _ (by decide), hb⟩,
      (by change 4 < 89; decide), trivial⟩
  have hX := block_sound ops n c (Ag.refl 89 R) ok
  change Ag 89 X (ops.foldl Prim.next R) at hX
  simp only [ops, List.foldl_cons, List.foldl_nil, q1, q2, q3] at hX
  have f20 : Ag 20 X R := (hX.mono (by decide : 20 ≤ 89)).trans ((((Ag.refl 20 R).hide le_rfl
    (by decide : 20 < 128)).hide (by decide : 20 ≤ 25) (by decide)).hide (by decide : 20 ≤ 26)
    (by decide))
  have row : X 23 = R 23 := (hX 23 (Or.inl (by decide))).trans rfl
  let Z := polyFill.exec n c X
  have g := poly_fill ((f20.mono (by decide)).prepared p) hk (row ▸ hp) (a i) (w i) ((hX 25 (Or.inl
    (by decide))).trans rfl)
    ((hX 21 (Or.inl (by decide))).trans hw) ((hX 26 (Or.inl (by decide))).trans rfl) c hc hc'
  rw [row] at g
  refine ⟨(g.mono (by decide : 20 ≤ 24)).trans (((f20.patchRows _ _ _).patchRows _ _ _).write _ _),
    ?_⟩
  refine (g 23 (Or.inl (by decide))).trans (?_ : _ = R 23)
  unfold emitted
  rw [put, Function.update_of_ne (by omega), patch_out _ _ _ _ _ (Or.inl (by omega)), patch_out _ _
    _ _ _ (Or.inl (by omega)), row]

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def keyValue {F : Type*} [Field F] (x y : F) (L e j : ℕ) :=
  if j < L then x ^ j else if j < L + e then - (y * x ^ (j - L)) else if j = L + e then y * x ^ e
    else 0
private theorem emitted_patch {F : Type*} [Field F] {q : ℕ} (lab : F ≃ Fin q) (x y : F) (R : Regs)
    (p L e n : ℕ)
    (hu : L + e ≤ n) (blank : ∀ j < n + 1, R (p + j) = (lab 0).val) :
    emitted lab x y p L e R = patch R p (n + 1) (fun j => (lab (keyValue x y L e j)).val) := by
  funext i
  by_cases inside : p ≤ i ∧ i < p + (n + 1)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le inside.1
    have hj : j < n + 1 := by omega
    rw [patch_in _ _ _ _ _ hj]; unfold emitted keyValue
    by_cases rhs : j = L + e
    · subst j; simp [put, show ¬L + e < L by omega]
    · rw [put, Function.update_of_ne (show p + j ≠ p + (L + e) by omega)]
      by_cases left : j < L
      · rw [ite_eq_left left, patch_out _ _ _ _ _ (Or.inl (by omega)), patch_in _ _ _ _ _ left]
      · rw [ite_eq_right left]
        by_cases right : j < L + e
        · rw [ite_eq_left right, show p + j = p + L + (j - L) by omega, patch_in _ _ _ _ _
          (by omega)]
        · rw [ite_eq_right right, ite_eq_right rhs, patch_out _ _ _ _ _ (Or.inr (by omega)),
          patch_out _ _ _ _ _ (Or.inr (by omega)), blank j hj]
  · rw [patch_out _ _ _ _ _ (by omega), emitted, put, Function.update_of_ne (by omega),
      patch_out _ _ _ _ _ (by omega), patch_out _ _ _ _ _ (by omega)]

private theorem decoded_row {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hk : k ≤ n) (c : ℕ) (hc : 110 ≤ c) (hc' : c < 128)
      (i : Ix n)
    (idx : R 19 = i.val) (hp : heapStart n q + 128 ≤ R 23) (blank : ∀ j < n + 1, R (R 23 + j) =
      (lab 0).val) :
    let Z := decodeRow.exec n c R
    let e := (S.card - k) / 2
    (∀ j < 20, Z j = R j) ∧ Z 23 = R 23 ∧
      (∀ j : Ix n, Z (R 23 + j.val) = (lab (bwMatrix a w S k e i j)).val) ∧
      ∀ j, 128 ≤ j → (j < R 23 ∨ R 23 + (n + 1) ≤ j) → Z j = R j := by
  let e := (S.card - k) / 2; let L := k + e
  have sn : S.card ≤ n := by simpa using S.card_le_univ
  have hu : L + e ≤ n := by dsimp [L, e]; omega
  let recv := seqs [block recOps, ifLt (v 16) (.dir 2) activeCase .skip]
  obtain ⟨T, ft, he⟩ := lt_dispatch (v 14) (.dir 0) recv .skip n c R
  change decodeRow.exec n c R = if R 19 < R 0 then recv.exec n c T else T at he
  rw [idx, p.lengthWord] at he
  let Goal := fun Z : Regs => (∀ j < 20, Z j = R j) ∧ Z 23 = R 23 ∧ (∀ j : Ix n, Z (R 23 + j.val) =
    (lab (bwMatrix a w S k e i j)).val) ∧
    ∀ j, 128 ≤ j → (j < R 23 ∨ R 23 + (n + 1) ≤ j) → Z j = R j
  have skip {Z : Regs} (f : Ag 20 Z R) (z : Z 23 = R 23) (h : ∀ j : Ix n, bwMatrix a w S k e i j =
    0) : Goal Z :=
    ⟨fun j hj => f _ (Or.inl hj), z, fun j => (f _ (Or.inr (by omega))).trans ((blank _
      j.isLt).trans (congrArg (fun x => (lab x).val) (h j).symm)), fun j hi _ => f j (Or.inr hi)⟩
  change Goal (decodeRow.exec n c R); rw [he]
  by_cases hi : i.val < n
  · rw [ite_eq_left hi]
    let l : Fin n := ⟨i.val, hi⟩
    let pos := 5 + n + i.val; let word := if l ∈ S then (lab (w l)).val else q
    let A := put R 20 pos; let B := put A 21 word
    let X := (block recOps).exec n c T
    have hpos : pos < heapStart n q := by dsimp [pos, heapStart]; omega
    have bw : bank R pos = word := (p.input _ hpos).trans (read_initial ((input_cells lab k a w
      S).2.2.2.2.2.2.1 l))
    have g1 : (Prim.add 15 (v 13) (v 14)).next R = A := by
      change put R 20 (R 18 + R 19) = _
      rw [p.h18, idx]
    have g2 : (Prim.input 16 (v 15)).next A = B := by
      apply congrArg (put A 21); change bank A pos = _
      exact (((Ag.refl 8 R).hide (by decide : 8 ≤ 20) (by decide)).bank_eq (by decide)
        (by rw [p.baseWord]; simp [heapStart]) pos).trans bw
    have valid : AllValid R recOps := by
      change (_ ∧ _) ∧ AllValid ((Prim.add 15 (v 13) (v 14)).next R) _; rw [g1]
      exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide)⟩, ⟨simple_var _
        (by decide), by change 128 ≤ R 3; rw [p.baseWord]; simp [heapStart]⟩, trivial⟩
    have hg := block_sound recOps n c ft valid
    change Ag 89 X (recOps.foldl Prim.next R) at hg
    simp only [recOps, List.foldl_cons, List.foldl_nil, g1, g2] at hg
    obtain ⟨U, fU, heU⟩ := lt_dispatch (v 16) (.dir 2) activeCase .skip n c X
    have fB := fU.trans hg
    have row : U 23 = R 23 := (fB 23 (Or.inl (by decide))).trans rfl
    have old : Ag 20 U R := (fB.mono (by decide)).trans (((Ag.refl 20 R).hide le_rfl
      (by decide)).hide (by decide : 20 ≤ 21) (by decide))
    change Goal ((ifLt (v 16) (.dir 2) activeCase .skip).exec n c X); rw [heU]
    change Goal (if X 21 < X 2 then activeCase.exec n c U else U)
    rw [(hg 21 (Or.inl (by decide))).trans (show B 21 = word from rfl), (hg 2 (Or.inl
      (by decide))).trans p.orderWord]
    by_cases hm : l ∈ S
    · have hw : word = (lab (w l)).val := by simp [word, hm]
      rw [ite_eq_left (by rw [hw]; exact (lab (w l)).isLt)]
      obtain ⟨out, orr⟩ := active_values ((old.mono (by decide)).prepared p) hk (row ▸ hp) l
        ((old 19 (Or.inl (by decide))).trans idx)
        ((fB 21 (Or.inl (by decide))).trans hw) c hc hc'
      rw [row] at out
      have bu (j : ℕ) (hj : j < n + 1) : U (R 23 + j) = (lab 0).val := (old _ (Or.inr
        (by omega))).trans (blank j hj)
      rw [emitted_patch _ _ _ _ _ _ _ n hu bu] at out
      refine ⟨fun j hj => (out j (Or.inl hj)).trans ((patch_out _ _ _ _ _ (Or.inl
        (by omega))).trans (old j (Or.inl hj))), orr.trans row, ?_, ?_,⟩
      · intro j; rw [out _ (Or.inr (by omega)), patch_in _ _ _ _ _ j.isLt]
        simp only [L, l, bwMatrix, dite_eq_left hi, ite_eq_left (show (⟨i.val, hi⟩ : Fin n) ∈ S
          from hm), keyValue]
      · intro j hj h; exact (out j (Or.inr hj)).trans ((patch_out _ _ _ _ _ h).trans (old j
        (Or.inr hj)))
    · rw [ite_eq_right (by simp [word, hm])]
      exact skip old row (fun j => by simp only [bwMatrix, dite_eq_left hi, ite_eq_right (show
        (⟨i.val, hi⟩ : Fin n) ∉ S from hm)])
  · rw [ite_eq_right hi]
    exact skip (ft.mono (by decide)) (ft 23 (Or.inl (by decide)))
      (fun j => by simp only [bwMatrix, dite_eq_right hi])

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private def pairOps : List Prim := [.write (v 4) (v 14) (v 18), .write (v 5) (v 14) (lit 0)]
private def rowBody := seqs [block pairOps, scan 19 blankBody, decodeRow, addR 18 (v 18) (v 8)]
private def pointers (R : Regs) (n q : ℕ) (i : Ix n) := put (put R (region n q 1 + i.val) (rowAddr
    n q i)) (region n q 2 + i.val) 0
private theorem patch_again (R : Regs) (p m : ℕ) (f g : ℕ → ℕ) : patch (patch R p m f) p m g =
    patch R p m g := by
  funext j; unfold patch; split_ifs <;> rfl

private theorem build_one_row {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n → F}
    {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hk : k ≤ n) (c : ℕ) (hc : 110 ≤ c) (hc' : c < 128)
      (i : Ix n)
    (idx : R 19 = i.val) (ptr : R 23 = rowAddr n q i) : let T := rowBody.exec n c R
    let f := fun j => (lab (rowFn (bwMatrix a w S k ((S.card - k) / 2) i) j)).val
    Ag 20 T (patch (pointers R n q i) (rowAddr n q i) (n + 1) f) ∧ T 23 = rowAddr n q i +
      (n + 1) := by
  let e := (S.card - k) / 2; let pos := rowAddr n q i; let ord := region n q 1; let piv := region n
    q 2
  let P := pointers R n q i; let X := (block pairOps).exec n c R
  let Y := (scan 19 blankBody).exec n c X; let Z := decodeRow.exec n c Y
  let blank := fun _ : ℕ => (lab 0).val
  let f := fun j : ℕ => (lab (rowFn (bwMatrix a w S k e i) j)).val
  have hb : heapStart n q + 128 ≤ pos := (region_min ..).trans (row_floor ..)
  have ho : heapStart n q + 128 ≤ ord := region_min ..
  have hv : heapStart n q + 128 ≤ piv := region_min ..
  let A := put R (ord + i) pos
  have first : (Prim.write (v 4) (v 14) (v 18)).next R = A := by
    change put R (R 9 + R 19) (R 23) = _
    rw [p.h9, idx, ptr]
  have alow (j : ℕ) (hj : j < 128) : A j = R j := Function.update_of_ne (by omega) ..
  have second : (Prim.write (v 5) (v 14) (lit 0)).next A = P := by
    change put A (A 10 + A 19) 0 = _; rw [alow _ (by decide), alow _ (by decide), p.h10, idx]; rfl
  have ok : AllValid R pairOps := by
    change (_ ∧ _ ∧ _ ∧ 128 ≤ R 9 + R 19) ∧ AllValid ((Prim.write (v 4) (v 14) (v 18)).next R) _;
      rw [first]
    refine ⟨⟨simple_var _ (by decide), simple_var _ (by decide), simple_var _
      (by decide), by rw [p.h9]; change 128 ≤ ord + R 19; omega⟩, ?_⟩
    exact ⟨⟨simple_var _ (by decide), simple_var _ (by decide), trivial, by
      change 128 ≤ A 10 + A 19
      rw [alow _ (by decide), p.h10]; change 128 ≤ piv + A 19; omega⟩, trivial⟩
  have x := block_sound pairOps n c (Ag.refl 89 R) ok
  change Ag 89 X (pairOps.foldl Prim.next R) at x; simp only [pairOps, List.foldl_cons,
    List.foldl_nil, first, second] at x
  have plow (j : ℕ) (hj : j < 128) : P j = R j := (Function.update_of_ne (by omega) _ A).trans
    (alow _ hj)
  have xlow (j : ℕ) (hj : j < 89) : X j = R j := (x _ (Or.inl hj)).trans (plow _ (by omega))
  have xp : X 23 = pos := (xlow _ (by decide)).trans ptr
  have pp : Prepared lab k a w S P := prepared_data (prepared_data p (by omega : heapStart n q +
    128 ≤ ord + i) pos) (by omega : heapStart n q + 128 ≤ piv + i) 0
  have y := blank_row n c X hc hc' (by omega)
  change Ag 24 Y (patch X (X 23) (n + 1) (fun _ => X 5)) at y
  rw [xp, (xlow 5 (by decide)).trans p.zlabelWord] at y
  have ag : Ag 24 Y (patch P pos (n + 1) blank) := y.trans ((x.mono (by decide : 24 ≤
    89)).patchRows pos (n + 1) blank)
  have yl (j : ℕ) (hj : j < 24) : Y j = R j := (ag j (Or.inl hj)).trans ((patch_out _ _ _ _ _
    (Or.inl (by omega))).trans (plow j (by omega)))
  have yp : Y 23 = pos := (yl _ (by decide)).trans ptr
  have py := (ag.mono (by decide : 19 ≤ 24)).prepared (prepared_patch pp hb (n + 1) blank)
  obtain ⟨low, zp, values, rest⟩ := decoded_row py hk c hc hc' i ((yl _ (by decide)).trans idx)
    (yp ▸ hb)
    (fun j hj => by rw [yp, ag _ (Or.inr (by omega)), patch_in _ _ _ _ _ hj])
  have z : Ag 20 Z (patch Y pos (n + 1) f) := by
    intro j hj
    by_cases inside : pos ≤ j ∧ j < pos + (n + 1)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le inside.1
      have jj : j < n + 1 := by omega
      rw [patch_in _ _ _ _ _ jj]; simpa only [yp, f, rowFn, dite_eq_left jj] using values ⟨j, jj⟩
    · have hout : j < pos ∨ pos + (n + 1) ≤ j := by omega
      rw [patch_out _ _ _ _ _ hout]
      rcases hj with hj | hj
      · exact low j hj
      · exact rest j hj (yp ▸ hout)
  have zs := z.trans ((ag.mono (by decide : 20 ≤ 24)).patchRows pos (n + 1) f)
  rw [patch_again] at zs
  have pz : Z 23 = pos := zp.trans yp
  have len : Z 13 = n + 1 := (low 13 (by decide)).trans ((yl 13 (by decide)).trans p.h13)
  change Ag 20 (put Z 23 (Z 23 + Z 13)) _ ∧ put Z 23 (Z 23 + Z 13) 23 = _
  exact ⟨zs.hide (by decide) (by decide), (Function.update_self ..).trans (congrArg₂ (·+·) pz len)⟩

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

private theorem all_initial_rows {F : Type*} [Field F] {q n k : ℕ} {lab : F ≃ Fin q} {a w : Fin n →
    F} {S : Finset (Fin n)}
    {R : Regs} (p : Prepared lab k a w S R) (hk : k ≤ n) :
    let e := (S.card - k) / 2
    Packed (k := k) lab a w S (bwMatrix a w S k e) (Equiv.refl _) (fun _ : Fin (k + e + e) => none)
      (makeRows.exec n 110 R) := by
  let e := (S.card - k) / 2; let M := bwMatrix a w S k e
  let ord := region n q 1; let piv := region n q 2; let mat := region n q 4
  let A := put R 23 (R 12)
  let Good := fun (T : Regs) (i : Ix n) =>
    T (ord + i.val) = rowAddr n q i ∧ T (piv + i.val) = 0 ∧ ∀ j : Ix n, T (rowAddr n q i + j.val) =
      (lab (M i j)).val
  let I := fun t T => Prepared lab k a w S T ∧ T 23 = mat + t * (n + 1) ∧ ∀ i : Ix n, i.val < t →
    Good T i
  have oo : heapStart n q + 128 ≤ ord := region_min ..
  have pp : heapStart n q + 128 ≤ piv := region_min ..
  have mm : heapStart n q + 128 ≤ mat := region_min ..
  have opat : ord + (n + 1) ≤ piv := region_before (by decide : 1 < 2) ..
  have pmat : piv + (n + 1) ≤ mat := region_before (by decide : 2 < 4) ..
  have frame {t : ℕ} {T : Regs} (h : I t T) (l v : ℕ) (hlo : 19 ≤ l) (hhi : l < 128) (hne : 23 ≠
    l) : I t (put T l v) := by
    have g : Ag 19 (put T l v) T := (Ag.refl 19 T).hide hlo hhi
    refine ⟨g.prepared h.1, (Function.update_of_ne hne _ T).trans h.2.1, fun i hi => ?_⟩
    obtain ⟨o, pv, m⟩ := h.2.2 i hi
    exact ⟨(g _ (Or.inr (by omega))).trans o, (g _ (Or.inr (by omega))).trans pv,
      fun j => (g _ (Or.inr (by have h : mat ≤ rowAddr n q i := row_floor ..; omega))).trans (m j)⟩
  have initial : I 0 A := ⟨((Ag.refl 19 R).hide (by decide : 19 ≤ 23) (by decide)).prepared
    p, by change R 12 = _; simp [mat, p.h12], by simp⟩
  have h := scan_invariant n 110 14 rowBody I A (by decide) initial (fun _ _ x h => frame h 110 x
    (by decide) (by decide) (by decide))
    (fun _ _ x h => frame h 19 x le_rfl (by decide) (by decide)) (by
    intro t ht T hT idx
    let i : Ix n := ⟨t, ht⟩; let row := rowAddr n q i
    have ptr : T 23 = row := hT.2.1
    have row_floor' : mat ≤ row := row_floor ..
    let f := fun j => (lab (rowFn (M i) j)).val
    let U := pointers T n q i; let V := patch U row (n + 1) f
    obtain ⟨obs, next⟩ := build_one_row hT.1 hk 111 (by decide) (by decide) i idx ptr
    let Z := rowBody.exec n 111 T
    change Ag 20 Z V at obs
    have pu : Prepared lab k a w S U := prepared_data (prepared_data hT.1 (by omega : heapStart n q
      + 128 ≤ ord + i) (rowAddr n q i)) (by omega : heapStart n q + 128 ≤ piv + i) 0
    have pz := (obs.mono (by decide : 19 ≤ 20)).prepared (prepared_patch pu (by omega) (n + 1) f)
    have old (l : ℕ) (h1 : l ≠ ord + i.val) (h2 : l ≠ piv + i.val) : U l = T l :=
      (Function.update_of_ne h2 ..).trans (Function.update_of_ne h1 ..)
    have above (l : ℕ) (hl : 128 ≤ l) (hr : l < row) : Z l = U l := (obs l (Or.inr hl)).trans
      (patch_out _ _ _ _ _ (Or.inl hr))
    have newOrd : Z (ord + i.val) = row := (above _ (by omega) (by have := i.isLt; omega)).trans
      ((Function.update_of_ne (by omega : ord + i.val ≠ piv + i.val) ..).trans
        (Function.update_self ..))
    have newPiv : Z (piv + i.val) = 0 := (above _ (by omega) (by have := i.isLt; omega)).trans
      (Function.update_self ..)
    refine ⟨⟨pz, ?_, fun s hs => ?_⟩, (obs 19 (Or.inl (by decide))).trans ((patch_out _ _ _ _ _
      (Or.inl (by omega))).trans ((old 19 (by omega) (by omega)).trans idx))⟩
    · change Z 23 = mat + (t + 1) * (n + 1); rw [Nat.succ_mul, ← Nat.add_assoc]; exact next
    · by_cases he : s = i
      · subst s; refine ⟨newOrd, newPiv, fun j => ?_⟩
        change Z (row + j.val) = _
        rw [obs _ (Or.inr (by omega)), show V (row + j.val) = f j.val from patch_in _ _ _ _ _
          j.isLt]
        simp only [f, rowFn, dite_eq_left j.isLt]
      · have hlt : s.val < i.val := by
          have hne : s.val ≠ t := fun heq => he (Fin.ext heq)
          change s.val < t; omega
        obtain ⟨os, ps, ms⟩ := hT.2.2 s hlt
        have hr : rowAddr n q s + (n + 1) ≤ row := row_disjoint hlt
        have sf : mat ≤ rowAddr n q s := row_floor ..
        refine ⟨(above _ (by omega) (by omega)).trans
          ((old _ (by omega) (by have := s.isLt; omega)).trans os),
          (above _ (by omega) (by have := s.isLt; omega)).trans
            ((old _ (by have := i.isLt; omega) (by omega)).trans ps), fun j => ?_⟩
        exact (above _ (by omega) (by have := j.isLt; omega)).trans
          ((old _ (by have := i.isLt; omega) (by have := i.isLt; omega)).trans (ms j)))
  let Z := (scan 14 rowBody).exec n 110 A
  refine ⟨h.1, h.1.h16, fun i j => (h.2.2 i i.isLt).2.2 j, fun j => (h.2.2 j j.isLt).1, fun j => ?_⟩
  have hz : Z (piv + j.val) = 0 := (h.2.2 j j.isLt).2.1
  change Z (piv + j.val) = liftPivot (q := q) (fun _ : Fin (k + e + e) => none) j
  rw [hz]; unfold liftPivot; split_ifs <;> rfl

private theorem builds_rows : BuildsRows := by
  intro F _ _ q n k lab a hk S w R p
  have sn : S.card ≤ n := by simpa using S.card_le_univ
  have hu : k + (S.card - k) / 2 + (S.card - k) / 2 ≤ n := by omega
  exact ⟨_, hu, all_initial_rows p hk, fun v => bwMatrix_spec hu a w S v⟩

private theorem verified_decoder_refinement : RAMRefinesRows := refines_of_built_rows builds_rows

end Cslib.CodingTheory.ReedSolomon

namespace Cslib.CodingTheory.ReedSolomon

open Finset Polynomial

/-- **Cubic-time correction of Reed–Solomon errors and erasures.** A length-$n$, dimension-$k$
Reed–Solomon code over a finite field admits a decoder running in $O(n^3)$ time with unit-cost
field arithmetic. On distinct evaluation points and any received word with $s$ marked erasures,
it recovers the coefficients of every message polynomial of degree less than $k$ having $e$
disagreements outside the erasures whenever $2e+s<n-k+1$. This includes pure errors and pure
erasures. The time bound is uniform in the word, points and field: a fixed random-access program
uses labels for field symbols, a separate erasure label, and constant-time field-operation tables.
The tables represent the given field, not a precomputed decoding table.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), draft dated August 26, 2025, §14.2, Theorems 14.2.1–14.2.2, p. 292; the uniform random-access-machine formulation with field-operation tables is this statement's. -/
public theorem cubicTimeErrorsErasures :
    ∃ (program : List RAMInstr) (C : ℕ), ∀ {F : Type} [Field F] [DecidableEq F] {q n k : ℕ},
      ∀ (label : F ≃ Fin q) (a : Fin n ↪ F), k ≤ n → ∀ (S : Finset (Fin n)) (w : Fin n → F),
        let out := ramExecN program (C * (n + 1) ^ 3) (ramInit (decoderInput label k a S w))
        program.length ≤ out.pc ∧ ∀ p : F[X], p.degree < k →
          2 * (S.filter fun i ↦ w i ≠ encode a p i).card + (n - S.card) < n - k + 1 →
            ∀ j : Fin k, out.regs j = (label (p.coeff j)).val := by
  have refines : RAMRefinesRows := @verified_decoder_refinement
  refine ⟨decoder, timeFactor, ?_⟩
  intro F _ _ q n k label a hk S w
  refine ⟨decoder_halts_input label k a w S, ?_⟩
  intro p hp h j
  obtain ⟨v, hv, hout⟩ := refines label a hk S w (correctable_rows hk hp h).1
  simpa only [output_of_any_solution hk hp h v hv j] using hout j

end Cslib.CodingTheory.ReedSolomon
