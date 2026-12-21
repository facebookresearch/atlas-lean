/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.Arithmetic.NandRippleAdder
meta import CSLibExt.Computability.Circuit.Arithmetic.NandRippleAdder

/-! # NAND addition: output order, propagation and overflow -/

open Cslib.Circuits Cslib.Circuits.NandAddition
private abbrev nandOp := fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1)

#guard List.ofFn (half.eval nandOp ![true, false]) == [false, true]
#guard List.ofFn (half.eval nandOp ![true, true]) == [true, false]
#guard List.ofFn (full.eval nandOp ![true, true, true]) == [true, true]
#guard List.ofFn (full.eval nandOp ![true, false, true]) == [true, false]

-- Read shared gate values from a forward pass rather than recomputing each use of a wire.
private abbrev B : Signature := ⟨Unit, fun _ => 2⟩
private def old {g} (a : Array Bool) (j : Fin g) := a[j.val]?.getD false
private def buffer {n g} (p : Program B n g) (x : Fin n → Bool) :=
  p.foldl (fun a l => a.push (l.eval nandOp x (old a))) (#[] : Array Bool)

private theorem buffer_ok {n g} (p : Program B n g) (x : Fin n → Bool) :
    (buffer p x).size = g ∧ old (buffer p x) = p.eval nandOp x := by
  induction p with
  | empty => exact ⟨rfl, Subsingleton.elim _ _⟩
  | @gate g p l ih =>
    obtain ⟨hs, hv⟩ := ih
    change ((buffer p x).push _).size = _ ∧ old ((buffer p x).push _) = _
    refine ⟨by rw [Array.size_push, hs], ?_⟩
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · change ((buffer p x).push (l.eval nandOp x (old (buffer p x))))[g]?.getD false = _
      simp only [Array.getElem?_push, hs, ↓reduceIte, Option.getD_some, hv, Program.eval_gate_last]
    · have ne : j.val ≠ g := Nat.ne_of_lt j.isLt
      simpa only [old, Fin.val_castSucc, Array.getElem?_push, hs, ne, ite_false,
        Program.eval_gate_castSucc] using congrFun hv j

private def run {n m} (c : Circuit B n m) (x : Fin n → Bool) :=
  Wire.elim x (old (buffer c.program x)) ∘ c.outputs
example {n m} (c : Circuit B n m) (x : Fin n → Bool) : run c x = c.eval nandOp x := by
  rw [run, (buffer_ok c.program x).2]; rfl

-- Feed the four physical input pins directly, then compare the three output pins to an integer.
private def checkTwo (a b : Nat) :=
  let out := run (ripple 1) ![a.testBit 1, a.testBit 0, b.testBit 1, b.testBit 0]
  (BitVec.ofBoolListBE (List.ofFn out)).toNat == a + b
#guard (List.range 4).all fun a => (List.range 4).all fun b => checkTwo a b
-- A carry travels across two higher positions to become a fourth output bit.
#guard List.ofFn (run (ripple 2) ![true, true, true, false, false, true]) ==
  [true, false, false, false]
#guard (ripple 0).size == 5 && (ripple 1).size == 14 && (ripple 8).size == 77

-- Part 3 can be instantiated with a full-adder budget other than the explicit nine.
example : ∃ A : Circuit ⟨Unit, fun _ => 2⟩ 10 6, A.size ≤ 50 := by
  obtain ⟨A, hA, _⟩ := exists_ripple_of_full (c := 10) full (by rw [full_spec.1]; decide)
    full_spec.2 4
  exact ⟨A, hA⟩

-- At zero width a carry output would still need a wire.
example (A : Circuit B 0 1) : False := by
  have emptyWire {g : ℕ} (p : Program B 0 g) : Wire 0 g → False := by
    induction p with
    | empty => intro w; cases w <;> exact Fin.elim0 ‹Fin 0›
    | gate p l ih => exact fun _ => ih (l.wires 0)
  exact emptyWire A.program (A.outputs 0)

#print axioms half_spec
#print axioms full_spec
#print axioms exists_ripple_of_full
#print axioms ripple_spec
