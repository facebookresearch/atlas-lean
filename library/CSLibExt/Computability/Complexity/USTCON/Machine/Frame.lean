/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Walk
public import CSLibExt.Computability.Complexity.USTCON.EdgeWalk
import Mathlib.Tactic

/-! # Instruction-boundary semantics for the slot walker

A register is represented by its unsigned value, not by a vertex label. The input head and
logical coin cursor are explicit. The unused bounded-numeral instruction is outside this
fragment: it returns no execution certificate, rather than a rejecting verdict.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open _root_.Turing Cslib.Complexity.FOTC.Internal

/-- **Data at an instruction boundary.** A frame consists of the unsigned values of the $R$
registers, the shifted input-head position, and the index of the first unused logical bit. -/
structure Frame (R : ℕ) (x : List Bool) where
  /-- Register contents as natural numbers. -/
  reg : Fin R → ℕ
  /-- Input-head position, with zero the left boundary. -/
  pos : Fin (x.length + 2)
  /-- Number of logical bits already consumed. -/
  used : ℕ

variable {R : ℕ} {x : List Bool} {Q : Type}

/-- **Writing one unsigned register.** Replace the designated register and leave the remaining
registers, input position and logical cursor unchanged. -/
def Frame.put (s : Frame R x) (i : Fin R) (v : ℕ) : Frame R x :=
  {s with reg := Function.update s.reg i v}

/-- **Outcome of a program fragment.** A successful continuation carries a value; early
halting carries the machine's Boolean verdict instead. A missing outer option below denotes
an unsupported instruction or an exhausted verification budget, not a verdict. -/
abbrev Exit (A : Type) := Except Bool A

/-- **Register semantics for the walker instruction set.** Increment wraps to zero on overflow,
a guess reads a complete little-endian word of the input's binary width, and comparisons branch
without changing the data. A terminal instruction returns its bit. -/
def tick (coins : ℕ → Bool) (s : Frame R x) : RegInst R Q → Option (Exit (Q × Frame R x))
  | .accept => some (.error true)
  | .reject => some (.error false)
  | .zero i q => some (.ok (q, s.put i 0))
  | .inc i q bad => if s.reg i + 1 < 2 ^ x.length.size then some (.ok (q, s.put i (s.reg i + 1)))
    else some (.ok (bad, s.put i 0))
  | .copy i j q => some (.ok (q, s.put j (s.reg i)))
  | .eq i j yes no => some (.ok (if s.reg i = s.reg j then yes else no, s))
  | .lt i j yes no => some (.ok (if s.reg i < s.reg j then yes else no, s))
  | .guess i q =>
    let m := x.length.size
    let w := binaryPort m (fun j => coins (s.used + j))
    some (.ok (q, {s.put i w.val with used := s.used + m}))
  | .inMoveLeft q => some (.ok (q, {s with pos := moveInputPos s.pos .neg}))
  | .inMoveRight q => some (.ok (q, {s with pos := moveInputPos s.pos .pos}))
  | .inBranch blank lo hi =>
    let dest := match inputTapeAt x s.pos.val with
      | none => blank
      | some false => lo
      | some true => hi
    some (.ok (dest, s))
  | .parseN .. => none

/-- **Continuation after a nonterminal block.** Propagate timeouts and halts; invoke the
continuation only on a normal exit. -/
def thenExit {A B : Type} (m : Option (Exit A)) (f : A → Option (Exit B)) : Option (Exit B) :=
  match m with
  | none => none
  | some (.error b) => some (.error b)
  | some (.ok a) => f a

/-- **Fuel-bounded while evaluation.** Each evaluation of the guard takes one unit of loop
fuel. A false guard exits normally; a true guard runs the body before testing again. -/
def whileEval {S : Type} (test : S → Option (Exit (Bool × S))) (body : S → Option (Exit S)) :
    ℕ → S → Option (Exit S)
  | 0, _ => none
  | fuel + 1, s => thenExit (test s) fun (yes, u) =>
    if yes then thenExit (body u) (whileEval test body fuel) else some (.ok u)

/-- **Local-loop evaluation of structured register code.** Each syntactic while loop receives
the same fuel on entry, independently of the fuel of any enclosing loop. A failed ordinary
operation exits through the rejecting label. -/
def Code.eval (coins : ℕ → Bool) (fuel : ℕ) : Code R → Frame R x → Option (Exit (Frame R x))
  | .atom op, s => thenExit (tick coins s (op true false)) fun (ok, u) =>
    if ok then some (.ok u) else some (.error false)
  | .seq a b, s => thenExit (a.eval coins fuel s) (b.eval coins fuel)
  | .branch test a b, s => thenExit (tick coins s (test true false)) fun (yes, u) =>
    if yes then a.eval coins fuel u else b.eval coins fuel u
  | .loop test a, s =>
    whileEval (fun u => tick coins u (test true false)) (a.eval coins fuel) fuel s

end Cslib.Complexity.USTCON.Machine
