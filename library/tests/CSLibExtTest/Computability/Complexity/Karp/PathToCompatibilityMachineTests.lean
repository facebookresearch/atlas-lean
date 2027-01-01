/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.PathToCompatibilityMachine
public meta import CSLibExt.Computability.Complexity.Karp.PathToCompatibilityMachine

/-! Tests for the PATH-to-compatibility converter machine and its output layout. -/

namespace Cslib.Complexity.Karp.EmitCompat.Tests

open Turing Cslib.Complexity.SatVerifier MetaMathlibExt.BitstringEncoding

/-- Step a `TM2` program, with fuel, until the next step would halt; return the last
configuration with a label and the number of steps taken. -/
private def runF {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) : ℕ → ℕ → TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ × ℕ
  | 0, t, c => (c, t)
  | n + 1, t, c => match TM2.step M c with
    | some c' => if c'.l.isSome then runF M n (t + 1) c' else (c, t)
    | none => (c, t)

/-- The initial stacks: `x` on `X` as input bits, every other stack empty. -/
private def init (x : List Bool) : ∀ k, List (Γ k)
  | .X => x.map Sym.bit
  | _ => []

/-- Run `prog` on `x` from `start`. -/
private def go (x : List Bool) : TM2.Cfg Γ Lab Bool × ℕ :=
  runF prog 400000 0 ⟨some start, false, init x⟩

/-- The run halts at `done`, within the bound of `run`, with `convPath x` on `O`. -/
private def ok (x : List Bool) : Bool :=
  let (c, t) := go x
  c.l == some .done && t ≤ 3000 * (x.length + 1) ^ 2 && (c.stk .O : List Bool) == convPath x

-- Layout: the label block, the empty instance, the encoding of an instance.
#guard lsBlk = dbl [true, false, false]
#guard bitEncode (pathToCompatibility 0 []) = [false, false, false]
#guard bitEncode (pathToCompatibility 3 [(0, 1), (1, 2)]) =
  compatOut 3 (bitEncode [(0, 1), (1, 2)])
#guard bitEncode (pathToCompatibility 5 [(4, 2), (3, 3)]) =
  compatOut 5 (bitEncode [(4, 2), (3, 3)])
#guard convPath (Path.encodeP 1 2 3 [(0, 1), (2, 1)]) =
  bitEncode (pathToCompatibility 3 [(0, 1), (2, 1)])

-- Runs on PATH encodings: no vertices, no arcs, loops, multi-bit numbers, arcs out of range.
#guard ok (Path.encodeP 0 0 0 [])
#guard (go (Path.encodeP 0 0 0 [])).1.stk .O = [false, false, false]
#guard ok (Path.encodeP 0 0 1 [])
#guard ok (Path.encodeP 2 1 3 [(0, 1), (1, 2)])
#guard (go (Path.encodeP 2 1 3 [(0, 1), (1, 2)])).1.stk .O =
  bitEncode (pathToCompatibility 3 [(0, 1), (1, 2)])
#guard ok (Path.encodeP 0 0 2 [(1, 1)])
#guard ok (Path.encodeP 1 0 9 [(8, 5), (0, 7), (4, 4), (2, 6)])
#guard (go (Path.encodeP 1 0 9 [(8, 5), (0, 7), (4, 4), (2, 6)])).1.stk .O =
  bitEncode (pathToCompatibility 9 [(8, 5), (0, 7), (4, 4), (2, 6)])
#guard ok (Path.encodeP 0 3 2 [(0, 5)])

-- Malformed: `X` ends inside `s`, `t` or `n`, inside an arc end, or after an unpaired end.
#guard [[], [true], [false], [false, true], [false, false], [false, false, true],
    Path.encodeP 0 0 2 [] ++ [true], Path.encodeP 0 0 2 [] ++ [true, false],
    Path.encodeP 0 0 2 [(0, 1)] ++ [false]].all fun x =>
  ok x && (go x).1.stk .O == [false, false, false]

/-- Every bit string of length at most `8`. -/
private def shortInputs : List (List Bool) :=
  (List.range 9).flatMap fun n => (List.range (2 ^ n)).map fun m =>
    (List.range n).map fun j => m / 2 ^ j % 2 == 1

-- Sweep: every bit string of length at most `8`.
#guard shortInputs.length = 511
#guard shortInputs.all ok

/-- Every list of at most two arcs with both ends in `{0, 1, 2}`. -/
private def smallArcLists : List (List (ℕ × ℕ)) :=
  let ps := (List.range 3).flatMap fun a => (List.range 3).map fun b => (a, b)
  [[]] ++ ps.map (fun p => [p]) ++ ps.flatMap fun p => ps.map fun q => [p, q]

-- Sweep: graphs on up to three vertices with at most two arcs.
#guard smallArcLists.length = 91
#guard smallArcLists.all fun es => (List.range 4).all fun n => ok (Path.encodeP 1 2 n es)

end Cslib.Complexity.Karp.EmitCompat.Tests
