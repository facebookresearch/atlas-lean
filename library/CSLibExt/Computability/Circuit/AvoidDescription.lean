/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CSLibExt.Computability.Circuit.AvoidInstance
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.List.OfFn

/-!
# Descriptions of range avoidance instances and their answers

An instance of range avoidance is a circuit together with its numbers of inputs and outputs
(`Cslib.RangeAvoidanceWanted.AvoidInstance`). This module defines the answers to an instance, and
descriptions of De Morgan circuits by lists of binary numerals.

## Main definitions

* `Cslib.RangeAvoidanceWanted.ValidAnswer`: a bitstring with one bit for each output of the
  circuit that is not the output of the circuit on any input.
* `Cslib.KortenHardTruthTableWanted.CircuitDescription`: the type of descriptions, which list the
  numbers of inputs and outputs, the gates in order and the output wires.
* `Cslib.KortenHardTruthTableWanted.wireOf`, `lineOf`, `programOfReversed`: the wire, the gate and
  the program that the numbers in a description stand for, if any.
* `Cslib.KortenHardTruthTableWanted.ofDescription`: the instance that a description describes, or
  `none` if the description is not well formed.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits

/-- An answer is an `m`-bit string outside the image of the circuit. Coordinates are listed
in increasing order by `List.ofFn`. -/
def ValidAnswer {σ : Signature.{0}} (ι : Interpretation σ Bool)
    (I : AvoidInstance σ) (y : List Bool) : Prop :=
  y.length = I.m ∧ ∀ x : Fin I.n → Bool, List.ofFn (I.circuit.eval ι x) ≠ y

end Cslib.RangeAvoidanceWanted

namespace Cslib.KortenHardTruthTableWanted

open Cslib.Circuits Cslib.RangeAvoidanceWanted Cslib.Complexity.Classes

/-- The wire with index `k` of a program with `n` inputs and `g` gates: input `k` when
`k < n`, gate `k - n` when `n ≤ k < n + g`, and no wire otherwise. -/
def wireOf (n g k : ℕ) : Option (Wire n g) :=
  if hk : k < n then some (.input ⟨k, hk⟩)
  else if hg : k - n < g then some (.gate ⟨k - n, hg⟩)
  else none

/-- The De Morgan gate described by an operation code and two wire indices, in a program
with `n` inputs whose earlier gates number `g`. The codes `0` and `1` are the constants
`false` and `true`, `2` is negation of the first wire, and `3` and `4` are conjunction and
disjunction of the two wires; unused wire indices are ignored, and other codes or wire
indices out of range describe no gate. -/
def lineOf (n g : ℕ) (op a b : ℕ) : Option (Line Boolean.signature n g) :=
  match op with
  | 0 => some ⟨.const false, Fin.elim0⟩
  | 1 => some ⟨.const true, Fin.elim0⟩
  | 2 => (wireOf n g a).map fun w => ⟨.not, fun _ => w⟩
  | 3 => (wireOf n g a).bind fun wa => (wireOf n g b).map fun wb => ⟨.and, ![wa, wb]⟩
  | 4 => (wireOf n g a).bind fun wa => (wireOf n g b).map fun wb => ⟨.or, ![wa, wb]⟩
  | _ => none

/-- The program whose gates, listed from the last to the first, have the given operation
codes and wire indices, when every gate is well formed. -/
def programOfReversed (n : ℕ) :
    (gates : List (ℕ × ℕ × ℕ)) → Option (Program Boolean.signature n gates.length)
  | [] => some .empty
  | (op, a, b) :: rest =>
      (programOfReversed n rest).bind fun p =>
        (lineOf n rest.length op a b).map fun line => .gate p line

/-- **Gate-list descriptions of circuits.** A description lists, as binary numerals with the
least significant digit first (read by `qNumOf`), the number of inputs `n` and outputs `m`,
then the gates in order, each as an operation code and two wire indices (`lineOf`), then the
output wires. Wire `k` is input `k` when `k < n` and gate `k - n` otherwise. -/
abbrev CircuitDescription :=
  (List Bool × List Bool) × List (List Bool × List Bool × List Bool) × List (List Bool)

/-- The Avoid instance a gate-list description describes, if the description is well formed:
every gate has an operation code at most `4` and reads only inputs and earlier gates, every
output wire is an input or a gate, and there are exactly `m` output wires. Otherwise there is
no instance. -/
def ofDescription (d : CircuitDescription) : Option (AvoidInstance Boolean.signature) :=
  let n := qNumOf d.1.1
  let m := qNumOf d.1.2
  let gates := (d.2.1.map fun r => (qNumOf r.1, qNumOf r.2.1, qNumOf r.2.2)).reverse
  (programOfReversed n gates).bind fun p =>
    (d.2.2.mapM fun w => wireOf n gates.length (qNumOf w)).bind fun outs =>
      if h : outs.length = m then
        some ⟨n, m, ⟨p, fun j => outs[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)⟩⟩
      else none

end Cslib.KortenHardTruthTableWanted
