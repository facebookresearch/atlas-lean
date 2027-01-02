/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Data.Nat.Bits

/-!
# Boolean circuits with an adjacency matrix

The circuit uses CSLib's De Morgan basis, but its vertex numbers need not give a program order.
`MatrixBooleanCircuit.eval` follows incoming wires recursively from the designated output.
`MatrixBooleanCircuit.description` lists the binary size, the labels (including the output mark)
and the row-major matrix, leaving the bit layout of each label unspecified.
-/

@[expose] public section

namespace Cslib.Circuits

/-- **Single-output Boolean circuit in adjacency-matrix form.** The $m$ numbered vertices
include exactly one input vertex for each of the $n$ input positions. A true entry in row $u$,
column $v$ sends a wire from $u$ to $v$. Inputs and Boolean constants have no predecessors,
NOT has one, and AND and OR each have two. The graph is acyclic, with no restriction on the
numbering. Any one vertex is designated as output, including when $n = 0$.

Source: [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
(8 January 2007 draft, Definitions 6.1 and 6.5)][arora2007complexity] (not read; unverified).
The basis here includes both constants. -/
structure MatrixBooleanCircuit (n : ℕ) where
  size : ℕ
  kind : Fin size → Fin n ⊕ Boolean.Op
  output : Fin size
  edge : Fin size → Fin size → Bool
  inputs : ∀ i, ∃! v, kind v = .inl i
  fanIn : ∀ v, ((List.finRange size).filter fun u => edge u v).length =
    (kind v).elim (fun _ => 0) Boolean.signature.Arity
  acyclic : WellFounded (fun u v => edge u v = true)

namespace MatrixBooleanCircuit

variable {n : ℕ} (C : MatrixBooleanCircuit n)

def label (v : Fin C.size) : (Fin n ⊕ Boolean.Op) × Bool :=
  (C.kind v, v == C.output)

-- Binary size (least significant bit first), labels in vertex order, then the matrix row by row.
def description : List Bool × List ((Fin n ⊕ Boolean.Op) × Bool) × List Bool :=
  (C.size.bits, List.ofFn C.label, (List.finRange C.size).flatMap fun u => List.ofFn (C.edge u))

-- Enumerate each column's true entries in vertex order to supply the gate's arguments.
def evalAt (x : Fin n → Bool) : Fin C.size → Bool :=
  C.acyclic.fix fun v prev =>
    match h : C.kind v with
    | .inl i => x i
    | .inr op =>
      let preds := (List.finRange C.size).filter fun u => C.edge u v
      have len : preds.length = Boolean.signature.Arity op := by
        simpa only [h, Sum.elim_inr] using C.fanIn v
      Boolean.interpretation op fun i =>
        let j := i.cast len.symm
        prev (preds.get j) (List.mem_filter.mp (preds.get_mem j)).2

def eval (x : Fin n → Bool) : Bool := C.evalAt x C.output

end MatrixBooleanCircuit

end Cslib.Circuits
