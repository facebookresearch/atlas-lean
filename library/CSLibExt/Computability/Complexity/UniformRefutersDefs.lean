/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import Cslib.Computability.Circuit.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Bits

/-! Co-nondeterministic circuits in the De Morgan basis, their encoding, and the rounded
subexponential time bound used to state that uniform circuit refuters give subexponential
algorithms for NP. -/

@[expose] public section

set_option autoImplicit false

namespace Cslib.UniformRefutersWanted

open Cslib.Circuits
open MetaMathlibExt.BitstringEncoding

/-- The De Morgan basis: unary NOT and binary AND and OR. -/
inductive Gate where
  | not
  | and
  | or

/-- The arities of the De Morgan basis. -/
def signature : Signature where
  Op := Gate
  Arity
    | .not => 1
    | .and => 2
    | .or => 2

/-- Boolean evaluation of the De Morgan gates. -/
def interpretation : Interpretation signature Bool
  | .not, f => !(f ⟨0, by decide⟩)
  | .and, f => f ⟨0, by decide⟩ && f ⟨1, by decide⟩
  | .or, f => f ⟨0, by decide⟩ || f ⟨1, by decide⟩

/-- A single-output circuit with ordinary inputs followed by universally quantified inputs. -/
structure CoCircuit (n : ℕ) where
  witnesses : ℕ
  circuit : Circuit signature (n + witnesses) 1

/-- Circuit size counts all nodes, including ordinary and witness inputs. -/
def CoCircuit.size {n : ℕ} (D : CoCircuit n) : ℕ :=
  n + D.witnesses + D.circuit.size

open Classical in
/-- A co-nondeterministic circuit accepts precisely when every witness assignment accepts. -/
noncomputable def CoCircuit.eval {n : ℕ} (D : CoCircuit n) (w : List Bool) : Bool :=
  decide (∀ z : Fin D.witnesses → Bool,
    D.circuit.eval interpretation
      (fun i => if h : i.val < n then w.getD i.val false
        else z ⟨i.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩) 0 = true)

/-- A wire is encoded by an input/gate tag and a delimited binary index. -/
def encodeWire {inputs gates : ℕ} : Wire inputs gates → List Bool
  | .input i => false :: delimit i.val.bits
  | .gate i => true :: delimit i.val.bits

/-- A gate is encoded by its two-bit operation tag followed by its argument wires. -/
def encodeLine {inputs gates : ℕ} (line : Line signature inputs gates) : List Bool :=
  (match line.op with
    | .not => [false, false]
    | .and => [false, true]
    | .or => [true, false]) ++
      ((List.ofFn line.wires).map encodeWire).flatten

/-- Encoding of `(1ⁿ,D)`: unary input length, delimited binary witness and gate counts,
the topologically ordered gates with tagged wires, and the output wire. -/
def CoCircuit.encode {n : ℕ} (D : CoCircuit n) : List Bool :=
  List.replicate n true ++ [false] ++ delimit D.witnesses.bits ++
    delimit D.circuit.size.bits ++
    D.circuit.program.foldl (fun acc line => acc ++ encodeLine line) [] ++
    encodeWire (D.circuit.outputs 0)

/-- The natural-valued time bound obtained by rounding `2^(n^ε)` upward. -/
noncomputable def subexponentialTime (ε : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ ((n : ℝ) ^ ε))

end Cslib.UniformRefutersWanted
