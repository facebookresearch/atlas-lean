/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import MathlibExt.Computability.Complexity
public import Cslib.Computability.Circuit.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Bits

/-! Uniform circuit refuters and subexponential deterministic time for NP. -/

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

/-- **Uniform refuters imply subexponential algorithms for NP.** If an NP language `L`
has one deterministic finite-state multi-tape refuter which, on every encoded `(1ⁿ,D)`
with `n ≥ n₀` and `D` of size at most `2^(n^δ)`, runs in time `2^(c*n+b)` and outputs an
`n`-bit word on which `D` disagrees with `L`, then every NP language belongs to
`DTIME[2^(n^ε)]` for every real `ε > 0`.

Circuits use the standard De Morgan basis with fan-in at most two; size counts all nodes,
including witness inputs, following Arora and Barak, *Computational Complexity: A Modern
Approach*, §6.1 (the background circuit model cited in the source's §2.2). The time bound
in the conclusion is rounded upward. The Boolean-valued NP problem is converted to its
accepted set for the multi-tape `DTIME` API. A fixed input-length threshold makes explicit
the eventual-length convention of the source's lower-bound formulation (§1.2); its proof
uses only sufficiently large lengths. The page's all-length hypothesis is the instance
`n₀ = 0`.

Source: Chen, Li and Oliveira, "On the Unprovability of Circuit Size Bounds in Intuitionistic
S¹₂", *Logical Methods in Computer Science* 21(3), 2025, Lemma 3.1, §3 and footnote 7,
DOI 10.46298/lmcs-21(3:26)2025, arXiv:2404.11841v5.
See also Oliveira, "SIGACT News Complexity Theory Column 124: Meta-Mathematics of
Computational Complexity Theory", *ACM SIGACT News* 56(1), 2025, Lemma 5.7,
DOI 10.1145/3726856.3726862, arXiv:2504.04416v1. -/
theorem_wanted uniform_refuters_imply_np_subexponential_time
    (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hL : L ∈ MetaMathlibExt.ComplexityTheory.NP) (δ : ℝ) (hδ : 0 < δ)
    (h_refuter : ∃ c b k s n₀ : ℕ, ∃ R : Turing.MultiTapeTM k Bool (Fin (s + 1)),
      ∀ (n : ℕ), n₀ ≤ n → ∀ D : CoCircuit n,
        (D.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) →
          R.RunsInTime D.encode (2 ^ (c * n + b)) ∧
          ∃ w : List Bool, R.Computes D.encode w ∧ w.length = n ∧ D.eval w ≠ L w) :
    ∀ (L' : MetaMathlibExt.ComplexityTheory.DecisionProblem),
      L' ∈ MetaMathlibExt.ComplexityTheory.NP →
        ∀ ε : ℝ, 0 < ε →
          {w : List Bool | L' w = true} ∈
            Cslib.Turing.MultiTapeTM.DTIME (subexponentialTime ε)

end Cslib.UniformRefutersWanted
