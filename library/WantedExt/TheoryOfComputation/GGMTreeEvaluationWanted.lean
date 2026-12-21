/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Computability.Circuit.Boolean.Basic
public import CSLibExt.Crypto.SymmetricKey.GGM
public import CSLibExt.Computability.Circuit.CircuitClass
public import Mathlib.Data.List.OfFn
public import Mathlib.Computability.StateTransition
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false

namespace Cslib.GGMTreeEvaluationWanted

open Cslib.Circuits

/-- The two ordered halves of a length-doubling circuit's output. -/
def generator {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (x : Fin n → Bool) : (Fin n → Bool) × (Fin n → Bool) :=
  (fun q => C.eval Boolean.interpretation x
      ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_mul_of_pos_left n Nat.two_pos)⟩,
   fun q => C.eval Boolean.interpretation x
      ⟨n + q.val, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left q.isLt n) (Nat.two_mul n).symm⟩)

/-- The label of vertex `(i, j)` of the GGM tree of `C` with root label `x`: starting from `x`,
read the `i` low bits of `j` from the most significant one down, and on each bit replace the
label by the first half of `C`'s output on it for `0` and by the second half for `1`. -/
def vertex {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (x : Fin n → Bool) (i j : ℕ) : Fin n → Bool :=
  Cslib.Crypto.GGM.walk (generator C)
    (List.ofFn fun q : Fin i => j.testBit (i - 1 - q.val)) x

/-- The first `T` bits of the leaf labels in increasing vertex-index order. -/
def treeOutput {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (T k : ℕ) (x : Fin n → Bool) : List Bool :=
  ((List.ofFn fun j : Fin (2 ^ k) => List.ofFn (vertex C x k j.val)).flatten).take T

/-- The indexed bits of a string, padded with `false` beyond its end. Input bits are in
most-significant-first order. -/
def indexedBit (T : ℕ) (y : List Bool) (address : Fin (Nat.clog 2 T) → Bool) : Bool :=
  y.getD (Nat.ofBits (address ∘ Fin.rev)) false

/-- The bound `a * s * (1 + Nat.clog 2 T) * (1 + Nat.clog 2 (s * (1 + Nat.clog 2 T))) ^ d`:
the main term `s * (1 + Nat.clog 2 T)` times a factor polylogarithmic in it, with constant `a`
and exponent `d`. -/
def softBound (a d s T : ℕ) : ℕ :=
  a * s * (1 + Nat.clog 2 T) * (1 + Nat.clog 2 (s * (1 + Nat.clog 2 T))) ^ d

/-- The prerequisite's circuit-class interface specialized to a gate-count bound. -/
def sizeClass (bound : ℕ) : Cslib.RangeAvoidanceWanted.CircuitClass Boolean.signature :=
  fun _ _ => { D | D.size ≤ bound }

/-- States of a random-access evaluator: load the seed, evaluate gates, copy the selected
half into a separate buffer, or halt with the vertex label in the first `n` memory cells. -/
inductive EvalState where
  | load (q : ℕ) (memory : ℕ → Bool)
  | gates (level q : ℕ) (memory : ℕ → Bool)
  | copy (level q : ℕ) (memory buffer : ℕ → Bool)
  | halt (memory : ℕ → Bool)

theorem ite_add_lt_two_mul {n q : ℕ} (b : Bool) (hq : q < n) :
    (if b then n else 0) + q < 2 * n :=
  Bool.casesOn (motive := fun b : Bool => (if b = true then n else 0) + q < 2 * n) b
    ((Nat.zero_add q).symm ▸ Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_left n Nat.two_pos))
    (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hq n) (Nat.two_mul n).symm)

/-- A fixed interpreter for all circuits, seeds and vertex addresses. Circuit gate records
(`program.lines`), output-wire records and the seed are read-only random-access arrays.
Each transition performs a bounded number of word operations: a gate has at most two
arguments, and a load or copy handles one bit. Memory updates are single-cell writes.
Words hold indices of `O(log (n + C.size + T))` bits on valid instances; the depth and vertex
index are supplied in binary. This is an operational word-RAM model, not a claim about the
cost of reducing Lean functions or of simulating RAM on a Turing machine. -/
def evalStep {n : ℕ} (C : Circuit Boolean.signature n (2 * n))
    (x : Fin n → Bool) (i j : ℕ) : EvalState → Option EvalState
  | .load q memory =>
      if hq : q < n then
        some (.load (q + 1) (Function.update memory q (x ⟨q, hq⟩)))
      else if i = 0 then some (.halt memory)
      else some (.gates 0 0 memory)
  | .gates level q memory =>
      if hq : q < C.size then
        let line := C.program.lines ⟨q, hq⟩
        let value := line.eval Boolean.interpretation
          (fun r => memory r.val) (fun r => memory (n + r.val))
        some (.gates level (q + 1) (Function.update memory (n + q) value))
      else some (.copy level 0 memory (fun _ => false))
  | .copy level q memory buffer =>
      if hq : q < n then
        let offset := if j.testBit (i - 1 - level) then n else 0
        let wire := C.outputs ⟨offset + q, ite_add_lt_two_mul (j.testBit (i - 1 - level)) hq⟩
        let value := Wire.elim (fun r => memory r.val)
          (fun r => memory (n + r.val)) wire
        some (.copy level (q + 1) memory (Function.update buffer q value))
      else if level + 1 = i then some (.halt buffer)
      else some (.gates (level + 1) 0 buffer)
  | .halt _ => none

/-- **GGM-tree vertex evaluation and the circuit complexity of its output strings.**
For a Boolean circuit `C : {0,1}ⁿ → {0,1}²ⁿ`, `T ≥ 4n`, and the least height `k` with
`2^k n ≥ T`, the uniform random-access evaluator computes every valid vertex label in
`Õ(|C| log T)` time. The root label is the seed, and each left/right child is the
first/second half of the circuit's output. Every string in the image of the first `T`
concatenated leaf bits has an indexed-bit circuit on `⌈log₂ T⌉` inputs of the same
asymptotic size.

Time counts transitions of `evalStep`, each a bounded number of word-RAM instructions;
`|C|` is `n + C.size + 2*n + 1`, so input/output storage and binary wire indices are
accounted for, including zero-gate projections. The constants in `softBound` are uniform,
and its hidden factor is polylogarithmic in `|C| * (1 + ⌈log₂ T⌉)`.
For non-power-of-two `T`, the truth table is padded with zero bits. The supplied least-height
conditions also cover `n = T = 0` and exclude `n = 0 < T` without a positivity assumption.

Sources: Z. Li, "Symmetric Exponential Time Requires Near-Maximum Circuit Size: Simplified,
Truly Uniform", STOC 2024, arXiv:2310.17762, Section 3.1 (Definition 3.1 and Lemma 3.2);
L. Chen, S. Hirahara and H. Ren, "Symmetric Exponential Time Requires Near-Maximum Circuit
Size", STOC 2024, arXiv:2309.12912 (Li's Section 3.1 cites its Lemma 3.2 for the circuit
bound on the output); O. Korten, "The Hardest Explicit Construction", FOCS 2021,
arXiv:2106.00875. The source does not fix the zero padding of the truth table for
non-power-of-two `T`. -/
public theorem_wanted ggm_tree_vertex_evaluation :
  ∃ a d : ℕ, 0 < a ∧
    ∀ (n T k : ℕ) (C : Circuit Boolean.signature n (2 * n))
      (hT : 4 * n ≤ T) (hcover : T ≤ 2 ^ k * n)
      (hminimal : ∀ r < k, 2 ^ r * n < T),
      let s := n + C.size + 2 * n + 1
      let bound := softBound a d s T
      (∀ (x : Fin n → Bool) (i j : ℕ) (hi : i ≤ k) (hj : j < 2 ^ i),
        ∃ memory : ℕ → Bool,
          Nonempty (StateTransition.EvalsToInTime (evalStep C x i j)
            (.load 0 (fun _ => false)) (some (.halt memory)) bound) ∧
          (∀ q : Fin n, memory q.val = vertex C x i j q)) ∧
      (∀ y ∈ Set.range (treeOutput C T k),
        ∃ D : Circuit Boolean.signature (Nat.clog 2 T) 1,
          D ∈ sizeClass bound (Nat.clog 2 T) 1 ∧
          D.Computes Boolean.interpretation (single (indexedBit T y)))

end Cslib.GGMTreeEvaluationWanted
