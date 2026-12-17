/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot

public section

open Polynomial
open scoped BigOperators

namespace Cslib.CodingTheory

def IsBinaryGoppaCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (L : Fin n → K) (g : K[X]) (code : LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∀ c : Fin n → ZMod 2, c ∈ code ↔
    ∑ i : Fin n, algebraMap (ZMod 2) (AdjoinRoot g) (c i) *
      Ring.inverse (AdjoinRoot.mk g (X - C (L i))) = 0

def IsIrreducibleBinaryGoppaCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (L : Fin n → K) (g : K[X]) (code : LinearCode (ZMod 2) (Fin n)) : Prop :=
  Irreducible g ∧ IsBinaryGoppaCode L g code

/-- **Binary Goppa codes as parity-check kernels.** Let `m ≥ 1`, `t ≥ 1`, and `1 ≤ n ≤ 2^m`. Let `K`
be a finite field with `2^m` elements, equipped with its `𝔽₂`-algebra structure, let `L : Fin n → K`
be injective, and let `g : K[X]` be monic of degree `t` with `g.eval (L i) ≠ 0` for every `i`.
The binary Goppa code `Γ(L, g)` is the `𝔽₂`-linear subspace
`{c : Fin n → 𝔽₂ | ∑ i, c i / (X - L i) = 0 mod g}`.
Here `𝔽₂ = ZMod 2`, coefficients are mapped by the canonical algebra map, reduction modulo
`g` is represented by `AdjoinRoot g = K[X]/(g)`, and division uses `Ring.inverse` in this
quotient ring. For every `𝔽₂`-basis `b : Module.Basis (Fin m) (ZMod 2) K`, the code equals
`LinearCode.ofParityCheck H`, where the `mt × n` binary matrix has rows indexed by
`Fin t × Fin m` and entries
`H (j, r) i = b.repr ((L i) ^ (j : ℕ) * (g.eval (L i))⁻¹) r`.
Its dimension satisfies `n - m * t ≤ Module.finrank (ZMod 2) code`, where natural-number
subtraction is truncated at zero, giving the lower bound `max(0, n - mt)`.
When `g` is irreducible, this is called an irreducible binary Goppa code,
as recorded by `IsIrreducibleBinaryGoppaCode`.

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
North-Holland, 1977, Chapter 12, Section 3.

Source: R. Overbeck and N. Sendrier, "Code-based cryptography", in *Post-Quantum Cryptography*,
Springer, 2009, Chapter 4, Section 2, DOI [10.1007/978-3-540-88702-7_4](https://doi.org/10.1007/978-3-540-88702-7_4). -/
def_wanted binaryGoppaCode (m t n : ℕ) (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (hm : 1 ≤ m) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hnm : n ≤ 2 ^ m) (hcard : Fintype.card K = 2 ^ m)
    (L : Fin n → K) (hL : Function.Injective L) (g : K[X])
    (hmonic : g.Monic) (hdegree : g.natDegree = t) (hroot : ∀ i, g.eval (L i) ≠ 0) :
    {code : LinearCode (ZMod 2) (Fin n) //
      IsBinaryGoppaCode L g code ∧
      (∀ b : Module.Basis (Fin m) (ZMod 2) K,
        code = LinearCode.ofParityCheck
          (fun (p : Fin t × Fin m) (i : Fin n) =>
            b.repr ((L i) ^ (p.1 : ℕ) * (g.eval (L i))⁻¹) p.2)) ∧
      n - m * t ≤ Module.finrank (ZMod 2) code}

end Cslib.CodingTheory
