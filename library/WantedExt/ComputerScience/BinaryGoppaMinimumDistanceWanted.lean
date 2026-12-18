/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.BinaryGoppaCode
import Batteries.Util.ProofWanted

/-!
# Minimum distance of binary Goppa codes

Lower bounds on the Hamming weight of the nonzero words of the binary Goppa code `Γ(L, g)`:
`t + 1` for every Goppa polynomial `g` of degree `t`, and `2t + 1` when `g` is square-free,
together with the minimum distance bound and unique correction of up to `t` errors in the
square-free case.

## References

* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*
  (Chapter 12, Section 3, Theorem 5) (not read; unverified)][macwilliams1977theory]
* [N. J. Patterson, *The algebraic decoding of Goppa codes* (Section I)
  (not read; unverified)][patterson1975algebraic]
-/

public section

open Polynomial

namespace Cslib.CodingTheory

/-- **Minimum distance of separable binary Goppa codes.** Let `m ≥ 1`, `t ≥ 1` and
`1 ≤ n ≤ 2^m`. Let `K` be a finite field with `2^m` elements, equipped with its `𝔽₂`-algebra
structure, let `L : Fin n → K` be injective, and let `g : K[X]` be monic of degree `t` with
`g.eval (L i) ≠ 0` for every `i`. Write `Γ` for the binary Goppa code `binaryGoppaCode` of the
support `L` and the polynomial `g`, a code in `𝔽₂ⁿ` with `𝔽₂ = ZMod 2`; the weight of a word is
its number of nonzero coordinates (`hammingNorm`). Then:

1. every nonzero word of `Γ` has weight at least `t + 1`;
2. if `g` is square-free in `K[X]`, then every nonzero word of `Γ` has weight at least
   `2t + 1`, the minimum distance `LinearCode.minDist Γ` (in `ℕ ∪ {∞}`) is at least `2t + 1`,
   and errors of weight at most `t` are corrected uniquely: whenever `c₁ + e₁ = c₂ + e₂` with
   `c₁, c₂ ∈ Γ` and `e₁, e₂` of weight at most `t`, then `c₁ = c₂` and `e₁ = e₂`.

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
North-Holland, 1977, Chapter 12, Section 3, Theorem 5 (not read; unverified).

Source: N. J. Patterson, "The algebraic decoding of Goppa codes", *IEEE Transactions on
Information Theory* 21(2), 1975, Section I,
DOI [10.1109/TIT.1975.1055350](https://doi.org/10.1109/TIT.1975.1055350)
(not read; unverified). -/
theorem_wanted binaryGoppaCode_minDist (m t n : ℕ) (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (hm : 1 ≤ m) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hnm : n ≤ 2 ^ m) (hcard : Fintype.card K = 2 ^ m)
    (L : Fin n → K) (hL : Function.Injective L) (g : K[X])
    (hmonic : g.Monic) (hdegree : g.natDegree = t) (hroot : ∀ i, g.eval (L i) ≠ 0) :
    let Γ : LinearCode (ZMod 2) (Fin n) :=
      (binaryGoppaCode m t n K hm ht hn hnm hcard L hL g hmonic hdegree hroot).1
    (∀ c ∈ Γ, c ≠ 0 → t + 1 ≤ hammingNorm c) ∧
      (Squarefree g →
        (∀ c ∈ Γ, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c) ∧
          ((2 * t + 1 : ℕ) : ℕ∞) ≤ LinearCode.minDist Γ ∧
          ∀ c₁ ∈ Γ, ∀ c₂ ∈ Γ, ∀ e₁ e₂ : Fin n → ZMod 2,
            hammingNorm e₁ ≤ t → hammingNorm e₂ ≤ t → c₁ + e₁ = c₂ + e₂ →
              c₁ = c₂ ∧ e₁ = e₂)

end Cslib.CodingTheory
