/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Crypto.Framework.RealSampleEntropy

/-!
# Collision finders and accessible average max-entropy

A function family `F` has, at each security parameter `n`, a finite input domain `D n` and an
arbitrary codomain. Algorithms see an input through an injective bitstring encoding
`enc n : D n ↪ List Bool`, which covers the source's `{0,1}ⁿ` as well as product domains such
as the `{0,1}ⁿ × G × [n]` of its Theorem 4.5. Accessible entropy is defined only for efficient
encodings: codewords of polynomial length whose set is recognizable in polynomial time.

A uniform probabilistic polynomial-time algorithm is modelled by a polynomial-time computable
function `A` of bitstrings together with a polynomial coin budget `q`, as the inverters of
`Cslib.Complexity.Classes.IsOneWayFunction` take their coins: on input `x` and coins `r` of
length `q(n)` it outputs `A(1ⁿ, enc x, r)`, where `1ⁿ` is the security parameter in unary.

* `IsCollisionFinder F enc q A`: every output is the encoding of a point of the fiber of `F`
  through the input (Definition 3.3).
* `IsEfficientEncoding enc`: the encodings have polynomially bounded length, and whether a
  bitstring is a codeword at parameter `n` is decidable in polynomial time given `1ⁿ`.
* `HasAccessibleAverageMaxEntropyAtMost F enc k`: the encoding is efficient, and every
  polynomial-time collision finder lands, except with negligible probability, in sets `L(x) ∋ x`
  whose base-two log-size has mean at most `k(n)` over a uniform input (Definition 3.9).
* `HasInaccessibleEntropy F enc Δ`: the accessible average max-entropy is at most the real
  entropy, the mean real sample entropy `𝔼 log₂ |F⁻¹(F(X))|`, minus `Δ(n)`.

## References

* Iftach Haitner, Thomas Holenstein, Omer Reingold, Salil Vadhan, and Hoeteck Wee,
  *Inaccessible Entropy II: IE Functions and Universal One-Way Hashing*, Theory of Computing
  16(8), 2020, pp. 1–55, doi:10.4086/toc.2020.v016a008, §1.1, Definitions 3.3 and 3.9
  (pp. 12 and 15), Theorem 4.5 (p. 21) and Theorem 5.1 (p. 26).
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- **Collision finders.** Let `F` assign to each `n` a function `F n` on a domain `D n`, with an
injective bitstring encoding `enc n`, let `q` be a polynomial with natural-number coefficients
and let `A` map triples of bitstrings to bitstrings. Then `A` is an `F`-collision finder with
`q(n)` coins when, for every `n`, every input `x ∈ D n` and every coin string `r` of length
`q(n)`, the output `A(1ⁿ, enc x, r)`, where `1ⁿ` is the string of `n` ones, is the encoding of
some `x' ∈ D n` with `F n x' = F n x`.

Returning the input itself is always allowed, so the identity map on the input coordinate is a
collision finder for every `F`. Efficiency is not part of this notion.

Source: Haitner, Holenstein, Reingold, Vadhan, and Wee, *Inaccessible Entropy II*,
Definition 3.3 (p. 12), stated there for `F : {0,1}ⁿ → {0,1}ᵐ`. -/
def IsCollisionFinder {D β : ℕ → Type*} (F : ∀ n, D n → β n) (enc : ∀ n, D n ↪ List Bool)
    (q : Polynomial ℕ) (A : List Bool × List Bool × List Bool → List Bool) : Prop :=
  ∀ n (x : D n) (r : Fin (q.eval n) → Bool),
    ∃ x' : D n, enc n x' = A (List.replicate n true, enc n x, List.ofFn r) ∧ F n x' = F n x

/-- **Efficient encodings.** A family of injective bitstring encodings `enc n : D n ↪ List Bool`
is efficient when two conditions hold. First, codewords have polynomially bounded length: some
polynomial `p` with natural-number coefficients satisfies `|enc n x| ≤ p(n)` for all `n` and
`x ∈ D n`. Second, codewords are recognizable in polynomial time: some polynomial-time
computable `mem` from pairs of bitstrings to booleans satisfies `mem(1ⁿ, s) = true` exactly
when `s = enc n x` for some `x ∈ D n`, for all `n` and all bitstrings `s`, where `1ⁿ` is the
string of `n` ones.

The source states its definitions for bit strings and has no such condition; it is added here
for general finite domains. -/
def IsEfficientEncoding {D : ℕ → Type*} (enc : ∀ n, D n ↪ List Bool) : Prop :=
  (∃ p : Polynomial ℕ, ∀ n (x : D n), (enc n x).length ≤ p.eval n) ∧
    ∃ mem : List Bool × List Bool → Bool, IsPolyTime mem ∧
      ∀ n s, mem (List.replicate n true, s) = true ↔ s ∈ Set.range (enc n)

open Classical in
/-- **Accessible average max-entropy.** Let `F` assign to each `n` a function `F n` on a finite
domain `D n`, with an injective bitstring encoding `enc n`, and let `k : ℕ → ℝ`. Then `F` has
accessible average max-entropy at most `k` when the encoding is efficient
(`IsEfficientEncoding`) and the following holds for every polynomial `q` with natural-number
coefficients and every polynomial-time computable `A` that is an `F`-collision finder with
`q(n)` coins (`IsCollisionFinder`). There are sets `L n x ⊆ D n` with `x ∈ L n x` for all `n`
and `x`, and a negligible `ε : ℕ → ℚ`, such that for all sufficiently large `n`:

* the mean of `log₂ |L n x|` over the `x ∈ D n`, that is `𝔼[log₂ |L(X)|]` for `X` uniform on
  `D n`, is at most `k n`;
* the fraction of the pairs `(x, r)` of an input `x ∈ D n` and a coin string `r` of length
  `q(n)` such that `A(1ⁿ, enc x, r)` is the encoding of a point of `L n x`, that is
  `Pr[A(X; R) ∈ L(X)]` for `X` and `R` uniform and independent, is at least `1 - ε n`.

The sets may depend on `A`. An inefficient encoding never satisfies this property. Divisions
by zero give zero: if `D n` is empty, the fraction is `0`, so the second condition fails at
that `n` once `ε n < 1`.

Source: Haitner, Holenstein, Reingold, Vadhan, and Wee, *Inaccessible Entropy II*,
Definition 3.9 (p. 15), stated there for `F : {0,1}ⁿ → {0,1}ᵐ`; Theorem 4.5 applies it to the
domain `{0,1}ⁿ × G × [n]`. -/
def HasAccessibleAverageMaxEntropyAtMost {D β : ℕ → Type*} [∀ n, Fintype (D n)]
    (F : ∀ n, D n → β n) (enc : ∀ n, D n ↪ List Bool) (k : ℕ → ℝ) : Prop :=
  IsEfficientEncoding enc ∧
    ∀ (q : Polynomial ℕ) (A : List Bool × List Bool × List Bool → List Bool),
      IsPolyTime A → IsCollisionFinder F enc q A →
      ∃ L : ∀ n, D n → Finset (D n), (∀ n x, x ∈ L n x) ∧
        ∃ ε : ℕ → ℚ, Negligible ε ∧ ∀ᶠ n in Filter.atTop,
          (∑ x, Real.logb 2 (L n x).card) / Fintype.card (D n) ≤ k n ∧
          1 - (ε n : ℝ) ≤
            ((Finset.univ.filter fun p : D n × (Fin (q.eval n) → Bool) =>
                A (List.replicate n true, enc n p.1, List.ofFn p.2) ∈
                  (L n p.1).map (enc n)).card : ℝ) / (Fintype.card (D n) * 2 ^ q.eval n)

/-- **Inaccessible entropy.** Let `F` assign to each `n` a function `F n` on a finite domain
`D n`, with an injective bitstring encoding `enc n`, and let `Δ : ℕ → ℝ`. Then `F` has
inaccessible entropy `Δ` when it has accessible average max-entropy at most
`H_n - Δ n` (`HasAccessibleAverageMaxEntropyAtMost`), where `H_n` is the real entropy of `F n`:
the mean over the `x ∈ D n` of the real sample entropy `log₂ |(F n)⁻¹(F n x)|`
(`realSampleEntropy`), which is `H(X | F n X)` for `X` uniform on a nonempty `D n`
(`mean_realSampleEntropy_eq_conditionalEntropy`).

Source: Haitner, Holenstein, Reingold, Vadhan, and Wee, *Inaccessible Entropy II*. Its §1.1
(p. 4) calls a gap `Δ` between the real entropy `H(X | F(X))` and the accessible entropy the
inaccessible entropy of `F`, there for accessible Shannon entropy. Theorem 4.5 (p. 21),
"Inaccessible average max-entropy from one-way functions", bounds the accessible average
max-entropy by `H(Z | F(Z)) - (d log n)/n`, and Theorem 5.1 (p. 26) assumes a gap `Δ` between
real Shannon entropy and accessible average max-entropy. The source gives this notion no
separate definition. -/
def HasInaccessibleEntropy {D β : ℕ → Type*} [∀ n, Fintype (D n)] (F : ∀ n, D n → β n)
    (enc : ∀ n, D n ↪ List Bool) (Δ : ℕ → ℝ) : Prop :=
  HasAccessibleAverageMaxEntropyAtMost F enc fun n =>
    (∑ x, realSampleEntropy (F n) x) / Fintype.card (D n) - Δ n

end Cslib.Crypto.Framework
