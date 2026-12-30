/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Encoding
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.List

/-!
# Termination on integer inputs for a linear loop with polynomial guards

A loop with a rational `N × N` matrix `A` and polynomials `P₁, …, Pₘ ∈ ℚ[X₁, …, X_N]` tests the
guards `Pᵢ(X) s 0`, for a fixed comparison `s` that is `>` or `≥`, before each simultaneous update
`X := AX`, and stops as soon as a comparison fails. The predicate `T_s` says that the loop
terminates on every integer input. This module defines the loops, the predicate on loops, and the
predicate on natural-number codes of loops and on their binary words, under a fixed code
convention.

## Main definitions

* `Comparison`: the two comparisons `>` and `≥`.
* `Loop`, `Loop.TerminatesOnIntegers`: the loops and termination on every integer input.
* `LoopCode`, `LoopCode.Valid`, `LoopCode.toLoop`: the code convention.
* `T`, `TWord`: the predicate `T_s` on natural-number codes and on binary words.

## Implementation notes

* The iterates `A^k x` are computed in `ℚ^N`, without rounding, from the integer input `x`.
* A code is a natural number, read with Mathlib's encodings of `ℕ`, `ℤ`, pairs and lists: the
  type `LoopCode` is `ℕ × (List (ℤ × ℕ) × List (List (List ℕ × (ℤ × ℕ))))`, whose `Encodable`
  decoding is the page's: naturals code themselves, the integers `a` and `-a - 1` have codes `2a`
  and `2a + 1`, pairs use `Nat.pair`, the empty list has code `0` and a list with head code `a`
  and tail code `b` has code `1 + Nat.pair a b`. A number that decodes to no valid loop is in no
  `T s`. The binary word of a code is `Computability.encodeNat n`, least significant bit first,
  without padding, empty for `0`.
* Main's `HomogeneousLinearLoop` (real inputs, linear guards) and the integer and rational steps
  of `Cslib.Semantics.LinearLoop` (guards given by linear constraints) are other loop models.

## References

* [B. Xia and Z. Zhang, *Termination of Linear Programs with Nonlinear
  Constraints*][xia2009terminationArxiv]
* [B. Poonen, *Undecidable problems: a sampler*][poonen2014undecidable]
-/

@[expose] public section

namespace Cslib.Semantics.LinearLoop.PolynomialGuards

/-- **The two comparisons.** A guard compares a polynomial value with `0` by `>` or by `≥`.

Source: [B. Xia and Z. Zhang, *Termination of Linear Programs with Nonlinear Constraints* (§1,
loop P₁, and §2, loop P′₁, pp. 2–3)][xia2009terminationArxiv]. -/
inductive Comparison where
  /-- The strict comparison `>`. -/
  | gt
  /-- The comparison `≥`. -/
  | ge

/-- Whether `a s b` holds for the comparison `s`.

Source: [B. Xia and Z. Zhang, *Termination of Linear Programs with Nonlinear Constraints* (§1,
loop P₁, and §2, loop P′₁, pp. 2–3)][xia2009terminationArxiv]. -/
def Comparison.Holds : Comparison → ℚ → ℚ → Prop
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a

/-- **Linear loops with polynomial guards.** A loop has a number `N ≥ 1` of variables, a rational
`N × N` matrix `A` and a nonempty list of guard polynomials `P₁, …, Pₘ ∈ ℚ[X₁, …, X_N]`, with no
degree bound.

Source: [B. Xia and Z. Zhang, *Termination of Linear Programs with Nonlinear Constraints* (§1,
loop P₁, p. 2)][xia2009terminationArxiv]. -/
structure Loop where
  /-- The number `N` of variables. -/
  N : ℕ
  /-- The matrix `A` of the update `X := AX`. -/
  A : Matrix (Fin N) (Fin N) ℚ
  /-- The guard polynomials `P₁, …, Pₘ`. -/
  guards : List (MvPolynomial (Fin N) ℚ)
  /-- There is at least one variable. -/
  one_le_N : 1 ≤ N
  /-- There is at least one guard. -/
  guards_ne_nil : guards ≠ []

/-- **Termination on every integer input.** For a comparison `s`, the loop terminates on every
integer input when for every `x ∈ ℤ^N` there are an iteration `k ∈ ℕ` and a guard `Pᵢ` such that
`Pᵢ(A^k x) s 0` fails; `k = 0` tests the initial state, and the iterates are computed in `ℚ^N`.

Source: [B. Xia and Z. Zhang, *Termination of Linear Programs with Nonlinear Constraints* (§2,
Definition 1, loop P′₁ and the proof of Lemma 1, pp. 2–3)][xia2009terminationArxiv]. -/
def Loop.TerminatesOnIntegers (s : Comparison) (L : Loop) : Prop :=
  ∀ x : Fin L.N → ℤ, ∃ k : ℕ, ∃ P ∈ L.guards,
    ¬ s.Holds (MvPolynomial.eval ((L.A ^ k).mulVec fun j => (x j : ℚ)) P) 0

/-- **Codes of loops.** The data `(N, (B, G))` of a loop code: the list `B` of the `N²` matrix
entries in row order, and the list `G` of the guard polynomials, each a list of terms `(e, q)`
with `e` a list of `N` exponents and `q` a coefficient; every rational is a pair of an integer
numerator and a natural denominator.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*, which fixes this code convention; see [B. Poonen, *Undecidable problems: a sampler*
(read as arXiv:1204.0299v2, §2, Remark 2.2, p. 2)][poonen2014undecidable] on encodings. -/
abbrev LoopCode : Type :=
  ℕ × (List (ℤ × ℕ) × List (List (List ℕ × (ℤ × ℕ))))

/-- The rational with numerator `q.1` and denominator `q.2`.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*. -/
def ratOfCode (q : ℤ × ℕ) : ℚ :=
  (q.1 : ℚ) / (q.2 : ℚ)

/-- **Valid codes.** The data `(N, (B, G))` code a loop when `N ≥ 1`, `B` has `N²` entries, `G`
is nonempty, every exponent list has `N` entries, and every denominator is positive.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*. -/
def LoopCode.Valid (c : LoopCode) : Prop :=
  1 ≤ c.1 ∧ c.2.1.length = c.1 ^ 2 ∧ c.2.2 ≠ [] ∧ (∀ q ∈ c.2.1, 0 < q.2) ∧
    ∀ P ∈ c.2.2, ∀ t ∈ P, t.1.length = c.1 ∧ 0 < t.2.2

/-- The matrix of a code: its entry in row `i` and column `j` is the entry of `B` at position
`i N + j`, counting from `0`.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*. -/
def LoopCode.matrix (c : LoopCode) : Matrix (Fin c.1) (Fin c.1) ℚ :=
  fun i j => ratOfCode (c.2.1.getD (i * c.1 + j) (0, 1))

/-- The polynomial of a list of terms `(e, q)` in `N` variables: the sum of the terms
`q X₁^{e₁} ⋯ X_N^{e_N}`, repeated exponents and the empty sum allowed.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*. -/
noncomputable def polyOfTerms (N : ℕ) (P : List (List ℕ × (ℤ × ℕ))) : MvPolynomial (Fin N) ℚ :=
  (P.map fun t => MvPolynomial.C (ratOfCode t.2) * ∏ j : Fin N, MvPolynomial.X j ^ t.1.getD j 0).sum

/-- **The loop of a valid code.** Its matrix is `LoopCode.matrix` and its guards are the
polynomials of the lists of terms in `G`, in order.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*. -/
noncomputable def LoopCode.toLoop (c : LoopCode) (h : c.Valid) : Loop where
  N := c.1
  A := c.matrix
  guards := c.2.2.map (polyOfTerms c.1)
  one_le_N := h.1
  guards_ne_nil := by simpa using h.2.2.1

/-- **The predicate `T_s` on codes.** A natural number `n` is in `T s` when it decodes, with
Mathlib's encodings of naturals, integers, pairs and lists, to valid loop data whose loop
terminates on every integer input; a number that does not encode a valid loop is not in `T s`.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*, for the loops of [B. Xia and Z. Zhang, *Termination of Linear Programs with Nonlinear
Constraints* (§2, Definition 1, pp. 2–3)][xia2009terminationArxiv]. -/
def T (s : Comparison) (n : ℕ) : Prop :=
  ∃ c : LoopCode, Encodable.decode n = some c ∧ ∃ h : c.Valid, (c.toLoop h).TerminatesOnIntegers s

/-- **The predicate `T_s` on binary words.** A word is in `TWord s` when it is the binary word of a
code in `T s`, least significant bit first, without padding, and empty for `0`.

Source: the ATLAS roadmap page *Termination on integer inputs for a linear loop with polynomial
guards*. -/
def TWord (s : Comparison) (w : List Bool) : Prop :=
  ∃ n, w = Computability.encodeNat n ∧ T s n

end Cslib.Semantics.LinearLoop.PolynomialGuards
