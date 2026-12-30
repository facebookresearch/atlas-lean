/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.LovaszSchrijver
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Defs

/-!
# Bounded-degree Lovász–Schrijver refutes linear equations over `ℤ₂`

An instance of `3LIN(ℤ₂)` over the variables `X_i`, `i : Fin n`, with `m` equations, is written as
`E : Fin m → Finset (Fin n) × ZMod 2`: equation `j` is `∑_{i ∈ I} X_i = b` for `(I, b) = E j`,
with `|I| = 3`. Each equation is written as the linear inequalities
`∑_{i ∈ T} X̄_i + ∑_{i ∈ I \ T} X_i - 1 ≥ 0` for the subsets `T ⊆ I` with `|T| ≡ 1 - b (mod 2)`,
over main's Lovász–Schrijver variables `X_i` and twins `X̄_i`, whose Boolean, twin and bound
axioms are part of main's LS system. If the instance has no solution over `ℤ₂`, these inequalities
have an LS refutation of degree at most `6` whose size (main's `Proof.symbolSize`, the size of
main's LS page) is bounded by a polynomial in `n + m`, the polynomial being the same for all
instances.
-/

@[expose] public section

open MvPolynomial Cslib.Logic.LovaszSchrijver

namespace WantedExt.Logic.LovaszSchrijverParityWanted

/-- **Bounded-degree Lovász–Schrijver refutes linear equations over `ℤ₂`.** There is a polynomial
`p` with natural-number coefficients such that for all `n`, `m` and every instance
`E : Fin m → Finset (Fin n) × ZMod 2` of `3LIN(ℤ₂)` (every equation has exactly three variables)
with no solution over `ℤ₂` (no `x : Fin n → ZMod 2` with `∑_{i ∈ I} x i = b` for every equation
`(I, b)` of `E`), the inequalities `𝒮(E)` have an LS refutation (main's `Proof.ProvesInDegree`
with goal `-1`, ordinary system `.ls`) of degree at most `6` and symbol size at most `p (n + m)`.
Here `𝒮(E)` consists of the polynomials `∑_{i ∈ T} X̄_i + ∑_{i ∈ I \ T} X_i - 1`, read as left
sides of nonnegativity inequalities, for every equation `(I, b)` of `E` and every `T ⊆ I` with
`|T| ≡ 1 - b (mod 2)`, where `X_i` is the original variable `X (Sum.inl i)` and `X̄_i` its twin
`X (Sum.inr i)`.

Source: A. Atserias and J. Ochremiak, "Proof complexity meets algebra", *ACM Transactions on
Computational Logic* 20(1), 2019, <https://doi.org/10.1145/3265985>; numbering of
arXiv:1711.07320v2, Section 7, Theorem 18 (not read; unverified). -/
public theorem_wanted lovaszSchrijver_refutes_threeLin :
    ∃ p : _root_.Polynomial ℕ, ∀ (n m : ℕ) (E : Fin m → Finset (Fin n) × ZMod 2),
      (∀ j, (E j).1.card = 3) →
        (¬ ∃ x : Fin n → ZMod 2, ∀ j, ∑ i ∈ (E j).1, x i = (E j).2) →
        let ineqs : Set (Cslib.Logic.LovaszSchrijver.Polynomial (Fin n)) :=
          {q | ∃ j, ∃ T ⊆ (E j).1, (T.card : ZMod 2) = 1 - (E j).2 ∧
            q = (∑ i ∈ T, X (Sum.inr i)) + (∑ i ∈ (E j).1 \ T, X (Sum.inl i)) - 1}
        ∃ pr : Proof (Fin n),
          pr.ProvesInDegree .ls (hypotheses ∅ ineqs) (-1) 6 ∧ pr.symbolSize ≤ p.eval (n + m)

end WantedExt.Logic.LovaszSchrijverParityWanted
