/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Decidability.PolynomialInterpretationComparison
public import Mathlib.Algebra.MvPolynomial.Degrees
public import MathlibExt.Logic.PolynomialInterpretation

/-!
# Deciding the comparison of polynomial interpretations

Target statements: no algorithm decides, for a polynomial interpretation and terms $s$ and $t$,
whether $P_s > P_t$, while some algorithm decides it when all the polynomials of the
interpretation are linear. Instances are encoded comparisons, algorithms are multi-stack
machines, and both statements concern only the encoded comparisons whose table gives a
polynomial interpretation, together with that interpretation.

## References

* [U. Waldmann, *Automated Reasoning I* (Section 4.5, p. 117)][waldmann2019ar1]
-/

public section

namespace Cslib.Decidability.PolynomialInterpretationComparison

open FirstOrder MathlibExt.Logic.PolynomialInterpretationWanted

-- The language with the function symbols `f_{n,j}` (`j : ℕ`) of each arity `n` and no relation
-- symbols.
local notation "𝓛" => FirstOrder.Language.mk (fun _ => ℕ) (fun _ => Empty)

/-- **Undecidability of comparing polynomial interpretations.** No algorithm decides, for an
arbitrary polynomial interpretation and arbitrary terms $s$ and $t$, whether $P_s > P_t$ for the
polynomials $P_s$ and $P_t$ that the interpretation gives $s$ and $t$, that is, whether
$P_s(a) > P_t(a)$ at every assignment $a$ of positive integers to the variables. The
interpretation gives a variable $x$ the indeterminate $X_x$ and a term $f(t_1, \dots, t_n)$ the
polynomial $P_f(P_{t_1}, \dots, P_{t_n})$, where $P_f$ is the polynomial it assigns to the
function symbol $f$.

Here the signature is the first-order language $\mathcal{L}$ whose function symbols of arity $n$ are
the symbols $f_{n,j}$ for $j \in \mathbb{N}$, with no relation symbols, the variables are the
natural numbers, and an instance is an encoded comparison $x$: a finite table assigning to symbols
of $\mathcal{L}$ polynomials with natural-number coefficients, each given by a list of monomials,
where a symbol $f_{n,j}$ without an entry gets $1 + X_1 + \cdots + X_n$, and two terms $s$ and $t$,
each given by a list of nodes. No predicate $p$ on encoded comparisons that a multi-stack machine
decides has the following property: for every encoded comparison $x$ and every polynomial
interpretation of $\mathcal{L}$ giving each symbol the polynomial that $x$ assigns to it, $p(x)$
holds if and only if $P_s > P_t$ for the terms $s$ and $t$ of $x$.

Source: [U. Waldmann, *Automated Reasoning I* (Section 4.5, Proposition 4.24,
p. 117)][waldmann2019ar1], which states it for polynomial interpretations over the positive
integers, with no fixed encoding of the instances; the encoding is introduced here. -/
theorem_wanted not_tm2Decidable_gt :
    ¬∃ p : EncodedComparison → Prop, TM2Decidable p ∧
      ∀ (x : EncodedComparison) (I : PolynomialInterpretation 𝓛),
        (∀ (n : ℕ) (f : Language.Functions 𝓛 n), I.poly f = x.symbolPoly n f) →
          (p x ↔ (semantics I).gt (toTerm x.left) (toTerm x.right))

/-- **Deciding the comparison for linear polynomial interpretations.** Some algorithm decides,
for a polynomial interpretation all of whose polynomials are linear and for terms $s$ and $t$,
whether $P_s > P_t$ for the polynomials $P_s$ and $P_t$ that the interpretation gives $s$ and
$t$, that is, whether $P_s(a) > P_t(a)$ at every assignment $a$ of positive integers to the
variables. The interpretation gives a variable $x$ the indeterminate $X_x$ and a term
$f(t_1, \dots, t_n)$ the polynomial $P_f(P_{t_1}, \dots, P_{t_n})$, where $P_f$ is the
polynomial it assigns to the function symbol $f$.

Here the signature is the first-order language $\mathcal{L}$ whose function symbols of arity $n$ are
the symbols $f_{n,j}$ for $j \in \mathbb{N}$, with no relation symbols, the variables are the
natural numbers, and an instance is an encoded comparison $x$: a finite table assigning to symbols
of $\mathcal{L}$ polynomials with natural-number coefficients, each given by a list of monomials,
where a symbol $f_{n,j}$ without an entry gets $1 + X_1 + \cdots + X_n$, and two terms $s$ and $t$,
each given by a list of nodes. Some predicate $p$ on encoded comparisons that a multi-stack machine
decides has the following property: for every encoded comparison $x$ and every polynomial
interpretation of $\mathcal{L}$ giving each symbol the polynomial that $x$ assigns to it, if all
these polynomials have total degree at most one, then $p(x)$ holds if and only if $P_s > P_t$ for
the terms $s$ and $t$ of $x$.

Source: [U. Waldmann, *Automated Reasoning I* (Section 4.5, p. 117)][waldmann2019ar1], which
states for polynomial interpretations over the positive integers that the question is easy to
decide when the polynomials are linear, with no fixed encoding of the instances; the encoding is
introduced here. -/
theorem_wanted tm2Decidable_gt_of_linear :
    ∃ p : EncodedComparison → Prop, TM2Decidable p ∧
      ∀ (x : EncodedComparison) (I : PolynomialInterpretation 𝓛),
        (∀ (n : ℕ) (f : Language.Functions 𝓛 n), I.poly f = x.symbolPoly n f) →
        (∀ (n : ℕ) (f : Language.Functions 𝓛 n), MvPolynomial.totalDegree (I.poly f) ≤ 1) →
          (p x ↔ (semantics I).gt (toTerm x.left) (toTerm x.right))

end Cslib.Decidability.PolynomialInterpretationComparison
