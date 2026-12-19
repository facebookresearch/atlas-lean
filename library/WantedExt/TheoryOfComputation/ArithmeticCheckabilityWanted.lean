/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.ArithmeticCheckability

/-!
# The arithmetic checkability axiom: basic facts

For an oracle $A$ and a polynomial family $\tilde A$ extending $A$ under projection,
$\mathsf{P}^A \subseteq \mathsf{ALG}\text{-}\mathsf{PF}^{*\tilde A}$ and
$\mathsf{NP}^A \subseteq \mathsf{ALG}\text{-}\mathsf{PF}^{\tilde A}$, and every self-algebrizing
oracle is consistent with $\mathrm{ACT}$ and $\mathrm{ACT}^*$; every language $L$ has a
self-algebrizing oracle $A$ with $A \in \mathsf{PSPACE}^L$ and $L \in \mathsf{P}^A$; and
relative to oracles consistent with $\mathrm{ACT}$ or $\mathrm{ACT}^*$, interactive proofs
capture polynomial space, the circuit lower bounds for $\mathsf{MA}\text{-}\mathsf{EXP}$,
$\mathsf{PP}$ and promise-$\mathsf{MA}$ hold, and $\mathsf{NEXP}$ with polynomial-length queries
has two-prover interactive proofs.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach
to Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*,
2009, https://doi.org/10.1145/1536414.1536509 (Theorems 2.3, 2.4, 3.1 and 3.2).
-/

@[expose] public section

namespace Cslib.Complexity.ArithmeticCheckability

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes

/-- **Polynomial time relative to an oracle lies in ALG-PF∗ relative to its extension.** Let $A$ be
an oracle, a function from bitstrings to booleans, and let $(\tilde A_n)$ be a polynomial family
extending $A$ under projection: polynomials with integer coefficients, $\tilde A_n$ in $n$
variables, of total degree at most $p(n)$ for a polynomial $p$, with
$\tilde A_{n+1}(0, x_1, \dots, x_n) = A(x)$ for every bitstring $x = x_1 \cdots x_n$, bits and
values of $A$ read as $0$ and $1$. Then
$\mathsf{P}^A \subseteq \mathsf{ALG}\text{-}\mathsf{PF}^{*\tilde A}$. Here $\tilde A$ is the oracle
that answers a bitstring encoding a list $(y_1, \dots, y_n)$ of integers with
$\tilde A_n(y_1, \dots, y_n)$, and every other bitstring with $0$; the polynomial-time oracle
computations of $\mathsf{ALG}\text{-}\mathsf{PF}^{*\tilde A}$ receive these integers whole and run
in time polynomial in the length of their input together with the queries and answers so far.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 2.3 (2), Section 2). -/
public theorem_wanted pWithOracle_subset_algpfStarWithOracle (A : List Bool → Bool)
    (Aext : (n : ℕ) → MvPolynomial (Fin n) ℤ) (hAext : IsPolynomialFamily Aext)
    (hext : ExtendsUnderProjection Aext A) :
    PWithOracle A ⊆ ALGPFStarWithOracle (familyOracle Aext)

/-- **NP relative to an oracle lies in ALG-PF relative to its extension.** Let $A$ be an oracle, a
function from bitstrings to booleans, and let $(\tilde A_n)$ be a polynomial family extending $A$
under projection: polynomials with integer coefficients, $\tilde A_n$ in $n$ variables, of total
degree at most $p(n)$ for a polynomial $p$, with $\tilde A_{n+1}(0, x_1, \dots, x_n) = A(x)$ for
every bitstring $x = x_1 \cdots x_n$, bits and values of $A$ read as $0$ and $1$. Then
$\mathsf{NP}^A \subseteq \mathsf{ALG}\text{-}\mathsf{PF}^{\tilde A}$. Here $\tilde A$ is the oracle
that answers a bitstring encoding a list $(y_1, \dots, y_n)$ of integers with
$\tilde A_n(y_1, \dots, y_n)$, and every other bitstring with $0$; the polynomial-time oracle
computations of $\mathsf{ALG}\text{-}\mathsf{PF}^{\tilde A}$ receive these integers whole and run in
time polynomial in the length of their input together with the queries and answers so far.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 2.3 (2), Section 2). -/
public theorem_wanted npWithOracle_subset_algpfWithOracle (A : List Bool → Bool)
    (Aext : (n : ℕ) → MvPolynomial (Fin n) ℤ) (hAext : IsPolynomialFamily Aext)
    (hext : ExtendsUnderProjection Aext A) :
    NPWithOracle A ⊆ ALGPFWithOracle (familyOracle Aext)

/-- **Self-algebrizing oracles are consistent with both axioms.** Every self-algebrizing oracle $A$,
a function from bitstrings to booleans (some polynomial family $(\tilde A_n)$, of total degree at
most $p(n)$ for a polynomial $p$, and with $F(n, y_1, \dots, y_n) = \tilde A_n(y_1, \dots, y_n)$ in
$\mathsf{FP}^A$, has $\tilde A_{n+1}(0, x_1, \dots, x_n) = A(x)$ for every bitstring
$x = x_1 \cdots x_n$, bits and values of $A$ read as $0$ and $1$), is consistent with $\mathrm{ACT}$
and with $\mathrm{ACT}^*$: $\mathsf{NP}^A = \mathsf{ALG}\text{-}\mathsf{PF}^A$ and
$\mathsf{P}^A = \mathsf{ALG}\text{-}\mathsf{PF}^{*A}$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 2.3 (3), Section 2). -/
public theorem_wanted consistentWithACT_and_consistentWithACTStar_of_isSelfAlgebrizing
    (A : List Bool → Bool) (hA : IsSelfAlgebrizing A) :
    ConsistentWithACT A ∧ ConsistentWithACTStar A

/-- **Fortnow's self-algebrizing encodings.** For every language $L$, a function from bitstrings to
booleans, there is a self-algebrizing oracle $A$ with $A \in \mathsf{PSPACE}^L$ and
$L \in \mathsf{P}^A$. Here $A$ is self-algebrizing when some sequence $(\tilde A_n)$ of polynomials
with integer coefficients, of total degree at most $p(n)$ for a polynomial $p$, and with
$F(n, y_1, \dots, y_n) = \tilde A_n(y_1, \dots, y_n)$ in $\mathsf{FP}^A$, has
$\tilde A_{n+1}(0, x_1, \dots, x_n) = A(x)$ for every bitstring $x = x_1 \cdots x_n$, bits and
values of $A$ read as $0$ and $1$; and $\mathsf{PSPACE}^L$ is polynomial space with oracle $L$,
whose queries are polynomially long.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 2.4, Section 2). -/
public theorem_wanted exists_isSelfAlgebrizing_mem_pspaceWithOracle (L : DecisionProblem) :
    ∃ A : List Bool → Bool, IsSelfAlgebrizing A ∧ A ∈ PSPACEWithOracle L ∧ L ∈ PWithOracle A

/-- **Interactive proofs capture polynomial space relative to ACT-consistent oracles.** For every
oracle $O$, a function from bitstrings to booleans, that is consistent with $\mathrm{ACT}$
($\mathsf{NP}^O = \mathsf{ALG}\text{-}\mathsf{PF}^O$), $\mathsf{PSPACE}^O = \mathsf{IP}^O$. Here the
verifier of $\mathsf{IP}^O$ computes its messages and its decision in polynomial time with oracle
$O$, and the provers are arbitrary functions.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 3.1, Section 3). -/
public theorem_wanted pspaceWithOracle_eq_ipWithOracle_of_consistentWithACT
    (O : List Bool → Bool) (hO : ConsistentWithACT O) :
    PSPACEWithOracle O = IPWithOracle O

/-- **MA-EXP lacks polynomial-size circuits relative to ACT-consistent oracles.** For every oracle
$O$, a function from bitstrings to booleans, that is consistent with $\mathrm{ACT}$
($\mathsf{NP}^O = \mathsf{ALG}\text{-}\mathsf{PF}^O$),
$\mathsf{MA}\text{-}\mathsf{EXP}^O \not\subseteq \mathsf{P}^O/\mathrm{poly}$: some decision problem
with a Merlin–Arthur protocol whose verifier runs in exponential time with oracle $O$ is not decided
by any polynomial-time computation with oracle $O$ and polynomially long advice.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 3.2 (1), Section 3). -/
public theorem_wanted not_maexpWithOracle_subset_ppolyWithOracle_of_consistentWithACT
    (O : List Bool → Bool) (hO : ConsistentWithACT O) :
    ¬ MAEXPWithOracle O ⊆ PPolyWithOracle O

/-- **PP lacks circuits of fixed polynomial size relative to ACT∗-consistent oracles.** For every
oracle $O$, a function from bitstrings to booleans, that is consistent with $\mathrm{ACT}^*$
($\mathsf{P}^O = \mathsf{ALG}\text{-}\mathsf{PF}^{*O}$), and every natural number $k$,
$\mathsf{PP}^O \not\subseteq \mathrm{SIZE}^O(n^k)$: some decision problem in $\mathsf{PP}^O$ has,
for infinitely many input lengths $n$, no Boolean oracle circuit with oracle $O$ of size at most
$n^k$ computing it on $\{0,1\}^n$. The size of a Boolean oracle circuit is its number of gates plus
its number of wires; its gates are input variables, constants, negations, conjunctions and
disjunctions of two gates, and oracle gates applying $O$ to the values of a list of gates, where a
reference to a gate that does not come earlier reads false.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 3.2 (2), Section 3). -/
public theorem_wanted not_ppWithOracle_subset_sizeWithOracle_of_consistentWithACTStar
    (O : List Bool → Bool) (hO : ConsistentWithACTStar O) (k : ℕ) :
    ¬ PPWithOracle O ⊆ SIZEWithOracle O (fun n => n ^ k)

/-- **Promise-MA lacks circuits of fixed polynomial size relative to ACT∗-consistent oracles.** For
every oracle $O$, a function from bitstrings to booleans, that is consistent with $\mathrm{ACT}^*$
($\mathsf{P}^O = \mathsf{ALG}\text{-}\mathsf{PF}^{*O}$), and every natural number $k$,
promise-$\mathsf{MA}^O \not\subseteq \mathrm{SIZE}^O(n^k)$: some promise problem
$(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ in promise-$\mathsf{MA}^O$ has, for infinitely many input
lengths $n$, no Boolean oracle circuit with oracle $O$ of size at most $n^k$ that outputs true on
the inputs of length $n$ in $\Pi_{\mathrm{yes}}$ and false on those in $\Pi_{\mathrm{no}}$. The size
of a Boolean oracle circuit is its number of gates plus its number of wires; its gates are input
variables, constants, negations, conjunctions and disjunctions of two gates, and oracle gates
applying $O$ to the values of a list of gates, where a reference to a gate that does not come
earlier reads false.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 3.2 (3), Section 3). -/
public theorem_wanted
    exists_maPromiseWithOracle_not_hasOracleCircuitsOfSize_of_consistentWithACTStar
    (O : List Bool → Bool) (hO : ConsistentWithACTStar O) (k : ℕ) :
    ∃ Yes No : Set (List Bool), MAPromiseWithOracle O Yes No ∧
      ¬ HasOracleCircuitsOfSize O (fun n => n ^ k) Yes No

/-- **NEXP with polynomial-length queries lies in MIP relative to ACT∗-consistent oracles.** For
every oracle $O$, a function from bitstrings to booleans, that is consistent with $\mathrm{ACT}^*$
($\mathsf{P}^O = \mathsf{ALG}\text{-}\mathsf{PF}^{*O}$),
$\mathsf{NEXP}^O[\mathrm{poly}] \subseteq \mathsf{MIP}^O$: every decision problem decided by a
nondeterministic exponential-time machine that asks $O$ only polynomially long queries has a
two-prover interactive proof whose verifier computes its messages and its decision in polynomial
time with oracle $O$.

Source: Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 3.2 (4), Section 3). -/
public theorem_wanted nexpWithOraclePolyQueries_subset_mipWithOracle_of_consistentWithACTStar
    (O : List Bool → Bool) (hO : ConsistentWithACTStar O) :
    NEXPWithOraclePolyQueries O ⊆ MIPWithOracle O

end Cslib.Complexity.ArithmeticCheckability
