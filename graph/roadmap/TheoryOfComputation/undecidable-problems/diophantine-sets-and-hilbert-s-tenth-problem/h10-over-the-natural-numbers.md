# Hilbert's tenth problem over the natural numbers is undecidable

Let $\mathbb N=\{0,1,2,\ldots\}$. No algorithm decides, given $n\in\mathbb N$ and a polynomial $f\in\mathbb Z[X_1,\ldots,X_n]$, whether

$$
\exists\,a\in\mathbb N^n,\qquad f(a)=0.
$$

The number of variables is part of the input. The coefficients are signed integers, but the unknowns range only over natural numbers. Use a finite list of monomials, each given by its $n$ exponents and its coefficient, with integers coded by a fixed computable bijection with $\mathbb N$ whose inverse is computable. Constant polynomials, including zero, are allowed. For $n=0$ the only tuple is the empty tuple, so the question is whether the constant is zero.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Inputs of Hilbert's tenth problem](h10-input.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some multi-stack machine has an undecidable halting set](../../computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [The halting set of a multi-stack machine is r.e](../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/re-pred-tm2-halts-on.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](dprm-theorem.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, [*On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics*](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36), FSTTCS 2021, §3.1, p. 36:6, paragraph before Definition 2, for integer coefficients and solutions in $\mathbb N$.
- D. Larchey-Wendling and Y. Forster, [*Hilbert's Tenth Problem in Coq (Extended Version)*](https://arxiv.org/pdf/2003.04604v5), Logical Methods in Computer Science 18(1), 2022, Figure 1 (p. 35:3) and Theorem 7.4 (p. 35:20), for undecidability by reduction from halting in the formulation with two natural-coefficient polynomials equated. Their Theorem 8.3 (p. 35:21) gives the Diophantine representation for relations recognized by Minsky machines.
