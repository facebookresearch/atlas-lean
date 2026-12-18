# Pointwise dominance of polynomials over the natural numbers is undecidable

Let $\mathbb N=\{0,1,2,\ldots\}$. There is no algorithm that takes $n\in\mathbb N$ and two polynomials $P,Q\in\mathbb N[X_1,\ldots,X_n]$ and decides whether

$$
\forall\,a\in\mathbb N^n,\qquad P(a)\ge Q(a).
$$

The comparison is between values, not coefficients. The input gives the common number of variables and a finite list of monomials for each polynomial. Both polynomials may be constant, including zero. When $n=0$, the comparison at the empty tuple is the comparison of the two constants. Undecidability concerns a single algorithm for all inputs, not each fixed $n$.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Inputs of Hilbert's tenth problem](h10-input.md) for the list of monomials of each polynomial, with natural coefficients given directly
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem over the natural numbers is undecidable](h10-over-the-natural-numbers.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../computability/decidable-and-recognizable-predicates/not.md)

## Sources

- A. Azevedo de Amorim, M. Gaboardi, E. J. Gallego Arias and J. Hsu, *Really Natural Linear Indexed Type Checking*, [IFL 2014](https://doi.org/10.1145/2746325.2746335) (not read; unverified). The version read is [arXiv:1503.04522v1](https://arxiv.org/pdf/1503.04522v1), 2015, §7, p. 8, Lemma 9 and its proof, for the pointwise inequality and the reduction from Hilbert's tenth problem.
