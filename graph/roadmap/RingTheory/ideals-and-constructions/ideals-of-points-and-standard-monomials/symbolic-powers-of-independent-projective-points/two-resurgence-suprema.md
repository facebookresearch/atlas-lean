# Resurgence and asymptotic resurgence

Let $k$ be an algebraically closed field of arbitrary characteristic, $N\ge 1$ and $R=k[x_1,\ldots,x_N]$ with its standard grading. For a nonzero proper homogeneous ideal $I$ write $I^r$ for its ordinary power. Use

$$
I^{(m)}=\bigcap_{P\in\operatorname{Ass}_R(R/I)}(I^mR_P\cap R),
$$

where $R_P$ denotes localization at the prime $P$ and each term is contracted to $R$. The **resurgence** and **asymptotic resurgence** are the respective suprema

$$
\begin{aligned}
\rho(I)&=\sup\{m/r:I^{(m)}\not\subseteq I^r\},\\
\rho_a(I)&=\sup\{m/r:I^{(m\ell)}\not\subseteq I^{r\ell}\text{ for all sufficiently large }\ell\}.
\end{aligned}
$$

Here $m,r,\ell$ are positive integers. The threshold for $\ell$ may depend on the fixed pair $(m,r)$.

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Testing membership in a homogeneous ideal by degree](../../../commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [First uniqueness theorem for primary decomposition](../../../noetherian-and-artinian-rings/primary-decomposition/first-uniqueness.md), for the associated primes given by the radicals of the primary components.
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Extension and contraction of ideals along a ring homomorphism](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None; this is a definition.

## Sources

- C. Bocci, S. Cooper, E. Guardo, B. Harbourne, M. Janssen, U. Nagel, A. Seceleanu, A. Van Tuyl and T. Vu, [*The Waldschmidt constant for squarefree monomial ideals*](https://arxiv.org/pdf/1508.00477v2), arXiv:1508.00477v2 (26 May 2016), field convention, p. 3; §2.2 and Definition 2.3, pp. 4–5; both suprema at the start of §7 on p. 17.
- The [arXiv listing](https://arxiv.org/abs/1508.00477) states that the paper is to appear in the *Journal of Algebraic Combinatorics* (arXiv:1508.00477v2, listing read 19 December 2026). Journal edition: [*J. Algebraic Combin.* **44** (2016), no. 4, 875–904](https://doi.org/10.1007/s10801-016-0693-7) (not read; unverified).
