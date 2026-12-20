# Denominators of algebraic elements

Let $R$ be a commutative ring with identity in which every ideal is principal, and let $S$ be a commutative $R$-algebra with structure map $\iota:R\to S$. For $x\in S$, form the ideal of $R$

$$I_x=\{r\in R : \iota(r)x\text{ is integral over }R\}.$$

The **denominator** $d_R(x)$ is a chosen generator of $I_x$. Equivalently, the ideal used in the definition is the colon of the integral closure of $R$ in $S$, viewed as an $R$-submodule of $S$, by the singleton $\{x\}$. The definition does not assume that $x$ is algebraic or that $R$ is a domain.

## Idea

The possible clearing scalars form an ideal in the coefficient ring. A scalar clears the element precisely when it is a multiple of a generator of that ideal. No normalization of the generator is needed.

Related reading: [The elements integral over a commutative ring form a subalgebra](../algebraic-integers-ring.md).

## Statements

- [An algebra denominator as a generator of a scalar ideal](clearing-ideal-generator.md)
- [A scalar clears an element exactly when its denominator divides the scalar](divisibility-test.md)
- [An algebraic element has nonzero denominator](nonzero-for-algebraic-elements.md)
- [The natural-number denominator in a commutative ring](natural-denominator.md) — over the integers, taking the absolute value removes the choice of sign.

## Sources

- Deepesh Singhal and Yuxin Lin, [*Primes in denominators of algebraic numbers*](https://arxiv.org/pdf/2211.13822v2), arXiv:2211.13822v2 (15 December 2022), §1, pp. 1 and 4.
- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08 (19 July 2020), Proposition 2.6, p. 28.
