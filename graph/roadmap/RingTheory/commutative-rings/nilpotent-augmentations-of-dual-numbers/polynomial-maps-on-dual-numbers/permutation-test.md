# The derivative test for a permutation of the dual numbers

Let $R$ be a **finite** commutative ring with identity, as assumed in §4 of the source, and let $D=R[T]/(T^2)$ with $\varepsilon=T\bmod T^2$. A polynomial $f=f_0+\varepsilon f_1$ with $f_0,f_1\in R[X]$ induces a bijection $D\to D$ if and only if both of the following hold:

1. Evaluation of $f_0$ is a bijection $R\to R$.
2. For every $a\in R$, the formal derivative $f_0'(a)$ is a unit of $R$.

There is no restriction on $f_1$. Let $B$ count the pairs of functions $(U,V)$ on $R$ for which $U$ is bijective, $V$ is unit-valued, and $U=[h]_R$, $V=[h']_R$ for **one** polynomial $h\in R[X]$. If $\mathcal F(R)$ is the set of functions $R\to R$ induced by polynomials over $R$, the number of distinct bijections $D\to D$ induced by polynomials over $D$ is $B\,|\mathcal F(R)|$.

## Depends on

- [Coordinate polynomials over the dual numbers](coordinate-polynomials.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Evaluation in the two coordinates of a dual number](evaluation-in-two-coordinates.md)
- [Three value tables determine a polynomial function on dual numbers](three-value-tables.md)
- Theorem 4.1 (v4, p. 8) uses the evaluation rule on each fiber of $D\to R$. A nonunit of the finite ring is a zero divisor: a nonzero annihilator of $f_0^{\prime}(a)$ would give distinct inputs with the same image. Conversely, bijectivity on $R$ fixes the ordinary coordinate of a preimage, and a unit derivative makes multiplication on its infinitesimal coordinate bijective.
- [An injective map from a finite set to itself is surjective](../../../../SetTheory/finite-sets/injective-self-map-finite-set-surjective.md), for passing from injectivity of a self-map of a finite set to bijectivity.
- For Corollary 4.4 (v4, p. 9), the three value tables determine the induced map; the third can be any polynomial function independently of the realizable first two.

## Expansion

Formalize the finite-ring permutation test and the resulting count in Al-Ezeh–Al-Maktry–Frisch, Theorem 4.1 and Corollary 4.4 (v4, pp. 8–9).

## Related results

- [Exact first-order evaluation at a square-zero increment](https://github.com/facebookresearch/atlas-lean/blob/86a493501a39fe130054f2ceb467f8e79288ed8c/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/evaluating-polynomials-at-nilpotent-increments/square-zero-increment.md)
- [A dual number has zero scalar coefficient exactly when the infinitesimal divides it](https://github.com/facebookresearch/atlas-lean/blob/1c23c151221c626587a0d8ae3e69de270de5f3df/graph/roadmap/RingTheory/commutative-rings/nilpotent-augmentations-of-dual-numbers/the-augmentation-ideal-of-the-dual-numbers/zero-scalar-coefficient.md)
- [Permutation polynomial over a finite field](../../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial.md)

## Sources

- Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, [*Polynomial functions on rings of dual numbers over residue class rings of the integers*](https://doi.org/10.1515/ms-2021-0039), *Mathematica Slovaca* 71 (2021), no. 5, 1063–1088. Read as [arXiv:1910.00238v4](https://arxiv.org/abs/1910.00238v4); locators refer to that version: §4, opening paragraph and Theorem 4.1, p. 8, and Corollary 4.4, p. 9.
