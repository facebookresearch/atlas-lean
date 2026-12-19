# Integration by prepending zero in the Hurwitz algebra

Let $A$ be a commutative algebra over a commutative ring $k$ with identity. On $H(A)$ let $P(a_0,a_1,\ldots)=(0,a_0,a_1,\ldots)$ and let $D$ be the left shift. Then $D\circ P$ is the identity, and $P$ is a weight-zero Rota–Baxter operator: it is $k$-linear and

$$
P(a)\star P(b)=P\bigl(a\star P(b)+P(a)\star b\bigr).
$$

Here $H(A)$ consists of all sequences in $A$ with coordinatewise addition and scalar action, $\star$ denotes binomial multiplication, and the identity holds for all $a,b\in H(A)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)
- [Linear map](../../../Algebra/modules/linear-map.md)

## Proof depends on

- [When a section of a derivation satisfies the weight-zero Rota–Baxter identity](multiplicative-image-of-a-section.md)
- [The left shift is a derivation for Hurwitz multiplication](the-shift-derivation.md)
- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)
- [Pascal's rule for binomial coefficients](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/choose-succ-int.md), for the alternative coefficient calculation.

## Sources

- S. Zheng, [*Interlacing, integrals of Hurwitz series and differential equations*](https://arxiv.org/pdf/2208.07697v1), arXiv:2208.07697v1, §2, p. 3, after (1), for the two shifts and their weight-zero structure over a commutative base ring. The proof of Proposition 2.1(d), p. 4, uses the identity on coordinate vectors. These locators refer to the preprint.
- S. Zheng, [*Interlacing, integrals of Hurwitz series and differential equations*](https://doi.org/10.4064/cm9423-2-2025), *Colloquium Mathematicum* **178** (2025), no. 2, 131–155 (not read; unverified).
- M. Rosenkranz, G. Regensburger, L. Tec and B. Buchberger, [*Symbolic Analysis for Boundary Problems: From Rewriting to Parametrized Gröbner Bases*](https://kar.kent.ac.uk/26236/1/sfbbook_final.pdf), in *Numerical and Symbolic Scientific Computing: Progress and Prospects*, Springer, 2012, pp. 273–331, [chapter DOI](https://doi.org/10.1007/978-3-7091-0794-2_13). In the linked copy, Proposition 9 on p. 15 gives the general section criterion. Example 13 on p. 16 gives the Hurwitz construction over fields of arbitrary characteristic, not over arbitrary coefficient rings.
