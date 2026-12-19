# The left shift is a derivation for Hurwitz multiplication

Let $k$ be a commutative ring with identity, $A$ a commutative $k$-algebra, and $H(A)$ its Hurwitz series algebra. Define $D$ by $(Da)_n=a_{n+1}$ for $n\geq0$. Then $D$ is $k$-linear and satisfies

$$
D(a\star b)=D(a)\star b+a\star D(b)\qquad (a,b\in H(A)).
$$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)

## Proof depends on

- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)
- [Pascal's rule for binomial coefficients](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/choose-succ-int.md)
- [Coefficients of a Hurwitz product with a shifted factor](coefficients-of-a-hurwitz-product-with-a-shifted-factor.md)

## Expansion

The [shifted-factor coefficient formula](coefficients-of-a-hurwitz-product-with-a-shifted-factor.md) gives the coefficients of the two terms on the right of the Leibniz identity, using commutativity for the term with the shift on the first factor. The proof still needs to reindex those sums, combine the interior terms by Pascal's rule, and match the two endpoint terms with the degree-$n+1$ coefficient of $a\star b$. The $k$-linearity of the shift must also be checked coefficientwise.

## Sources

- S. Zheng, [*Interlacing, integrals of Hurwitz series and differential equations*](https://arxiv.org/pdf/2208.07697v1), *Colloquium Mathematicum* **178** (2025), no. 2, 131–155, DOI `10.4064/cm9423-2-2025`. Locators in arXiv:2208.07697v1: §2, p. 3, immediately after equation (1), for the differential algebra over $k$.
- W. F. Keigher and V. R. Srinivasan, [*Linear Differential Equations and Hurwitz Series*](https://arxiv.org/pdf/1103.0170v1), *Banach Center Publications* **94** (2011), 205–213, DOI `10.4064/bc94-0-13`, §1, p. 206, for the ordinary shift derivation.
