# Two nested binomial coefficients reduce to a single binomial sum

For every pair of positive integers $m,n$, there are unique integers $g_1,\ldots,g_{mn}$ for which

$$\binom{\binom{x}{m}}{n}=\sum_{k=1}^{mn}g_k\binom{x}{k}$$

holds for every $x\in\mathbb Z$. With these same coefficients, the identity holds for every $x$ in every commutative binomial ring with identity, with each $g_k$ acting by integer scalar multiplication in the additive group.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)

## Proof depends on

- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)
- [Rationalization embeds a binomial ring with its binomial operations](binomial-ring-rationalization.md)

## Sources

- Q. Xantcha, *Polynomiality*, Stockholm University, Research Reports in Mathematics 2009:2 (2009), https://www2.math.su.se/reports/2009/2/2009-2.pdf, Chapter 1, §6, equation (1.3) and Theorem 5, p. 17.
