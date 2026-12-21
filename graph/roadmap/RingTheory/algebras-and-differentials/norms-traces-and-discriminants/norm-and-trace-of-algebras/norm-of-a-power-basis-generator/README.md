# Computing the norm of a power-basis generator

Let $R$ be a commutative ring with identity and $S$ a unital $R$-algebra. Suppose $\alpha\in S$ gives a power basis: the family $(\alpha^j)_{0\le j<d}$ is an $R$-basis of $S$. Write $\alpha^d=\sum_{i<d}c_i\alpha^i$ in this basis. Its minimal polynomial is $m(X)=X^d-\sum_{i<d}c_iX^i$; for a nonzero coefficient ring this is the unique monic degree-$d$ polynomial vanishing at $\alpha$.

The norm of $\alpha$, defined by the determinant of multiplication by $\alpha$ on $S$, is

$$N_{S/R}(\alpha)=(-1)^d\,m(0)\quad\text{in } R.$$

The sign uses the size of the power basis. Neither a field of coefficients nor a splitting hypothesis is required.

## Idea

The companion matrix of multiplication by the generator connects its norm with the constant term of its minimal polynomial. Complete splitting and Bézout separability give different hypotheses for expressing that norm as a product.

Related reading: [Norm of an element of an algebra](../algebra-norm.md), [Norm as a product over the embeddings of a separable extension](../norm-product-of-embeddings.md).

## Statements

- [The norm of a power-basis generator from the constant coefficient](signed-constant-coefficient.md)
- [The norm of a power-basis generator from roots counted with multiplicity](product-of-roots.md) — reads the constant term from the roots counted with multiplicity.
- [The norm of a separable power-basis generator from algebra maps](product-over-algebra-maps.md) — uses separability to index the product by distinct algebra maps.
