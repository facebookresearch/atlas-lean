# An affine chart of the coordinate ideal

For a commutative ring $R$ with identity and $n\ge1$, let $P=R[t_1,\ldots,t_n]$ and $I=(t_1,\ldots,t_n)$. In the chart with parameter $t_1$ there is a $P$-algebra isomorphism

$$
P[Y_2,\ldots,Y_n]/(t_1Y_i-t_i\mid 2\le i\le n)\;\longrightarrow\;P[I/t_1].
$$

The class of $Y_i$ goes to the chart element $t_i/t_1$. The parameters $t_i$ here are independent polynomial variables over $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)
- [Affine dilatation ring](ring.md)
- [The fraction g / a in an affine dilatation ring](div-elem.md)

## Proof depends on

- [Generators of an affine dilatation](gen.md)
- [Fractions representing elements of an affine blowup chart](chart-fractions.md)
- [The chart parameter generates the extended ideal](parameter-and-extended-ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Expansion

- Prove that $t_1\cdot(t_i/t_1)=t_i$ in $P[I/t_1]$ for $2\le i\le n$ (used without proof in The Stacks project authors, 2026, Tag 0G8R).
- Prove that $P[Y_2,\ldots,Y_n]/(t_1Y_i-t_i\mid 2\le i\le n)$ has no nonzero element killed by a power of $t_1$ (stated without proof in The Stacks project authors, 2026, Tag 0G8R).
- Prove that the map becomes an isomorphism after inverting $t_1$ (stated without proof in The Stacks project authors, 2026, Tag 0G8R).

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 0G8R](https://stacks.math.columbia.edu/tag/0G8R), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the coordinate-ideal example and its proof suggestions.
