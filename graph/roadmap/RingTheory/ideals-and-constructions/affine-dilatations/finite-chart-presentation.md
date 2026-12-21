# Relations for a chart on a finitely generated ideal

Let $I=(a_1,\ldots,a_n)$ be an ideal of a commutative ring $R$ with identity, where $n\ge1$, and set $a=a_1$. There is a surjective $R$-algebra map

$$
D=R[Y_2,\ldots,Y_n]/(aY_i-a_i\mid 2\le i\le n)\;\longrightarrow\; R[I/a]
$$

that sends $Y_i$ to $a_i/a$. Its kernel consists exactly of those classes in $D$ killed by some power of $a$. Thus the relations displayed in the source of this map are not assumed to give an isomorphism for arbitrary generators.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Saturation of a submodule at a submonoid](../localization-of-rings-and-modules/localization-of-ideals-and-submodules/localized-at.md)
- [Affine dilatation ring](ring.md)
- [The fraction g / a in an affine dilatation ring](div-elem.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

- [An affine chart of the coordinate ideal](coordinate-chart-presentation.md)
- [Changing the base ring of an affine blowup chart](base-change-of-charts.md)
- [Fractions representing elements of an affine blowup chart](chart-fractions.md)

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 0G8S](https://stacks.math.columbia.edu/tag/0G8S), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the presentation and its kernel, with the coordinate example and change of rings used in the proof.
