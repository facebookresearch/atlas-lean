# Reduction of an edge pair with coprime leading monomials

Let $K$ be a field and let $x_1,\ldots,x_n,y_1,\ldots,y_n$ be indeterminates over $K$. Use lexicographic order with $x_1>\cdots>x_n>y_1>\cdots>y_n$. Write $f_{ab}=x_a y_b-x_b y_a$ for $a<b$ and $S$ for the S-polynomial. Let $G$ be a simple graph on $\{1,\ldots,n\}$ with edges $\{i,j\}$ and $\{k,\ell\}$, where $i<j$, $k<\ell$, $i\ne k$ and $j\ne\ell$. The leading monomials of $f_{ij}$ and $f_{k\ell}$ are relatively prime, and $S(f_{ij},f_{k\ell})$ reduces to zero by the edge minors of $G$. This includes $i=\ell$ or $j=k$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [The two-row minor on a pair of columns](two-row-column-minor.md)
- [Monomial order](../gr-bner-bases/monomial-order.md)
- [S-polynomial without division by leading coefficients](s-polynomial.md)
- [Finite simple graph](../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Binomial edge ideal of a labelled graph](binomial-edge-ideal.md)
- [Division algorithm for multivariate polynomials](../gr-bner-bases/division-algorithm.md)

## Proof depends on

- [Leading term after subtracting a polynomial of smaller leading exponent](leading-term-of-a-difference.md)
- [Leading term of a product without zero divisors](leading-term-of-a-product.md)
- [Division algorithm for multivariate polynomials](../gr-bner-bases/division-algorithm.md)

## Expansion

Supply a standard representation for the coprime pair. Verify that the two products in it have leading monomials at most that of the S-polynomial, including when the edges share a vertex in opposite positions.

## Sources

- Jürgen Herzog, Takayuki Hibi, Freyja Hreinsdóttir, Thomas Kahle and Johannes Rauh, [*Binomial edge ideals and conditional independence statements*](https://doi.org/10.1016/j.aam.2010.01.003), *Advances in Applied Mathematics* **45** (2010), no. 3, 317–333, §1, proof of Theorem 1.1(b) ⇒ (a), p. 319, first case; §2, proof of Theorem 2.1, Second Step, p. 322, for the opposite-endpoint cases and the reduction criterion.
