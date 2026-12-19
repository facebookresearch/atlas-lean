# Hankel continued fraction of a formal power series

Let $K$ be a field and $F\in K[[x]]$. A **Hankel continued fraction**, or **H-fraction**, is a super continued fraction with parameter $2$. Start with $F_0=F$. At each nonzero tail $F_j$ record a triple $(v_j,k_j,u_{j+1})$ with $v_j\in K\setminus\{0\}$, $k_j$ a nonnegative integer, and $u_{j+1}\in K[x]$ zero or of degree at most $k_j$. The next tail $F_{j+1}\in K[[x]]$ satisfies

$$
F_j=\frac{v_jx^{k_j}}{1+xu_{j+1}(x)-x^{k_j+2}F_{j+1}}.
$$

The denominator is inverted in $K[[x]]$. At a zero tail there is no further triple, so the zero series has the empty expansion.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Order of a formal power series](../units-order-and-completion/order-of-a-power-series.md)
- [Units of the power series ring](../units-order-and-completion/unit-criterion.md)

## Sources

- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://irma.math.unistra.fr/~guoniu/papers/p94hfrac.pdf), author's manuscript of 22 August 2016, listed with the published article ([publication list, entry 94](https://irma.math.unistra.fr/~guoniu/papers/index_year.html)), §1, p. 1, for the field; Definition 2.1 and (2.1), p. 5, with $\delta=2$; the proof of Theorem 2.1(i), p. 6, for the tail formula; Algorithm 3.3, Step 2, p. 12, and the empty output in the proof of Theorem 1.1(i), p. 13.
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://arxiv.org/pdf/1406.1593v1), arXiv:1406.1593v1, Definition 2.1 and (2.1), p. 5, and the proof of Theorem 2.1(i), p. 6; Algorithm 3.3, p. 11, and the zero case on p. 12.
