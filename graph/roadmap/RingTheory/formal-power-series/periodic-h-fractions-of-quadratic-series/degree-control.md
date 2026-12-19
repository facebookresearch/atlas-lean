# Degree control for the next polynomial triple

Let $K$ be a field. Take $A,B,C\in K[x]$ with $A\ne 0$, $B(0)=1$, $C(0)=0$ and $C\ne 0$, and let $F\in K[[x]]$ solve $A+BF+CF^2=0$. Write $k$ for the least exponent of a nonzero coefficient of $A$ and $a=[x^k]A$. Let $D$ be the truncation below degree $k+2$ of $-ax^k/F$, where the quotient cancels the initial power of $x$ before inverting the remaining unit.

Use the following transformed triple, initially written in $K(x)$:

$$
\begin{aligned}
A'&=\frac{-AD^2/a+BDx^k-Cax^{2k}}{x^{2k+2}},\\
B'&=\frac{2AD}{ax^k}-B,\\
C'&=-Ax^2/a.
\end{aligned}
$$

For a triple of polynomials define

$$
d(P,Q,S)=\max\{\deg P,\deg Q-1,\deg S-2\},
$$

where $\deg 0=-1$ and the subtractions are in the integers. The transformed polynomials satisfy $d(A',B',C')\le d(A,B,C)$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Order of a formal power series](../units-order-and-completion/order-of-a-power-series.md)
- [Units of the power series ring](../units-order-and-completion/unit-criterion.md)
- [Fraction classes of an integral domain form a field](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Coefficients of the truncation of a formal power series](../units-order-and-completion/coefficients-of-a-truncation.md)
- [The transformed quadratic equation for an H-fraction tail](quadratic-tail.md)

## Proof depends on

- [The degree of a truncation is less than the cutoff](../units-order-and-completion/degree-of-a-truncation.md)
- [Divisibility of a polynomial by a power of the variable](polynomial-divisibility-by-a-monomial.md)

## Sources

- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://irma.math.unistra.fr/~guoniu/papers/p94hfrac.pdf), author's manuscript of 22 August 2016, listed with the published article ([publication list, entry 94](https://irma.math.unistra.fr/~guoniu/papers/index_year.html)), Definition 2.1, p. 5, for the degree of zero; Algorithm 3.1, p. 10, and Lemma 3.2, (3.8), p. 11; (3.10), p. 12, at $\delta=2$.
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://arxiv.org/pdf/1406.1593v1), arXiv:1406.1593v1, Algorithm 3.1, p. 9, and Lemma 3.2, p. 10, at $\delta=2$.
