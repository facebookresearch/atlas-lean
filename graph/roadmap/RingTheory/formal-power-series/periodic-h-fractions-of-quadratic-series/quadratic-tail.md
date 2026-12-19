# The transformed quadratic equation for an H-fraction tail

Let $K$ be a field. Take $A,B,C\in K[x]$ with $A\ne 0$, $B(0)=1$, $C(0)=0$ and $C\ne 0$, and let $F\in K[[x]]$ solve $A+BF+CF^2=0$. Write $k$ for the least exponent of a nonzero coefficient of $A$ and $a=[x^k]A$. Let $D$ be the truncation below degree $k+2$ of $-ax^k/F$, where the quotient cancels the initial power of $x$ before inverting the remaining unit.

Use the following transformed triple, initially written in $K(x)$:

$$
\begin{aligned}
A'&=\frac{-AD^2/a+BDx^k-Cax^{2k}}{x^{2k+2}},\\
B'&=\frac{2AD}{ax^k}-B,\\
C'&=-Ax^2/a.
\end{aligned}
$$

Then $A',B',C'$ belong to $K[x]$, with $B'(0)=1$, $C'(0)=0$ and $C'\ne0$. The first H-fraction step has the form

$$
F=\frac{-ax^k}{D-x^{k+2}G},\qquad A'+B'G+C'G^2=0
$$

for a series $G\in K[[x]]$, with $D(0)=1$ and $\deg D\le k+1$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Order of a formal power series](../units-order-and-completion/order-of-a-power-series.md)
- [Units of the power series ring](../units-order-and-completion/unit-criterion.md)
- [Hankel continued fraction of a formal power series](hankel-fraction.md)
- [Coefficients of the truncation of a formal power series](../units-order-and-completion/coefficients-of-a-truncation.md)
- [Fraction classes of an integral domain form a field](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)

## Proof depends on

- [Existence and uniqueness of the H-fraction](existence-and-uniqueness.md)
- [Order of a product of formal power series](../units-order-and-completion/order-of-a-product.md)
- [The remaining factor of a nonzero series over a field is a unit](../units-order-and-completion/unit-after-removing-the-initial-power.md)
- [Divisibility of a series by a power of the variable](../units-order-and-completion/divisibility-by-a-power-of-the-variable.md)
- [Divisibility of a polynomial by a power of the variable](polynomial-divisibility-by-a-monomial.md)
- [The degree of a truncation is less than the cutoff](../units-order-and-completion/degree-of-a-truncation.md)

## Expansion

Determine the initial coefficient from the equation without dividing by two. Justify the cancellation before truncation, then translate vanishing of the low series coefficients into exact polynomial division in the three formulas. Keep $k=0$ and the possibility $A'=0$.

## Sources

- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://irma.math.unistra.fr/~guoniu/papers/p94hfrac.pdf), author's manuscript of 22 August 2016, listed with the published article ([publication list, entry 94](https://irma.math.unistra.fr/~guoniu/papers/index_year.html)), Algorithm 3.1, Steps 1–4 and (3.2)–(3.5), pp. 9–10, for the formulas; Lemma 3.2, (3.6)–(3.9), pp. 10–11, for polynomiality, normalization and the equation, all at $\delta=2$. For $k=0$ see also Example (i.1), p. 16, first row of the table.
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://arxiv.org/pdf/1406.1593v1), arXiv:1406.1593v1, Algorithm 3.1, p. 9, and Lemma 3.2, p. 10, at $\delta=2$.
