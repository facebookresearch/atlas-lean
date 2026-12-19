# Existence and uniqueness of the H-fraction

For a field $K$ and each formal power series $F\in K[[x]]$, there is exactly one H-fraction expansion of $F$. This means uniqueness of the successive triples, stopping at the first zero tail, with no entries for $F=0$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Order of a formal power series](../units-order-and-completion/order-of-a-power-series.md)
- [Units of the power series ring](../units-order-and-completion/unit-criterion.md)
- [Hankel continued fraction of a formal power series](hankel-fraction.md)

## Proof depends on

- [The remaining factor of a nonzero series over a field is a unit](../units-order-and-completion/unit-after-removing-the-initial-power.md)
- [Coefficients of the truncation of a formal power series](../units-order-and-completion/coefficients-of-a-truncation.md)
- [The degree of a truncation is less than the cutoff](../units-order-and-completion/degree-of-a-truncation.md)
- [Divisibility of a series by a power of the variable](../units-order-and-completion/divisibility-by-a-power-of-the-variable.md), over the given field: for $k=\operatorname{ord}F$ write $F=x^kU$. Identify the quotient by $[x^i]U=[x^{i+k}]F$ for every $i\ge0$ (coefficient shift under multiplication by $x^k$).
- [Power series over a domain form a domain](../units-order-and-completion/power-series-over-a-domain.md)

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PowerSeries.coeff_X_pow_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L380-L381), for the shifted coefficients over a semiring.
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://irma.math.unistra.fr/~guoniu/papers/p94hfrac.pdf), author's manuscript of 22 August 2016, listed with the published article ([publication list, entry 94](https://irma.math.unistra.fr/~guoniu/papers/index_year.html)), §1, p. 1; Theorem 2.1(i) and its proof, p. 6, specialized to $\delta=2$; the empty expansion on p. 13.
- Guo-Niu Han, [*Hankel continued fraction and its applications*](https://arxiv.org/pdf/1406.1593v1), arXiv:1406.1593v1, Theorem 2.1(i), pp. 5–6, and the zero case on p. 12.
