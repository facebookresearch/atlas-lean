# Units and irreducible cluster variables

For a geometric-type seed $(y,C)$ with $m$ extended variables and $n$ mutable ones, mutation at $1\le k\le n$ changes the matrix by exchange-matrix mutation and replaces $y_k$ by $y'_k$ satisfying

$$y_k y'_k=\prod_{i:c_{ik}>0}y_i^{c_{ik}}+\prod_{i:c_{ik}<0}y_i^{-c_{ik}}.$$

The products use all rows; an empty product is $1$. The other variables stay unchanged. Inverting a designated subset of the frozen variables in the coefficient ring is different from inverting the mutable variables in the Laurent ring of a seed. The first two results concern the cluster algebra, not that larger Laurent ring; the following lemmas also use its seed Laurent rings. The last three, one of which is a statement about the Laurent ring, are supporting lemmas for the first two results.

- [Units of a cluster algebra with partially inverted coefficients](units-from-inverted-coefficients.md)
- [Irreducibility of mutable cluster variables](irreducibility-of-mutable-variables.md)
- [Units of the seed Laurent ring](seed-laurent-ring-units.md)
- [Laurent monomial forms of factors of a mutable variable](laurent-monomial-factors.md)
- [Mutation at another mutable position eliminates that position's exponent](mutation-eliminates-other-exponents.md)
- [A one-variable monomial factor is a unit in the original ring](one-variable-factor-is-a-unit.md)
- [The two monomials in a connected exchange relation are distinct](distinct-exchange-monomials.md)
- [A positive power of an exchange binomial has multiple Laurent terms](exchange-power-laurent-terms.md)
- [A common unit monomial has zero exponent at the mutated position](unit-monomials-across-mutation.md)

## Sources

- C. Geiß, B. Leclerc and J. Schröer, [*Factorial cluster algebras*](https://doi.org/10.4171/dm/396), *Documenta Mathematica* **18** (2013), 249–274. Locators refer to the authors’ [arXiv:1110.1199v4](https://arxiv.org/pdf/1110.1199v4): §1.2, pp. 2–3, especially exchange relation (1), and §1.8, Theorem 1.3, p. 5.
