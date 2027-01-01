# Reconstructing a polynomial from its normalized factors

Let $k$ be a field with decidable equality and $P\in k[X]$. Write $L(P)$ for its leading
coefficient and $N(P)$ for the multiset of its monic irreducible factors, counted with
multiplicity. Then

$$
L(P)\prod_{g\in N(P)}g=P.
$$

A constant polynomial has no factors in this multiset, so the product is $1$. This includes
$P=0$, for which $L(P)=0$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/Algebra/Polynomial/FieldDivision.lean`, `Polynomial.leadingCoeff_mul_prod_normalizedFactors`.
