# Sum of the degrees of the normalized factors of a polynomial

Let $k$ be a field with decidable equality. For $P\in k[X]$, let $N(P)$ be the multiset of
monic irreducible factors of $P$, counted with multiplicity. Write $d(P)$ for the largest
index of a nonzero coefficient, with $d(0)=0$. Then

$$
\sum_{g\in N(P)} d(g)=d(P).
$$

For every constant polynomial, including zero, $N(P)$ is empty and the sum is zero.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/Algebra/Polynomial/FieldDivision.lean`, `Polynomial.sum_natDegree_normalizedFactors`.
