# Monic polynomials keep their degree under coefficient maps

Let $R$ and $S$ be semirings with identity, not necessarily commutative, with $0\ne 1$ in $S$.
Let $f:R\to S$ be a unital semiring homomorphism and $P\in R[X]$ a monic polynomial.
Applying $f$ to each coefficient of $P$ gives a polynomial in $S[X]$ of the same natural
degree as $P$. The natural degree is the largest index of a nonzero coefficient, with
value zero for the zero polynomial. No injectivity assumption on $f$ is needed.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/Algebra/Polynomial/Monic.lean`, `Polynomial.Monic.natDegree_map`.
