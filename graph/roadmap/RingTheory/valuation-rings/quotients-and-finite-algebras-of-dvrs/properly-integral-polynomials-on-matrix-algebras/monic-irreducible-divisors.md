# Monic irreducible divisors of a nonzero polynomial

Let $k$ be a field with decidable equality, and let $P,g\in k[X]$ with $P\ne 0$.
Take the multiset of irreducible factors of $P$ and divide each factor by its leading
coefficient, retaining repetitions. Then $g$ occurs in this normalized multiset if and only
if $g$ is irreducible, is monic and divides $P$. For a nonzero constant $P$ the multiset
is empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/Algebra/Polynomial/FieldDivision.lean`, `Polynomial.mem_normalizedFactors_iff`.
