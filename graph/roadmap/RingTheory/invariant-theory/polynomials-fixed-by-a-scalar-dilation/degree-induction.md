# Induction on polynomial degree

Let $R$ be a semiring with identity, not necessarily commutative. On $R[X]$ the relation

$$
p\prec q\quad\Longleftrightarrow\quad \deg p<\deg q
$$

is well founded. Here $\deg 0=\bot$, below all natural numbers. In induction with this relation, the hypothesis at $q$ ranges over all polynomials of strictly smaller degree.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.degree_lt_wf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Operations.lean#L41 "Polynomial.degree_lt_wf").
