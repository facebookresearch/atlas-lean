# Division by a nonconstant polynomial lowers degree

Let $F$ be a field, and let $p,q\in F[X]$ with $p\ne 0$ and $\deg q>0$. If $h$ is the quotient in Euclidean division of $p$ by $q$, then

$$
\deg h<\deg p.
$$

The quotient may be zero, with degree $\bot$ below every natural number. There is no requirement that $q$ divide $p$ exactly.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.degree_div_lt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L400 "Polynomial.degree_div_lt").
