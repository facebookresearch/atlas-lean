# Degree generators for a power of the variable ideal

Let $A$ be a commutative semiring with identity, $S$ any set, and
$\mathfrak a=(x_i:i\in S)$ in $A[x_i:i\in S]$. For a finitely supported exponent
vector $b:S\to\mathbb N$, let $|b|=\sum_{i\in S}b_i$. For every $n\geq0$,

$$
\mathfrak a^n=(x^b:|b|=n).
$$

These are monomials of coefficient $1$ and total degree exactly $n$. At $n=0$ the
generating family contains the constant monomial $1$, and the power is the unit ideal.
The variable set may be empty and the zero semiring is allowed.

## Sources

- W. Frank Moore, Mark Rogers and Sean Sather-Wagstaff, [*Monomial Ideals and Their Decompositions*](https://ssather.people.clemson.edu/DOCS/monomial-m2.pdf), author version of June 5, 2018, Exercises 1.3.12(c) and A.5.6(c), the positive-power generator rule for finitely many generators over a nonzero commutative ring, applied to the variables; not the arbitrary-variable or zeroth-power statement.
- Pinned formal statement: [MvPolynomial.pow_idealOfVars_eq_span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Ideal.lean#L124 "MvPolynomial.pow_idealOfVars_eq_span").
