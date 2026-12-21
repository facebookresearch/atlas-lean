# Distinct factors control the degrees in a polynomial sum

Let $k$ be a field with decidable equality, and let nonzero polynomials $a,b,c\in k[X]$ satisfy $a+b+c=0$ and $\gcd(a,b)=1$ up to units. Write $D$ for the degree of the product of the distinct monic irreducible factors of $abc$. Then either $\deg(a)+1,\deg(b)+1,\deg(c)+1$ are all at most $D$, or all three formal derivatives vanish.

Source: Mathlib, [MasonStothers, line 54](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/FLT/MasonStothers.lean#L54 "Polynomial.abc").
