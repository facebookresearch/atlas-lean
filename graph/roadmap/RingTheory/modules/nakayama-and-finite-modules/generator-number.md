# The minimum number of generators over a local ring

Let $M$ be a finitely generated module over a commutative local ring $A$ with maximal ideal
$\mathfrak m$ and residue field $k$. Write $\mu_A(M)$ for the smallest size of a generating
family of $M$. Then

$$
\mu_A(M)=\dim_k(M/\mathfrak m M).
$$

No nonzero-module assumption is required.

## Remarks

The submodule formulation [IsLocalRing.spanFinrank_eq_finrank_quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/SpanRankOperations.lean#L74 "IsLocalRing.spanFinrank_eq_finrank_quotient") applies to a finitely generated submodule $N$
of any $A$-module. Its quotient is $N/\mathfrak m N$, using the product inside $N$
itself; it does not use $N\cap\mathfrak m M$ inside an ambient module $M$. Taking the
whole module as $N$ gives the formula above.

## Sources

- Yankı Lekili, [*Local rings: Nakayama’s lemma*](https://lekili.duckdns.org/teaching/calg/lec19.pdf), Lecture 19, Proposition 6.17 and the definition of the generator number preceding it, p. 84.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, Exercise 10.16, p. 62, asks for the criterion relating minimal generating sets to bases modulo the maximal ideal; the solution on p. 193 proves it.
