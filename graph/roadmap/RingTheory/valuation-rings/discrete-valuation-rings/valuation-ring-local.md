# Valuation rings are local

Let $A$ be a nonzero commutative ring with identity. Suppose that for every pair $a,b\in A$
there is a $c\in A$ such that $ac=b$ or $bc=a$. Then $A$ is local: it has a unique maximal
ideal. The hypothesis is totality of divisibility; it does not require $A$ to be a domain.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, Chapter 26, opening paragraph and Proposition 26.2, p. 157, including the description of the maximal ideal in its proof.

Altman–Kleiman give the valuation-domain case. The pinned statement allows zero divisors.

- Pinned formal statement: [ValuationRing.isLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L270 "ValuationRing.isLocalRing").
- For the valuation-ring predicate in the domain case: [ValuationRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L63 "ValuationRing").
