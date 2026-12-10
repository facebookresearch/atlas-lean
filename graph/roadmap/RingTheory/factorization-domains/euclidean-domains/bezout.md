# Bézout’s identity for a greatest common divisor

Let $a$ and $b$ be nonzero elements of a principal ideal domain $R$, and choose a greatest common divisor $d$ of $a$ and $b$. There are $s,t\in R$ such that

$$
as+bt=d.
$$

## Remarks

With a chosen gcd operation, [exists_gcd_eq_mul_add_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L473 "exists_gcd_eq_mul_add_mul") allows arbitrary $a,b$ in a commutative Bézout domain, where each finitely generated ideal is principal.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, Exercise 12(b), for nonzero elements of a PID](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L1549-L1556).
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 5.1, for nonzero Gaussian integers.
- Pinned formal statement: [exists_gcd_eq_mul_add_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L473 "exists_gcd_eq_mul_add_mul").
