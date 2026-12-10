# Bézout’s identity for a greatest common divisor

Let $R$ be a commutative integral domain equipped with gcds, and suppose every finitely
generated ideal is principal. Given $a,b\in R$, there are coefficients $s,t\in R$ with

$$
as+bt=\gcd(a,b).
$$

The gcd on the right is the chosen gcd of $a$ and $b$. Neither $a$ nor $b$ is required
to be nonzero.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, Exercise 12(b), for nonzero elements of a PID](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L1549-L1556).
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 5.1, for nonzero Gaussian integers.
- Pinned formal statement: [exists_gcd_eq_mul_add_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L473 "exists_gcd_eq_mul_add_mul").
