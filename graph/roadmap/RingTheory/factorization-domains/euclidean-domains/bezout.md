# Bézout’s identity for a greatest common divisor

Let $R$ be a commutative integral domain equipped with a choice of gcds, and suppose
every finitely generated ideal in $R$ is principal. For each $a,b\in R$ there are
coefficients $s,t\in R$ such that

$$
\gcd(a,b)=as+bt.
$$

The equality is with the chosen gcd, not just an associate of it. There is no
nonzero-input hypothesis.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [Integral Domains, Exercise 12(b)](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L1549-L1556): nonzero elements of a PID; the exercise does not state the result for all pairs in a Bézout domain.
- Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/math5230f12/handouts/Zinotes.pdf), PDF of August 29, 2012, Theorem 5.1, p. 9: an arbitrary gcd of two nonzero Gaussian integers.
- Pinned formal statement: [exists_gcd_eq_mul_add_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L473 "exists_gcd_eq_mul_add_mul").
