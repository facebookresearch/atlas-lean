# When irreducible elements are exactly the primes

Let $R$ be a principal ideal domain and $p\in R$. Then $p$ is irreducible exactly when it is prime.

Here irreducibility means that $p$ is not a unit and that every factorization $p=xy$ has a unit factor. Primality means
that $p$ is nonzero, is not a unit, and satisfies $p\mid xy\Rightarrow p\mid x$ or
$p\mid y$ for all $x,y\in R$.

## Remarks

[irreducible_iff_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Prime/Defs.lean#L168 "irreducible_iff_prime") proves this for a commutative monoid with zero, cancellation of nonzero factors and the decomposition property: if $a\mid bc$, then $a=uv$ for some $u\mid b$ and $v\mid c$.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, corollary on irreducibles in a PID](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L552-L567).
- Pinned formal statement: [irreducible_iff_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Prime/Defs.lean#L168 "irreducible_iff_prime").
- Judson, Integral Domains, Exercise 5 (lines 1360–1367), asks about the reverse implication. [Pinned text](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L1360-L1367).
- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), 2013/14, Chapter 8, p. 69, opening discussion immediately before Proposition and Definition 8.1, for the equivalence in a PID and the prime-to-irreducible direction in any integral domain.
