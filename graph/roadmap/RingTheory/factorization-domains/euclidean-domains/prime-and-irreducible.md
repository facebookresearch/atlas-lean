# When irreducible elements are exactly the primes

Let $M$ be a commutative monoid with zero in which multiplication by a nonzero element
can be cancelled. Assume the following decomposition property: whenever $a\mid bc$, there
are factors $u\mid b$ and $v\mid c$ satisfying $a=uv$.

For $p\in M$, irreducibility is equivalent to primality. Here irreducibility means that
$p$ is not a unit and that every factorization $p=xy$ has a unit factor. Primality means
that $p$ is nonzero, is not a unit, and satisfies $p\mid xy\Rightarrow p\mid x$ or
$p\mid y$ for all $x,y\in M$.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, corollary on irreducibles in a PID](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L552-L567).
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, Exercise 5, for the reverse implication in a domain](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L1360-L1367).
- Pinned formal statement: [irreducible_iff_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Prime/Defs.lean#L168 "irreducible_iff_prime").
