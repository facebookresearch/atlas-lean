# When irreducible elements are exactly the primes

Let $M$ be a commutative monoid with zero. Assume that nonzero factors can be
cancelled and that divisors of products decompose: whenever $a\mid bc$, there exist
$u\mid b$ and $v\mid c$ with $a=uv$. For every $p\in M$, irreducibility is equivalent
to primality.

Irreducibility means $p$ is not a unit and each factorization $p=xy$ has a unit
factor. Primality means $p$ is a nonzero nonunit and, for every $x,y\in M$,
$p\mid xy$ implies that $p\mid x$ or $p\mid y$. No addition on $M$ is assumed.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [Integral Domains, corollary on irreducibles in a PID](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L552-L567): the irreducible-to-prime implication for a principal ideal domain.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [Integral Domains, Exercise 5](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L1360-L1367): asks about the converse in an integral domain; it does not supply a proof.
- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), 2013/14 course notes, PDF of April 2, 2026, Chapter 8, p. 69, opening discussion before Proposition and Definition 8.1: both directions in a PID and the prime-to-irreducible direction in any integral domain, not the general monoid equivalence.
- Pinned formal statement: [irreducible_iff_prime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Prime/Defs.lean#L168 "irreducible_iff_prime").
