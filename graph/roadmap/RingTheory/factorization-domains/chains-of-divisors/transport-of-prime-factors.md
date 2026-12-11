# Order isomorphisms of divisor intervals carry prime factors to primes

Let $M$ and $N$ be commutative unique factorization monoids with zero, and work in their respective monoids of associate classes. For a class $a$, let $D(a)$ be its divisors ordered by divisibility. Let $m$ be a class for $M$, let $n$ be a nonzero class for $N$, and let $p$ occur in the multiset of normalized factors of $m$. Given an order isomorphism $d:D(m)\to D(n)$, the divisor $d(p)$ is prime in the monoid of associate classes of $N$.

The isomorphism is a bijection preserving and reflecting divisibility; it is not assumed to preserve multiplication.

## Sources

- C. D. Godsil, [*An Introduction to the Moebius Function*](https://arxiv.org/pdf/1803.06664v1), arXiv:1803.06664v1 (2018), §3, p. 5, for the prime-indexed chain decomposition of an integer divisor lattice. The transport assertion for two possibly different monoids is the pinned theorem.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.1, p. 2, for the integer prime-divisor test.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [map_prime_of_factor_orderIso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ChainOfDivisors.lean#L280 "map_prime_of_factor_orderIso").
