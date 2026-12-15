# An order isomorphism preserves the multiplicity of a prime factor

Let $M$ and $N$ be commutative unique factorization monoids with zero, and work in their respective monoids of associate classes. For a class $a$, let $D(a)$ be its divisors ordered by divisibility. Suppose $m$ is a class for $M$, $n$ is a nonzero class for $N$, and $p$ is an entry of the normalized factor multiset of $m$. For every order isomorphism $d:D(m)\to D(n)$ one has

$$v_p(m)=v_{d(p)}(n),$$

where $v_a(b)$ denotes the extended multiplicity of $a$ in $b$, the supremum in $\mathbb N\cup\{\infty\}$ of all $j\ge0$ with $a^j\mid b$ (infinite if every power divides). The divisor on the right is the image of the specified factor on the left.

## Sources

- C. D. Godsil, [*An Introduction to the Moebius Function*](https://arxiv.org/pdf/1803.06664v1), arXiv:1803.06664v1 (2018), §3, p. 5, for the integer model in which the chain attached to a prime records its exponent. The equality for extended multiplicities under an arbitrary divisor-interval order isomorphism is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [emultiplicity_prime_eq_emultiplicity_image_by_factor_orderIso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ChainOfDivisors.lean#L327 "emultiplicity_prime_eq_emultiplicity_image_by_factor_orderIso").
