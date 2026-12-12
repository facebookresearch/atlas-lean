# Extended multiplicity of a prime in a power

Let $M$ be a commutative monoid with an absorbing zero in which multiplication by a nonzero element is cancellative. For a prime element $p$, any $a\in M$, and any natural number $k$,

$$v_p(a^k)=k\,v_p(a).$$

On the right, $k$ is regarded as an extended natural number; in particular $0\cdot\infty=0$. There is no assumption that $a$ is nonzero or that $k$ is positive.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §1.3, p. 10, the signed prime-power factorization and (1.3) for nonzero integers, with the infinity convention on p. 11. The displayed power identity, including exponent zero in a monoid with zero, is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [emultiplicity_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L781 "emultiplicity_pow").
