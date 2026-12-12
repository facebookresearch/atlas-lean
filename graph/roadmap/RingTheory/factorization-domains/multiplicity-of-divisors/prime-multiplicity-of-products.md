# Extended multiplicity of a prime in a product

Let $M$ be a commutative monoid with an absorbing zero, with cancellation by every nonzero element. Let $p\in M$ be prime: it is a nonzero nonunit, and whenever it divides a product it divides at least one factor. For any $a,b\in M$,

$$v_p(ab)=v_p(a)+v_p(b).$$

The sum is in the extended natural numbers, where adding infinity gives infinity. Neither factor is required to be nonzero, and unique factorization of $M$ is not assumed.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), §1.3, (1.3), pp. 10–11, for integer inputs and an integer prime, including the extension at zero. The multiplicative monoid at the pin need not come from the integers or from a ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [emultiplicity_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Multiplicity.lean#L762 "emultiplicity_mul").
