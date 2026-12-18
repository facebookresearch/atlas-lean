# Unique factorization in a commutative monoid with zero

Let $M$ be a commutative monoid with zero. It is a *unique factorization monoid* when the following three conditions hold:

- Multiplication by each nonzero element is cancellable.
- The relation $a\prec b$ defined by $a\ne 0$ and $b=ac$ for some nonunit $c$ is well-founded.
- An element is irreducible if and only if it is prime.

Here an irreducible element is a nonunit for which every factorization into two factors has a unit factor. An element $p\in M$ is prime if it is a nonzero nonunit and, for all $a,b\in M$, $p\mid ab$ implies $p\mid a$ or $p\mid b$.

## Sources

- Mathlib, [`UniqueFactorizationMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Defs.lean#L129-L134), [`IsCancelMulZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L99-L101) with [`IsLeftCancelMulZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L47-L50), [`DvdNotUnit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Divisibility.lean#L63-L66), [`Irreducible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Irreducible/Defs.lean#L45-L49) and [`Prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Prime/Defs.lean#L43-L44).
