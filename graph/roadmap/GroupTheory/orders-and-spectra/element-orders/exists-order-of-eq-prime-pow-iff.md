# When the order of a monoid element is a power of a prime

Let $M$ be a monoid with identity $1$, let $x\in M$, and let $p$ be a prime natural number. Write $o(x)$ for the [order of $x$](order-of-an-element.md), the least positive integer $j$ with $x^j=1$ if such an integer exists, and $0$ otherwise.

Then

$$
\bigl(\exists k\in\mathbb N,\ o(x)=p^k\bigr)
\quad\Longleftrightarrow\quad
\bigl(\exists m\in\mathbb N,\ x^{p^m}=1\bigr).
$$

Both exponents may be zero. In particular $p^0=1$ includes the identity element. Neither finiteness nor cancellation in $M$ is assumed.

## Sources

- The Mathlib Community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`exists_orderOf_eq_prime_pow_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L530-L535), with the [monoid assumption](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L47-L50), the [order convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L174-L180) and the [prime assumption](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L513-L514).
