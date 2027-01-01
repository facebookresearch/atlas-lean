# Adjoining zero to a group

For a group $G$, the disjoint union of $G$ and a new element $0$ is a group with zero: a monoid with zero in which $0\ne1$ and every nonzero element has a two-sided inverse. Old elements multiply and invert as in $G$, the original identity remains $1$, any product with $0$ is $0$, and $0^{-1}=0$. Division is multiplication by the inverse; integer powers extend natural powers by inversion at negative exponents, with zeroth power $1$ even for $0$.

## Idea

The old group can be recovered without a chosen name for its copy: the units of the enlarged object are precisely that copy, with their original multiplication.

Sources:

- [Mathlib, `WithZero.instGroupWithZero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L303 "WithZero.instGroupWithZero").
- [Mathlib, `WithZero.unitsWithZeroEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L312 "WithZero.unitsWithZeroEquiv").

## Statements

- [A group extended by an absorbing element](a-group-extended-by-an-absorbing-element.md)
- [Recovering a group as the units after adjoining zero](recovering-a-group-as-the-units-after-adjoining.md) — This identifies exactly what the adjoining construction preserves: its unit group recovers the original group.
- [Adjoining an absorbing zero to a monoid](adjoining-an-absorbing-zero-to-a-monoid.md): the multiplication and identity require only a monoid, not inverses.
- [Products equal to an adjoined zero](products-equal-to-an-adjoined-zero.md): the zero-product implication needs only a binary operation.
