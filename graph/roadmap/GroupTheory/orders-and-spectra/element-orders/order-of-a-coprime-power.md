# A coprime power preserves the order of a monoid element

Let $M$ be a monoid, $y\in M$ and $m$ a natural number, possibly zero. Write $o(y)$ for the [order of $y$](order-of-an-element.md): the least positive integer $d$ such that $y^d=1$, or $0$ if no such integer exists.

If $\gcd(o(y),m)=1$, then

$$
o(y^m)=o(y).
$$

Neither finiteness nor commutativity of $M$ is required. For infinite order the hypothesis reads $\gcd(0,m)=1$, so only $m=1$ qualifies. For $m=0$ it requires $o(y)=1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib.GroupTheory.OrderOfElement`: [Nat.Coprime.orderOf_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L423-L426 "Nat.Coprime.orderOf_pow"), with [orderOf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L174-L180 "orderOf") for the zero convention.
