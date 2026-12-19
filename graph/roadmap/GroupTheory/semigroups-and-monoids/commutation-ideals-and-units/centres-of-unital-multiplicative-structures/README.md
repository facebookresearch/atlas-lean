# Centres of unital multiplicative structures

Let $M$ be a set with a binary multiplication and a two-sided identity $1$. The multiplication need not be associative. The centre is the submonoid of all $z\in M$ satisfying $zx=xz$, $z(xy)=(zx)y$ and $(xy)z=x(yz)$ for every $x,y\in M$. It uses the multiplication and identity of $M$.

## Idea

In an associative monoid, brackets no longer affect the test for centrality: the only remaining question is whether the candidate can pass every other factor without changing the product.

Sources:

- [Mathlib, `Submonoid.center`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Center.lean#L39 "Submonoid.center").
- [Mathlib, `Submonoid.mem_center_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Center.lean#L113 "Submonoid.mem_center_iff").
- [Mathlib, `IsMulCentral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Center.lean#L60 "IsMulCentral").

## Statements

- [The submonoid of central elements](the-submonoid-of-central-elements.md)
- [Testing centrality in an associative monoid](testing-centrality-in-an-associative-monoid.md) — This specializes the centre construction to an associative multiplication, where the two bracket identities are automatic.

## In Mathlib

- [Central elements as a multiplication-closed subset without an identity requirement](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Subsemigroup/Center.lean#L43 "Subsemigroup.center")
- [The underlying set of central elements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Center.lean#L119 "Set.center")
- [An absorbing zero is central](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Center.lean#L25 "Set.zero_mem_center")
- [The centre of the unit group and the units of the centre in a group with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Center.lean#L24 "Subgroup.centerUnitsEquivUnitsCenter")
