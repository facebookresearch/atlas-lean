# Cyclic groups

Cyclic groups and their subgroups. The standard facts about cyclic groups are Mathlib declarations, linked below.

The subgroups of a finite cyclic group are described by the divisors of its order. Let $G$ be cyclic of order $n$ with generator $g$. For each positive divisor $d$ of $n$, the subgroup $\langle g^{n/d} \rangle$ has order $d$, since $g^{n/d}$ has order $n/\gcd(n, n/d) = d$ ([`orderOf_pow'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/OrderOfElement.lean#L400 "orderOf_pow'"), with [`Nat.card_zpowers`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/ZMod/QuotientGroup.lean#L160 "Nat.card_zpowers") for the order of a cyclic subgroup). Every subgroup of $G$ is $\langle g^k \rangle$ for some integer $k$ ([`Subgroup.exists_zpowers_eq_of_zpowers_eq_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L492 "Subgroup.exists_zpowers_eq_of_zpowers_eq_top")), and two subgroups are equal exactly when their orders are, while one lies in another exactly when its order divides the other's ([`IsCyclic.subgroup_eq_iff_card_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L1006 "IsCyclic.subgroup_eq_iff_card_eq"), [`IsCyclic.subgroup_le_iff_card_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L985 "IsCyclic.subgroup_le_iff_card_dvd")). Since every subgroup has order dividing $n$ by [Lagrange's theorem](../lagrange-theorem.md), $d \mapsto \langle g^{n/d} \rangle$ is an inclusion-preserving bijection from the positive divisors of $n$, ordered by divisibility, onto the subgroups of $G$ (assembled from the declarations above; Milne, *Group Theory*, v4.01, Example 1.16 and p. 44, gives the classification of cyclic groups and the order of $g^m$).

- [Cyclic group](cyclic-group.md)
- [A group of prime order is cyclic](group-of-prime-order-is-cyclic.md)
- [Finite subgroups of a cyclic group are determined by their orders](finite-subgroups-of-cyclic-group-determined-by-order.md)
- [A direct product of two groups is cyclic exactly when the factors are cyclic and their orders, taken to be $0$ when infinite, are coprime](product-of-groups-is-cyclic-iff-coprime-cyclic.md)
- [A finite subgroup of the units of an integral domain is cyclic](finite-subgroup-of-units-of-domain-is-cyclic.md)

- [An exponent test for a cyclic group](an-exponent-test-for-a-cyclic-group.md)
- [The exponent of any cyclic group](the-exponent-of-any-cyclic-group.md)

## In Mathlib

- [Every cyclic group is commutative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic/Basic.lean#L58 "IsCyclic.isMulCommutative")
- [Every subgroup of a cyclic group is cyclic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean#L174 "Subgroup.isCyclic")
- [Cyclic groups of the same order are isomorphic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L612 "mulEquivOfCyclicCardEq")
- [A finite group with at most $n$ solutions of $x^n = 1$ for every $n \ge 1$ is cyclic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L144 "isCyclic_of_card_pow_eq_one_le")
- [A group whose quotient by its centre is cyclic is commutative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L218 "isMulCommutative_of_isCyclic_quotient_center_self")
