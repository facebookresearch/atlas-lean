# The order of a permutation of a finite set is the least common multiple of its cycle lengths

Let $X$ be a finite set and let $\sigma$ be a permutation of $X$. Its *cycle type* is the multiset of the numbers of points moved by the [cycles](cycle.md) in the [decomposition of $\sigma$ into disjoint cycles](disjoint-cycle-decomposition.md); fixed points contribute nothing to it. Then the [order](../../../orders-and-spectra/element-orders/order-of-an-element.md) of $\sigma$ in the [symmetric group](../../../automorphisms/automorphism-groups/symmetric-group.md) of $X$ is the least common multiple of the cycle type of $\sigma$. For $\sigma$ the identity the cycle type is empty, and the least common multiple of the empty multiset is $1$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, p. 66, for $X = \{1, \dots, n\}$ with $n$ a natural number: if $\sigma$ is the product of disjoint cycles of lengths $r, s, \dots, u$, then $\sigma$ has order $\operatorname{lcm}(r, s, \dots, u)$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Equiv.Perm.lcm_cycleType`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Perm/Cycle/Type.lean#L174 "Equiv.Perm.lcm_cycleType"), in `Mathlib.GroupTheory.Perm.Cycle.Type`.
