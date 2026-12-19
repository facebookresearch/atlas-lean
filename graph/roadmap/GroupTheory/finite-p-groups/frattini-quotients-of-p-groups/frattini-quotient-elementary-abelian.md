# The Frattini quotient of a finite p-group is elementary abelian

Let $p$ be a prime and $G$ a finite $p$-group. Then $G/\Phi(G)$ is elementary abelian: it is abelian and every element has $p$th power $1$. Thus it carries its natural vector-space structure over $\mathbb F_p$, including the zero-dimensional case when $G=1$.

## Depends on

- [Frattini subgroup](frattini-subgroup.md)
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md)
- [Elementary abelian subgroups](../../extensions-and-cohomology/ranks-in-elementary-abelian-extensions/is-elementary-abelian.md)

## Proof depends on

- [Frattini subgroup](frattini-subgroup.md), for $\Phi(G)$ as the intersection of the maximal subgroups of $G$
- [A subgroup whose index is the smallest prime factor of the group order is normal](../../permutation-groups/group-actions/index-smallest-prime-factor-subgroup-is-normal.md),
  for the normality of a maximal subgroup, whose index $p$ is the only prime dividing $|G|$
- [A group of prime order is cyclic](../../group-basics/cyclic-groups/group-of-prime-order-is-cyclic.md), for the
  quotient of $G$ by a maximal subgroup

The proof follows Craven's proof of his Proposition 2.24 (p. 12): every maximal subgroup $M$ of $G$ is normal of
index $p$, so $G/M$ is cyclic of order $p$; hence $M$ contains every commutator and every $p$th power of an
element of $G$, and so does the intersection $\Phi(G)$ of all of them. That a maximal subgroup of a finite
$p$-group has index $p$ is Mathlib's `IsPGroup.isCoatom_iff_index_eq_prime`, for nilpotent $p$-groups, with
`IsPGroup.isNilpotent` for the nilpotence of finite $p$-groups, both in `Mathlib.GroupTheory.Nilpotent`.

## Sources

- David A. Craven, *The Theory of p-Groups*, Hilary Term 2008, [author-hosted notes](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/pgroups.pdf), Proposition 2.24.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsPGroup.isCoatom_iff_index_eq_prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1049 "IsPGroup.isCoatom_iff_index_eq_prime") and [`IsPGroup.isNilpotent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1077 "IsPGroup.isNilpotent"), in `Mathlib.GroupTheory.Nilpotent`.
