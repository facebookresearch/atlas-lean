# In a nilpotent p-group the maximal subgroups are exactly the subgroups of index p

Let $p$ be a prime and let $G$ be a [nilpotent](../../commutators-and-engel-conditions/nilpotent-group.md) group, not assumed finite, which is a $p$-group: for every $g \in G$ there is a natural number $k$ with $g^{p^k} = 1$. Let $H$ be a subgroup of $G$. Then $H$ is a maximal subgroup of $G$, that is, $H \ne G$ and the only subgroups of $G$ containing $H$ are $H$ and $G$, if and only if the [index](../../group-basics/cosets-index-and-normality/subgroup-index.md) $[G : H]$ equals $p$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsPGroup.isCoatom_iff_index_eq_prime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1049 "IsPGroup.isCoatom_iff_index_eq_prime").
