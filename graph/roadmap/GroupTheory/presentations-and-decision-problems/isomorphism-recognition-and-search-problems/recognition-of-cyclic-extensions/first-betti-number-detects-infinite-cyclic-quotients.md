# The first Betti number detects infinite cyclic quotients and their uniqueness

A finitely generated group maps onto $\mathbb Z$ exactly when its first Betti number is at least $1$, and it has exactly one normal subgroup with quotient $\mathbb Z$ exactly when its first Betti number equals $1$.

**Lemma (Cavallo, Delgado, Kahrobaei and Ventura).** Fix a [finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md) $G$ and write $b(G)$ for its [first Betti number](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md). Then:

1. $G$ has a [normal subgroup](../../../group-basics/normal-subgroup.md) $H$ with [quotient](../../../group-basics/quotient-group.md) $G/H \cong \mathbb Z$ if and only if $b(G) \ge 1$;
2. $G$ has exactly one normal subgroup $H$ with $G/H \cong \mathbb Z$ if and only if $b(G) = 1$.

## Depends on

- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [First Betti number of a group](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md)

## Proof depends on

- [Homomorphisms to abelian groups factor through the abelianization](homomorphisms-to-abelian-groups-factor-through-the-abelianization.md): homomorphisms onto $\mathbb Z$ correspond to those of $G^{\mathrm{ab}}$.
- [Fundamental theorem of finitely generated abelian groups, invariant factor form](../../../abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-free-prod-direct-sum-invariant-fac.md): $G^{\mathrm{ab}} \cong \mathbb Z^{b(G)}$ plus a finite group.
- [First isomorphism theorem for groups](../../../group-basics/first-isomorphism-groups.md): normal subgroups with quotient $\mathbb Z$ are the kernels of homomorphisms onto $\mathbb Z$.
- [A group is finitely generated exactly when it is a quotient of a free group on a finite set](../../../free-groups/reduced-words-and-normal-forms/finitely-generated-iff-quotient-of-free-group.md): $G^{\mathrm{ab}}$ is finitely generated.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008 (not read; unverified); read in arXiv:1509.05879v2, whose numbering and pages are used here: Lemma 2.1, the case $k = 1$ (Section 2, pp. 3–4).
