# The Betti number determines which free abelian quotients exist and are unique

Let $G$ be a finitely generated group, with abelianization $G^{\mathrm{ab}} \cong \mathbb{Z}^r \oplus T$ for a finite abelian group $T$; the integer $r = b(G)$ is the first Betti number of $G$. For every integer $k \ge 0$:

1. $G$ has a normal subgroup $H$ with $G/H \cong \mathbb{Z}^k$ if and only if $b(G) \ge k$;
2. $G$ has exactly one normal subgroup $H$ with $G/H \cong \mathbb{Z}^k$ if and only if $k=0$ or $b(G) = k$. For $k=0$ the only such subgroup is $G$.

In particular, a finitely generated group with first Betti number $1$ has exactly one normal subgroup with quotient isomorphic to $\mathbb{Z}$.

## Depends on

- [First Betti number of a group](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md)

## Proof depends on

None.

## Proof sketch

Every surjection onto $\mathbb{Z}^k$ factors through the torsion-free quotient $\mathbb{Z}^{b(G)}$ of the abelianization. For positive $k=b(G)$ it has trivial kernel there; for $0<k<b(G)$ different choices of coordinate projections have different kernels. The rank-zero quotient is trivial and always has a unique kernel.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008; locators follow [arXiv:1509.05879v2](https://arxiv.org/abs/1509.05879v2) (Lemma 2.1, stated there as straightforward, and the definitions before it in Section 2; for part (2) the source overlooks the case $k=0$).
