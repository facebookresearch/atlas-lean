# The base group of K ∗ ℤ for K with finite abelianization

For a property $\mathcal{P}$ of groups, a group $G$ is $\mathcal{P}$-by-$\mathbb{Z}$ if it has a normal subgroup $H$ with property $\mathcal{P}$ and $G/H \cong \mathbb{Z}$. Let $K$ be a group with finite abelianization. Then the free product $K \ast \mathbb{Z}$ has exactly one normal subgroup with quotient isomorphic to $\mathbb{Z}$, and the following are equivalent:

1. $K \ast \mathbb{Z}$ is finitely generated-by-$\mathbb{Z}$;
2. $K \ast \mathbb{Z}$ is finitely presented-by-$\mathbb{Z}$;
3. $K \ast \mathbb{Z}$ is abelian-by-$\mathbb{Z}$;
4. $K \ast \mathbb{Z}$ is finite-by-$\mathbb{Z}$;
5. $K \ast \mathbb{Z}$ is free-by-$\mathbb{Z}$;
6. $K$ is trivial.

## Depends on

- [Free product](../../../free-groups/free-products/free-product.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md)
- [Abelian group](../../../group-basics/abelian-group.md)

- [The free product of a group with the integers is a semidirect product of infinitely many copies](free-product-with-infinite-cyclic-group-as-semidirect-product.md)

## Proof depends on

- [Nielsen–Schreier theorem](../../../free-groups/free-groups-and-actions-on-trees/nielsen-schreier-theorem.md)

## Proof sketch

Every homomorphism to $\mathbb{Z}$ kills $K$, since $K$ has finite abelianization. Any surjection must send the cyclic generator to $1$ or $-1$, so all surjections have the same kernel, even if $K$ is not finitely generated. By the shift decomposition the kernel is a free product of copies of $K$ over all integers. If $K$ is nontrivial, finite sets involve only finitely many factors, and nontrivial elements from different factors do not commute. In particular the kernel is neither finitely generated, finitely presented, abelian nor finite. If it were free then its subgroup $K$ would be free by Nielsen–Schreier, inconsistent with nontriviality and finite abelianization. When $K$ is trivial the common kernel is trivial.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008; locators follow [arXiv:1509.05879v2](https://arxiv.org/abs/1509.05879v2) (Corollary 5.2 with its proof).
