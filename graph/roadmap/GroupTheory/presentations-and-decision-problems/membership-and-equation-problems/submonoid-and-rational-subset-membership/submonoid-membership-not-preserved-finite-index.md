# Decidability of submonoid membership does not pass to finite extensions

There are a group $G$ and a finite-index subgroup $\widetilde G \le G$ such that submonoid membership is decidable in $\widetilde G$ but undecidable in $G$.

There exist a group $G$ and a finite-index subgroup $\widetilde G \le G$ such that the submonoid membership problem is decidable in $\widetilde G$ and undecidable in $G$ (Corollary 3.2 of the source). Concretely $G = L \times H$ and $\widetilde G = L \times \mathbb{Z}^d$, where $L = (\mathbb{Z}/2\mathbb{Z}) \wr \mathbb{Z}^2$ is the two-dimensional lamplighter group, $H$ is a finitely generated virtually abelian group from Shafrir's construction, and $\mathbb{Z}^d$ is a finite-index subgroup of $H$.

The source proves (Theorem 3.1) that, for a prime $p$, submonoid membership is decidable in every group $\mathcal{Y} \rtimes \mathbb{Z}^n$ with $\mathcal{Y}$ a finitely presented module over $\mathbb{F}_p[X_1^{\pm}, \dots, X_n^{\pm}]$, the $i$-th generator of $\mathbb{Z}^n$ acting on $\mathcal{Y}$ as multiplication by $X_i$; this includes the lamplighter groups $(\mathbb{Z}/p\mathbb{Z}) \wr \mathbb{Z}^n$ (take $\mathcal{Y} = \mathbb{F}_p[X_1^{\pm}, \dots, X_n^{\pm}]$), which gives decidability in $\widetilde G$.

## Depends on

- [Submonoid membership problem](submonoid-membership-problem.md)
- [Group](../../../group-basics/group.md)
- [Restricted wreath product](../../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A fixed rational subset of the two-dimensional lamplighter group with undecidable membership](rational-subset-membership-lamplighter-z-squared.md)
- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Abelian group](../../../group-basics/abelian-group.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Index of a subgroup](../../../group-basics/cosets-index-and-normality/subgroup-index.md)
- [Semidirect product of groups](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md)
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)

## Expansion

- Prove Shafrir's reduction: for every group $L$ and every fixed rational subset $S$ of $L$ there are a [finitely generated](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md) group $H$ with an [abelian](../../../group-basics/abelian-group.md) subgroup of finite index and a fixed finitely generated submonoid of $L \times H$ such that membership in $S$ reduces to membership in that submonoid (used without proof in Dong, 2025, arXiv:2409.07077v4, before Corollary 3.2, citing Shafrir, Theorem 8.1).
- Prove that a finitely generated group $H$ with an abelian subgroup of finite index has a [subgroup](../../../group-basics/subgroup.md) of finite [index](../../../group-basics/cosets-index-and-normality/subgroup-index.md) isomorphic to $\mathbb Z^d$ for some $d \ge 0$ (stated without proof in Dong, 2025, arXiv:2409.07077v4, proof of Corollary 3.2).
- Prove that $L \times \mathbb Z^d$ is isomorphic to the [semidirect product](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) $\mathcal Y \rtimes \mathbb Z^{d+2}$, where $\mathcal Y = \mathbb F_2[X_1^{\pm}, \dots, X_{d+2}^{\pm}] / \sum_{i=3}^{d+2} \mathbb F_2[X_1^{\pm}, \dots, X_{d+2}^{\pm}] (X_i - 1)$ and the $i$-th generator of $\mathbb Z^{d+2}$ acts as multiplication by $X_i$ (Dong, 2025, arXiv:2409.07077v4, proof of Corollary 3.2).
- Prove that for a [prime](../../../../NumberTheory/primes-primality/prime-number.md) $p$ and a finitely presented module $\mathcal Y$ over $\mathbb F_p[X_1^{\pm}, \dots, X_n^{\pm}]$, on which the $i$-th generator of $\mathbb Z^n$ acts as multiplication by $X_i$, the submonoid membership problem of $\mathcal Y \rtimes \mathbb Z^n$ is decidable (Dong, 2025, arXiv:2409.07077v4, Theorem 3.1).

## Sources

- R. Dong, "Submonoid membership in n-dimensional lamplighter groups and S-unit equations", in 52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025), Leibniz International Proceedings in Informatics 334 (2025), article 154, https://doi.org/10.4230/LIPIcs.ICALP.2025.154; read in arXiv:2409.07077v4, whose numbering is used here (Theorem 3.1 and Corollary 3.2 of arXiv:2409.07077v4).
- arXiv:2409.07077v4 (2025), read; published as R. Dong, *Submonoid membership in n-dimensional lamplighter groups and S-unit equations*, ICALP 2025, LIPIcs 334 (2025). The step locators follow the arXiv version.
