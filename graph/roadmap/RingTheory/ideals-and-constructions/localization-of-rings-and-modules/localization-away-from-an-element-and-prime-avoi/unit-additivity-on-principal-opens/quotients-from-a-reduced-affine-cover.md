# Unit-additive quotients from a reduced affine cover

Let $R$ be a commutative ring with identity whose nilradical is zero. Suppose that $X=\operatorname{Spec}R$, with structure sheaf $\mathcal O_X$, has an affine open cover $\mathcal C$ such that $\mathcal O_X(U)$ is unit-additive for each $U\in\mathcal C$. A ring is unit-additive when the sum of two units is invertible or nilpotent.

There is a finite family of ideals $I_1,\ldots,I_s$ of $R$ such that

- $I_j+I_k=R$ for distinct indices $j,k$;
- $\bigcap_{j=1}^s I_j=(0)$;
- each quotient $R/I_j$ is unit-additive.

## Depends on

- [Unit-additive rings](unit-additive-rings.md)
- [Nilradical of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md)
- [Schemes and their affine charts](../../../../../AlgebraicGeometry/schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md)
- [A ringed space](../../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/ringed-space.md) — section rings.
- [Comaximal ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/comaximal-ideals.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Unit tests on a finite principal refinement](finite-principal-refinement.md) — a finite family of denominators and the test on each chart.
- [Prime ideals of a localization](../../localization-of-ideals-and-submodules/localization-prime-correspondence.md) — the primes disjoint from the denominators.
- [Units are exactly the elements outside all maximal ideals](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md) — the maximal ideal test for invertibility.
- [The nilradical is the intersection of the prime ideals](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical-intersection-of-primes.md) — the intersection criterion.
- [Chinese remainder theorem for pairwise comaximal ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md) — the isomorphism given by the residue maps.
- [Tests for unit-additivity with one unit](tests-with-one-unit.md) — the criterion for nonzero quotient rings.

## Expansion

State the partition of the finite set of denominators by the behavior of $u-1$ for global units $u$. Account explicitly for empty principal opens. Include disjointness and closed-set descriptions of the resulting pieces of the spectrum. Link the localization comparison for each quotient and the local tests for invertibility and nilpotence on a principal cover.

## Sources

- Neil Epstein, *Fundamental algebraic sets and locally unit-additive rings*, *Journal of Pure and Applied Algebra* **229** (2025), no. 11, article 108112; [arXiv:2502.20544v2](https://arxiv.org/abs/2502.20544v2), proof of Theorem 3.6, (3) ⇒ (1), pp. 8–10, specifically the ideals $I_j$ on p. 9 and their intersection and quotient rings on p. 10.
