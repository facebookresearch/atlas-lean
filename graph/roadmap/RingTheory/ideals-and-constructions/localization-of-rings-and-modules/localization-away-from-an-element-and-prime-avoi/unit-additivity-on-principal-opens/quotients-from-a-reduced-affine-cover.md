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
- [Every proper ideal of a commutative ring lies in a maximal ideal](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md) and [every maximal ideal is prime](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md): comaximality from disjoint zero loci.
- [The radical of an ideal is the intersection of the prime ideals containing it](../../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md): the ideals $I_j$ as radicals of the defining ideals of the pieces.
- [Ideals of a quotient ring correspond to ideals containing the kernel](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/correspondence-theorem-for-ideals-of-a-quotient.md): maximal ideals of $R/I_j$.
- A set of primes is closed in the Zariski topology exactly when it is the set of primes containing some ideal (Mathlib, `PrimeSpectrum.isClosed_iff_zeroLocus_ideal`), and each $D(f)$ is open (Mathlib, `PrimeSpectrum.isOpen_basicOpen`).
- A union of open sets is open (Mathlib, `isOpen_iUnion`), and a set is closed exactly when its complement is open (Mathlib, `isClosed_compl_iff`): each piece $Y_C$ is open as a union of basic opens, and closed as the complement of the union of the other pieces.
- An element of a finite product of monoids is a unit exactly when each coordinate is (Mathlib, `Pi.isUnit_iff`), applied to the tuple $(v,1,\ldots,1)$; a multiplicative isomorphism preserves and reflects units (Mathlib, `MulEquiv.isUnit_map`), applied to the Chinese remainder isomorphism.

## Expansion

- Formalize the unit-additive quotients from a reduced affine cover.

## Sources

- Neil Epstein, *Fundamental algebraic sets and locally unit-additive rings*, *Journal of Pure and Applied Algebra* **229** (2025), no. 11, article 108112; [arXiv:2502.20544v2](https://arxiv.org/abs/2502.20544v2), proof of Theorem 3.6, (3) ⇒ (1), pp. 8–10, specifically the ideals $I_j$ on p. 9 and their intersection and quotient rings on p. 10.
