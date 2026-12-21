# Three tests for local unit-additivity

Let $R$ be a commutative ring with identity, allowing the zero ring. A ring is **unit-additive** if every sum of two units is a unit or a nilpotent element. Write $N=\sqrt{(0)}$ for the nilradical of $R$, and let $X=\operatorname{Spec}R$ with structure sheaf $\mathcal O_X$. For $S\subseteq R$, let $(S)$ be the ideal it generates. Write $R[1/f]$ for localization at the powers of $f\in R$.

The following conditions are equivalent:

1. There is a ring isomorphism $R/N\cong\prod_{i=1}^{m} B_i$ for some finite family of unit-additive rings $B_i$.
2. One can choose $S\subseteq R$ with $(S)=R$ such that $R[1/f]$ is unit-additive for each $f\in S$.
3. There are affine open subsets $U_i\subseteq X$ whose union is $X$ and for which each section ring $\mathcal O_X(U_i)$ is unit-additive.

Epstein calls $R$ **locally unit-additive** when it satisfies these equivalent tests. The second test asks for a choice of generators, and the third for a choice of cover.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Unit-additive rings](unit-additive-rings.md)
- [Nilradical of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) — the ring $R/N$. The finite product has coordinatewise operations.
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md) — $(S)=R$ means a finite $R$-linear combination of elements of $S$ equals $1$.
- [Fractions with power denominators](../../../../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/localization-at-powers-of-one-element/fractions-with-power-denominators.md) — the denominators in $R[1/f]$.
- [Schemes and their affine charts](../../../../../AlgebraicGeometry/schemes-and-morphisms/schemes-affine-schemes-and-stalks/schemes-and-their-affine-charts/statement.md) — an affine open is an open subscheme isomorphic to the spectrum of a ring.
- [A ringed space](../../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/ringed-space.md) — the section rings $\mathcal O_X(U_i)$.

## Proof depends on

- [Principal localizations from a product modulo the nilradical](product-localizations.md) — generators with unit-additive localizations.
- [The basic open of a section](../../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/basic-open-of-a-section.md) — the opens $D(f)=\{\mathfrak p\in X:f\notin\mathfrak p\}$.
- [Unit-additivity modulo a nil ideal](unit-additivity-modulo-a-nil-ideal.md) — invariance under reduction of the affine section rings.
- [Unit-additive quotients from a reduced affine cover](quotients-from-a-reduced-affine-cover.md) — the ideals and quotient rings for the reduced case.
- [Chinese remainder theorem for pairwise comaximal ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md) — the product isomorphism.

## Expansion

Link the correspondence between unit-ideal generators and principal covers with section rings $R[1/f]$. Include the identification of the reduced section ring on each affine open with the section ring on the corresponding open of $\operatorname{Spec}(R/N)$.

## Sources

- Neil Epstein, [*Fundamental algebraic sets and locally unit-additive rings*](https://doi.org/10.1016/j.jpaa.2025.108112), *Journal of Pure and Applied Algebra* **229** (2025), no. 11, article 108112; Zbl 1582.14002. Locators for [arXiv:2502.20544v2](https://arxiv.org/abs/2502.20544v2): unit-additivity in §3.1, p. 6; Propositions 3.1 and 3.3, p. 7; Theorem 3.6 and its proof, pp. 8–10; Definition 3.7, p. 10.
- Related: [When an abelian group algebra is unit-additive](https://github.com/facebookresearch/atlas-lean/blob/988eb6bed214e552235cd73d34dc4b76df2c5f76/graph/roadmap/Algebra/graded-structures/unit-additivity-of-abelian-group-algebras/group-algebra-test.md) is a global criterion for group algebras, not a local test on the spectrum of an arbitrary commutative ring.
