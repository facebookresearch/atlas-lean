# Three tests for local unit-additivity

Let $R$ be a commutative ring with identity. Call a ring of this kind **unit-additive** when $u+v$ is invertible or nilpotent whenever both $u$ and $v$ are invertible. Write $N=\sqrt{(0)}$ for the nilradical of $R$, and let $X=\operatorname{Spec}R$ with structure sheaf $\mathcal O_X$.

The following conditions are equivalent:

1. There is a ring isomorphism $R/N\cong\prod_{i=1}^{m} B_i$ for some finite family of unit-additive rings $B_i$.
2. One can choose $S\subseteq R$ with $(S)=R$ such that $R[1/f]$ is unit-additive for each $f\in S$.
3. There are affine open subsets $U_i\subseteq X$ whose union is $X$ and for which each section ring $\mathcal O_X(U_i)$ is unit-additive.

Epstein calls $R$ **locally unit-additive** when it satisfies these equivalent tests. The second test asks for a choice of generators, and the third for a choice of cover.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) supplies the ambient convention: a unit has a multiplicative inverse and an element is nilpotent if some positive power vanishes.
- Form the [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) by the [Nilradical of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md). The product in the first test has coordinatewise operations.
- Use $R[1/f]$ for the localization at the powers of $f$, as in [Induced map on localizations away from an element](../exists-ring-hom-away-comp-eq.md); $(S)=R$ means that a finite $R$-linear combination of elements of $S$ equals $1$.
- An affine open is an open subscheme isomorphic to the spectrum of a ring (`AlgebraicGeometry.IsAffineOpen`). [A ringed space](../../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/ringed-space.md) has a ring of sections on each open. In $X$, [The basic open of a section](../../../../../Geometry/ringed-spaces/ringed-spaces-and-their-sections/basic-open-of-a-section.md) for $f\in R$ is $D(f)=\{\mathfrak p:f\notin\mathfrak p\}$, with section ring $R[1/f]$.

## Proof depends on

- Proposition 3.1, recalled from Epstein–Shapiro, allows passage to a quotient by a nil ideal without changing unit-additivity.
- Proposition 3.3, drawing on Epstein–Shapiro, tests a nonzero ring by asking for each unit $u$ whether $u-1$ is invertible or nilpotent.
- In the reduced case the proof refines an affine cover by finitely many principal opens, groups them by the behavior of $u-1$ for global units $u$, and applies the [Chinese remainder theorem for pairwise comaximal ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md) to the resulting disjoint pieces to recover the unit-additive factors.

## Sources

- Neil Epstein, [*Fundamental algebraic sets and locally unit-additive rings*](https://doi.org/10.1016/j.jpaa.2025.108112), *Journal of Pure and Applied Algebra* **229** (2025), no. 11, article 108112; Zbl 1582.14002. Locators for [arXiv:2502.20544v2](https://arxiv.org/abs/2502.20544v2): unit-additivity in §3.1, p. 6; Propositions 3.1 and 3.3, p. 7; Theorem 3.6 and its proof, pp. 8–10; Definition 3.7, p. 10.
- Related: [When an abelian group algebra is unit-additive](https://github.com/facebookresearch/atlas-lean/blob/988eb6bed214e552235cd73d34dc4b76df2c5f76/graph/roadmap/Algebra/graded-structures/unit-additivity-of-abelian-group-algebras/group-algebra-test.md) is a global criterion for group algebras, not a local test on the spectrum of an arbitrary commutative ring.
