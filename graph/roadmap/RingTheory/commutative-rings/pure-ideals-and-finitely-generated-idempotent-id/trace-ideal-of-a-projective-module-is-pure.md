# The trace ideal of a projective module is pure

Let $R$ be a commutative ring with identity, let $M$ be a projective $R$-module, finitely generated or not, and let $J=\operatorname{tr}_R(M)$ be its [trace ideal](../../modules/nakayama-and-finite-modules/trace-ideals-and-central-endomorphisms/trace-ideal-of-a-module.md).

1. There are elements $m_i\in M$ and functionals $\varphi_i\in\operatorname{Hom}_R(M,R)$, $i\in I$, such that for every $x\in M$ almost all $\varphi_i(x)$ are $0$ and $x=\sum_i\varphi_i(x)m_i$. For every such family $J=\sum_i\varphi_i(M)$, and $JM=M$.
2. For every prime ideal $\mathfrak p$ of $R$ the ideal $J_{\mathfrak p}$ of $R_{\mathfrak p}$ is $R_{\mathfrak p}$ if $M_{\mathfrak p}\ne0$, and $0$ if $M_{\mathfrak p}=0$.
3. $J$ is a [pure ideal](pure-ideal.md): for every $x\in J$ there is $y\in J$ with $x=xy$. So $J\cap I=JI$ for every ideal $I$ of $R$, and in particular $J^2=J$.

## Depends on

- [Trace ideal of a module](../../modules/nakayama-and-finite-modules/trace-ideals-and-central-endomorphisms/trace-ideal-of-a-module.md)
- [Pure ideal](pure-ideal.md)
- [Projectivity via a section of the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)
- [Localization at a prime ideal](../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Projectivity via a section of the canonical free cover](../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md), for the families in item 1 and for the projectivity of $M_{\mathfrak p}$
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md), for the localization of the free cover and of the equality $JM=M$ in item 2
- [Kaplansky's theorem on projective modules over local rings](../../modules/kaplansky-projective-local-free.md), for item 2
- [Every proper ideal of a commutative ring lies in a maximal ideal](../ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md), for item 3
- [Elementwise criterion for pure ideals](pure-iff-forall-exists-eq-mul.md) and [Intersection with a pure ideal is ideal multiplication](intersection-with-any-ideal.md), for item 3

## Expansion

Compare the statement and its hypotheses with the theorem and the corollary cited below.

## Sources

- Abolfazl Tarizadeh, *Some results on pure ideals and trace ideals of projective modules*, *Acta Mathematica Vietnamica* **47** (2022), no. 2, 475–481, <https://doi.org/10.1007/s40306-021-00451-0>; in arXiv:2002.10139v2, Theorem 3.1, p. 6, for item 1, and Corollary 3.5, pp. 7–8, for the purity.
- The second item and the proof, which does not use the trace of a base change, are derived here.
