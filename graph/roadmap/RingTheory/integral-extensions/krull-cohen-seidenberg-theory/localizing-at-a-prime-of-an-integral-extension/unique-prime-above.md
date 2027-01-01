# Localizing an integral extension with one prime above the base prime

Let $A\subseteq B$ be an integral extension of commutative rings with the same identity. Fix a prime ideal $\mathfrak p$ of $A$. Assume that there is exactly one prime ideal $\mathfrak q$ of $B$ such that $\mathfrak q\cap A=\mathfrak p$.

Write $C=(A\setminus\mathfrak p)^{-1}B$, so only denominators from the base are inverted in forming $C$. Then:

1. The ideal $\mathfrak q C$ is the unique maximal ideal of $C$.
2. The canonical map $C\to B_{\mathfrak q}$ is an isomorphism.
3. The local ring $B_{\mathfrak q}$ is integral over $A_{\mathfrak p}$.

Here $B_{\mathfrak q}$ inverts every element of $B\setminus\mathfrak q$, not just the image of $A\setminus\mathfrak p$. Neither ring is required to be a domain.

## Depends on

- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extension.md), for the monic-polynomial condition defining integrality.
- [Prime ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) and [maximal ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md).
- [Extension and contraction of ideals](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md), for $\mathfrak q C$ and $\mathfrak q\cap A$.
- [Fractions with denominators in a submonoid](../../../../GroupTheory/semigroups-and-monoids/monoid-localization-and-group-completion/localization-of-commutative-monoids/fractions-with-denominators-in-a-submonoid.md), for the fractions in $C$.
- [Localization at a prime ideal](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md), for $A_{\mathfrak p}$ and $B_{\mathfrak q}$.
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md).

## Proof depends on

- [Integral closure commutes with localization](../integral-closure-commutes-with-localization.md).
- [A prime of an integral extension is maximal exactly when its contraction is](../maximality-in-integral-extensions.md).
- [Every maximal ideal of a commutative ring is prime](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md).
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md). The unique maximal ideal of $A_{\mathfrak p}$ is $\mathfrak p A_{\mathfrak p}$ (`Localization.AtPrime.map_eq_maximalIdeal`).
- [Every nonunit belongs to a maximal ideal](../../../commutative-rings/ideals-and-ideal-operations/every-nonunit-belongs-to-a-maximal-ideal/every-nonunit-belongs-to-a-maximal-ideal.md).
- [Elements made invertible by localization](../../../ideals-and-constructions/localization-of-rings-and-modules/elements-made-invertible-by-localization/elements-made-invertible-by-localization.md).
- [Localizing at the saturation gives the same localization property](../../../ideals-and-constructions/localization-of-rings-and-modules/elements-made-invertible-by-localization/localizing-at-the-saturation.md).
- [The canonical algebra isomorphism between localizations at the same submonoid](../../../ideals-and-constructions/localization-of-rings-and-modules/the-canonical-algebra-isomorphism-between-locali/the-canonical-algebra-isomorphism-between-locali.md).

## Sources

- This result is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (14.4), printed p. 85; solution p. 211.
