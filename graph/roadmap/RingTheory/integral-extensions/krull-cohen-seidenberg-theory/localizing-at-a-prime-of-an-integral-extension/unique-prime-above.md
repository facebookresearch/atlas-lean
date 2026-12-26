# Localizing an integral extension with one prime above the base prime

Let $A\subseteq B$ be an integral extension of commutative rings with the same identity. Fix a prime ideal $\mathfrak p$ of $A$. Assume that there is exactly one prime ideal $\mathfrak q$ of $B$ such that $\mathfrak q\cap A=\mathfrak p$.

Write $C=(A\setminus\mathfrak p)^{-1}B$, so only denominators from the base are inverted in forming $C$. Then:

1. The ideal $\mathfrak q C$ is the unique maximal ideal of $C$.
2. The canonical map $C\to B_{\mathfrak q}$ is an isomorphism.
3. The local ring $B_{\mathfrak q}$ is integral over $A_{\mathfrak p}$.

Here $B_{\mathfrak q}$ inverts every element of $B\setminus\mathfrak q$, not just the image of $A\setminus\mathfrak p$. Neither ring is required to be a domain.

## Depends on

- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extension.md), for the monic-polynomial condition defining integrality.
- [Lying over for injective integral ring maps](../lying-over.md), for the convention that a prime lies over its contraction.
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), for localization at a multiplicative set and extension of prime ideals.
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md), for the unique maximal ideal of a local ring.

## Proof depends on

- [Integral closure commutes with localization](../integral-closure-commutes-with-localization.md), applied to the integral extension using the same base denominators in both rings.
- [A prime of an integral extension is maximal exactly when its contraction is](../maximality-in-integral-extensions.md), to identify where a maximal ideal of the base-localized extension contracts.
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), to contract and extend primes through the two localizations.
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md), for the local ring obtained at the base prime.

## Expansion

Supply the prime-localization and unit facts used in the solution to (14.4): the maximal ideal of $A_{\mathfrak p}$, the description of units outside the unique maximal ideal of $C$, and the canonical comparison after further localization ((11.6), (11.20), (11.22), (11.24) and (11.29)).

## Sources

- This result is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (14.4), printed p. 85; solution p. 211.
