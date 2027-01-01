# A second prime above the base prime obstructs integrality after localization

Let $A\subseteq B$ be an integral extension of commutative integral domains. Let $\mathfrak p$ be a prime ideal of $A$, and let $\mathfrak q$ and $\mathfrak q'$ be distinct prime ideals of $B$ with $\mathfrak q\cap A=\mathfrak q'\cap A=\mathfrak p$.

Then $B_{\mathfrak q}$ is not integral over $A_{\mathfrak p}$. More precisely, for **every** $y\in\mathfrak q'\setminus\mathfrak q$, the reciprocal $1/y$ belongs to $B_{\mathfrak q}$ but satisfies no monic polynomial over $A_{\mathfrak p}$.

The localization is taken at $\mathfrak q$; the denominator is chosen in the *other* prime and outside $\mathfrak q$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md), for the two integral domains and their embeddings in fraction fields.
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extension.md), for the monic-polynomial condition defining integrality.
- [Lying over for injective integral ring maps](../lying-over.md), for the convention that a prime lies over its contraction.
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), for localization at a multiplicative set and extension of prime ideals.

## Proof depends on

- [A monic equation for a reciprocal](a-monic-equation-for-a-reciprocal.md)
- [Incomparability for integral extensions](../incomparability.md), to choose an element of one prime outside the other.
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../integral-extension.md), for the monic equation that an integral reciprocal would satisfy.
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), since $\mathfrak q'$ is disjoint from the base denominators, so it extends to a proper prime there.

## Expansion

Check the solution to Exercise (14.5) and the prime extension in (11.19)(3), distinguishing
localization at the base denominators from localization at $\mathfrak q$.

## Sources

- This result is posed as an exercise in Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (14.5), printed p. 85; solution p. 211.
