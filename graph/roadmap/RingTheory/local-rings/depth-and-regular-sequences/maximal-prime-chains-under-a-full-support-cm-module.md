# Maximal chains of primes under a Cohen–Macaulay module of full support

Over a Noetherian local ring $(R, \mathfrak m)$, suppose some finitely generated $R$-module $M$ is [Cohen–Macaulay](cohen-macaulay-module.md) with [support](../../modules/module-support.md) $\operatorname{Supp}(M)$ equal to the whole spectrum $\operatorname{Spec}(R)$. A chain $\mathfrak p_0 \subsetneq \mathfrak p_1 \subsetneq \cdots \subsetneq \mathfrak p_n$ of [prime ideals](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md) of $R$ is *maximal* if no prime ideal can be inserted into it, at either end or between two of its members; its *length* is $n$.

**Lemma (Stacks Project).** Every maximal chain of prime ideals of $R$ has length $\dim R$, the [Krull dimension](../krull-dimension/krull-dimension.md) of $R$. Consequently, for every prime ideal $\mathfrak p$ of $R$, with $R_{\mathfrak p}$ the [localization at $\mathfrak p$](../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md) and $R/\mathfrak p$ the [quotient ring](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md),

$$
\dim R = \dim R_{\mathfrak p} + \dim R/\mathfrak p .
$$

## Depends on

- [Cohen–Macaulay module over a Noetherian local ring](cohen-macaulay-module.md)
- [Support of a module](../../modules/module-support.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Krull dimension of a commutative semiring](../krull-dimension/krull-dimension.md)
- [Localization at a prime ideal](../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Elements that cut down the support of a Cohen–Macaulay module form a regular sequence](cm-module-dimension-cutting-elements-are-regular.md), for the quotient by one element.
- [Associated primes of a Cohen–Macaulay module are minimal of full dimension](associated-primes-of-a-cohen-macaulay-module.md)
- [Dividing a Noetherian local ring by one element lowers its dimension by at most one](../krull-dimension/dimension-of-quotient-by-one-element.md)
- [Prime avoidance](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-avoidance.md)
- [Finiteness of the minimal prime ideals](../../noetherian-and-artinian-rings/finitely-many-minimal-points-of-a-noetherian-pri/finiteness-of-the-minimal-prime-ideals.md), for the minimal primes of $R$.
- [Minimal primes over the annihilator of a finitely generated module over a Noetherian ring are associated primes](../../noetherian-and-artinian-rings/associated-primes-of-modules/minimal-primes-associated.md), for the minimal primes of $\operatorname{Supp}(M)$ as associated primes of $M$.
- [Ideals of a quotient ring correspond to ideals containing the kernel](../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/correspondence-theorem-for-ideals-of-a-quotient.md), for chains of primes in a quotient of $R$.
- [Support of the quotient M/IM of a finitely generated module](../../modules/support-quotient-by-ideal-times-module.md), Lemma 10.40.9 (tag 00L3).
- [Quotient of a local ring by a proper ideal is local](../local-rings-and-residue-fields/quotient-of-ne-top.md)
- [A quotient of a Noetherian ring is Noetherian](../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/quotient-rings.md)
- [Dimension theorem for Noetherian local rings](../graduate-commutative-algebra/filtrations-and-hilbert-functions/dimension-theorem.md)
- [Quotients and local dimensions when maximal prime chains have uniform length](../krull-dimension/equicodimensional-rings-and-prime-ideals.md), for the dimension formula.
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../height-equals-dimension-localization.md).

## Expansion

A good expansion adds pages, with these locators, for: the fact that, for a Noetherian local ring $R$ and a quotient ring $S$ of $R$, whether a finite $S$-module is Cohen–Macaulay does not depend on viewing it over $S$ or over $R$ (Lemma 10.103.6, tag 0AAD, which the Stacks Project states with its proof omitted); and Lemma 10.72.8 (tag 0CN5): over a local Noetherian ring $(R, \mathfrak m)$, if $N$ is a finite $R$-module, $y \in \mathfrak m$, $\mathfrak p$ is an associated prime of $N$ and $\mathfrak q$ is a prime minimal over $\mathfrak p + (y)$, then $\mathfrak q$ is an associated prime of $N/y^k N$ for some $k \ge 1$.

## Sources

- The Stacks Project Authors, *The Stacks Project*, version 586f51c (24 December 2026, the latest commit the site listed when it was read on 29 December 2026), Section 10.103 (Cohen–Macaulay modules), Lemma 10.103.9 and its proof, <https://stacks.math.columbia.edu/tag/0AAE>, and Lemma 10.103.10, <https://stacks.math.columbia.edu/tag/0AAF>; Section 10.72 (Depth), Lemma 10.72.8, <https://stacks.math.columbia.edu/tag/0CN5>.
