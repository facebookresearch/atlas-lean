# Going-down rings between a domain and its normalization

Let $A$ be a universally catenary integral domain: $A$ is Noetherian, and in every finitely generated $A$-algebra saturated chains of primes between the same two primes have the same length. Let $K$ be its fraction field. Suppose that $A_{\mathfrak p}$ is a valuation domain for every prime $\mathfrak p$ of $A$ of height one. Let $T$ be a ring with $A\subseteq T\subseteq\overline A$, where $\overline A$ is the integral closure of $A$ in $K$, such that $A\to T$ satisfies [going down](../../going-down-for-flat-maps/going-down-property.md). Then the contraction

$$
\operatorname{Spec}T\longrightarrow\operatorname{Spec}A,\qquad Q\longmapsto Q\cap A,
$$

is a bijection that preserves and reflects inclusions. In particular $T$ is local if $A$ is local.

Conversely, if the contraction for a ring $T$ between $A$ and $K$ is a bijection that reflects inclusions, then $A\to T$ satisfies going down.

## Depends on

- [The going-down property for a ring map](../../going-down-for-flat-maps/going-down-property.md)
- [Normal domain](../normal-domain.md)
- [Height of a prime ideal](../../../local-rings/krull-dimension/height-of-prime-ideal.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Valuation subrings of a field](../../../valuation-rings/discrete-valuation-rings/valuation-subring.md), for valuation domains

## Proof depends on

- [Primes containing the generator of a simple extension inside the fraction field](primes-containing-the-generator-of-a-simple-extension.md)
- [Valuation rings are integrally closed](../../../valuation-rings/discrete-valuation-rings/valuation-ring-integrally-closed.md)
- [Lying over for injective integral ring maps](../lying-over.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Integral closure commutes with localization](../integral-closure-commutes-with-localization.md)

## Expansion

A good expansion takes two primes of $T$ over the same prime of $A$, an element $x$ of the first that is not in the second, and a minimal prime of $A[x]$ over $x$, and applies going down to its contraction.

## Sources

- N. Epstein and J. Shapiro, *Perinormality — a generalization of Krull domains*, *Journal of Algebra* 451 (2016), 65–84, <https://doi.org/10.1016/j.jalgebra.2015.12.002>, in arXiv:1501.03411v4 Lemma 4.2, p. 8, and the proof of Theorem 4.7, p. 10, for the use of such a statement (not read; unverified). The form given here and its proof are derived here.
