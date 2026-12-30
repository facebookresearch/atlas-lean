# Tight domination by a discrete valuation ring

Let $(A,\mathfrak m)$ be a Noetherian local domain, and let $(V,\mathfrak n)$ be a [discrete valuation ring](../../discrete-valuation-rings/discrete-valuation-ring.md) that contains $A$ and has the same fraction field. The ring $V$ **tightly dominates** $A$ if $\mathfrak n\cap A=\mathfrak m$, the quotient $V/\mathfrak mV$ is a finitely generated $A$-module, and $V=A+\mathfrak mV$.

**Lemma.** Let $\mathfrak n\cap A=\mathfrak m$. Then $V$ tightly dominates $A$ if and only if $\mathfrak mV=\mathfrak n$ and $V=A+\mathfrak n$, that is, if $\mathfrak m$ contains a generator of $\mathfrak n$ and $A\to V/\mathfrak n$ is surjective.

Suppose that $V$ tightly dominates $A$, and let $t\in\mathfrak m$ generate $\mathfrak n$.

1. $V=A+t^nV$ for every $n\ge0$.
2. The map $\widehat A\to\widehat V$ from the $\mathfrak m$-adic completion of $A$ to the $\mathfrak n$-adic completion of $V$ is surjective. Its kernel $\mathfrak p$ is a prime ideal with $\mathfrak p\cap A=0$ and $\widehat A/\mathfrak p\cong\widehat V$.

## Depends on

- [Discrete valuation rings](../../discrete-valuation-rings/discrete-valuation-ring.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md) and [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [The domination order on local subrings](../../valuation-subrings-of-field-extensions/domination-of-local-subrings.md)
- [Adic completion](../../../local-rings/adic-and-derived-completion/adic-completion/README.md)

## Proof depends on

- [Ideals of a discrete valuation ring as powers](../../discrete-valuation-rings/ideals-as-powers.md)

## Expansion

- Source check: compare the definition with the source below.

## Sources

- B. Olberding, *Generic formal fibers and analytically ramified stable rings*, Nagoya Math. J. 211 (2013), 109–135, <https://doi.org/10.1215/00277630-2148583>; locators for arXiv:1208.2913v1: tight domination, p. 2. The lemma and the two items are derived here.
