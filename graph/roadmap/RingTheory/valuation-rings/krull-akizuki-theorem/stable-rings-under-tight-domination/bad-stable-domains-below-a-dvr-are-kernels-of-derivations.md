# A bad stable domain below a tightly dominating DVR is the kernel of a derivation

Let a discrete valuation ring $V$ [tightly dominate](tight-domination-by-a-discrete-valuation-ring.md) a Noetherian local domain $A$, and let $S$ be a [bad stable domain](bad-stable-domain.md) with $A\subseteq S\subseteq V$. Let $t\in A$ generate the maximal ideal of $V$.

1. For every $x\in V$ there is an $n\ge0$ with $t^nx\in S$.
2. The $S$-module $V/S$ has exactly one structure of a $V$-module with

    $$
    \alpha\cdot(x+S)=ax+S
    $$

    for all $\alpha,x\in V$, $a\in A$ and $n\ge0$ with $\alpha-a\in t^nV$ and $t^nx\in S$.
3. For this structure the residue map $D:V\to V/S$ is an $A$-derivation, that is, $D(\alpha\beta)=\alpha D(\beta)+\beta D(\alpha)$ and $D(A)=0$. Its kernel is $S$.

## Depends on

- [Tight domination by a discrete valuation ring](tight-domination-by-a-discrete-valuation-ring.md)
- [Stable ideals and bad stable domains](bad-stable-domain.md)

## Proof depends on

- [The normalization of a bad stable domain is local](normalization-of-a-bad-stable-domain-is-local.md)
- [Discrete valuation rings are integrally closed](../../discrete-valuation-rings/valuation-ring-integrally-closed.md)
- [Maximal ideals of an integral algebra over a local ring contain the base maximal ideal](../../../local-rings/maximal-ideals-in-integral-extensions-of-local-r/map-maximal-ideal-le.md)
- [Lying over for injective integral ring maps](../../../integral-extensions/krull-cohen-seidenberg-theory/lying-over.md)

## Expansion

- Source check: compare with the places below.

## Sources

- B. Olberding, *Generic formal fibers and analytically ramified stable rings*, Nagoya Math. J. 211 (2013), 109–135, <https://doi.org/10.1215/00277630-2148583>; locators for arXiv:1208.2913v1: Lemma 3.2, pp. 5–7, and the proof of Theorem 5.9, p. 17, for stable rings and derivations. The statement in this form and its proof are derived here.
