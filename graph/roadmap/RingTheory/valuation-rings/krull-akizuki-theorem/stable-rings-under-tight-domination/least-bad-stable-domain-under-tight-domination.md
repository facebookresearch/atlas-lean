# The least bad stable domain under a tightly dominating DVR

Let a discrete valuation ring $V$ [tightly dominate](tight-domination-by-a-discrete-valuation-ring.md) a Noetherian local domain $A$, let $d:V\to\Omega_{V/A}$ be the universal $A$-derivation, and let $R=\{v\in V:dv=0\}$. Let $\mathfrak p$ be the kernel of the map $\widehat A\to\widehat V$ of the completions.

**Theorem.** The following are equivalent:

- there is a [bad stable domain](bad-stable-domain.md) $S$ with $A\subseteq S\subseteq V$;
- $R$ is a bad stable domain;
- $\Omega_{V/A}\ne0$;
- the local ring $\widehat A_{\mathfrak p}$ is not a field.

If they hold, then $R\subseteq S$ for every bad stable domain $S$ with $A\subseteq S\subseteq V$. So $R$ is the least one.

The conditions hold if $\widehat A$ is a domain and $A$ is not a discrete valuation ring. For a general $A$ that is not a discrete valuation ring they can fail: for the local ring of a node and the valuation ring of one of its branches [there is no such ring](vanishing-of-the-universal-derivation.md).

## Depends on

- [Tight domination by a discrete valuation ring](tight-domination-by-a-discrete-valuation-ring.md)
- [Stable ideals and bad stable domains](bad-stable-domain.md)
- [Module of Kähler differentials](../../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md)

## Proof depends on

- [The kernel of the universal derivation of a tightly dominating DVR is a stable ring](kernel-of-the-universal-derivation-is-a-stable-ring.md)
- [When the universal derivation of a tightly dominating DVR vanishes](vanishing-of-the-universal-derivation.md)
- [A bad stable domain below a tightly dominating DVR is the kernel of a derivation](bad-stable-domains-below-a-dvr-are-kernels-of-derivations.md)
- [Discrete valuation rings are integrally closed](../../discrete-valuation-rings/valuation-ring-integrally-closed.md)

## Expansion

- Source check: find the hypotheses on $A$ in Theorem 5.9 of the source below, and compare them with the condition on $\widehat A_{\mathfrak p}$ here.

## Sources

- B. Olberding, *Generic formal fibers and analytically ramified stable rings*, Nagoya Math. J. 211 (2013), 109–135, <https://doi.org/10.1215/00277630-2148583>; locators for arXiv:1208.2913v1: Theorem 5.3, pp. 13–14, and Theorem 5.9, p. 17, for the existence of a bad stable domain and for the least one. The equivalence with the condition on the completion and all proofs are derived here.
