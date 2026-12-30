# The kernel of the universal derivation of a tightly dominating DVR is a stable ring

Let a discrete valuation ring $(V,\mathfrak n)$ [tightly dominate](tight-domination-by-a-discrete-valuation-ring.md) a Noetherian local domain $A$, let $d:V\to\Omega_{V/A}$ be the [universal $A$-derivation](../../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md), and let

$$
R=\{v\in V:dv=0\}.
$$

1. The map $d$ is surjective, and $V/R\cong\Omega_{V/A}$ as $R$-modules. Every element of $\Omega_{V/A}$ is killed by a power of $\mathfrak n$, and $\mathfrak n\,\Omega_{V/A}=\Omega_{V/A}$.
2. $R$ is a local domain of Krull dimension one with maximal ideal $\mathfrak n\cap R$, and $A\subseteq R\subseteq V$.
3. Every nonzero ideal of $R$ is [stable](bad-stable-domain.md).
4. $V$ is the normalization of $R$. It is a finitely generated $R$-module only if $R=V$.

So $R$ is a bad stable domain if and only if $R\ne V$, that is, if $\Omega_{V/A}\ne0$.

## Depends on

- [Tight domination by a discrete valuation ring](tight-domination-by-a-discrete-valuation-ring.md)
- [Stable ideals and bad stable domains](bad-stable-domain.md)
- [Module of Kähler differentials](../../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md)

## Proof depends on

- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md), for item 4
- [Discrete valuation rings are integrally closed](../../discrete-valuation-rings/valuation-ring-integrally-closed.md), for item 4

## Expansion

- Source check: compare with the places below.

## Sources

- B. Olberding, *Generic formal fibers and analytically ramified stable rings*, Nagoya Math. J. 211 (2013), 109–135, <https://doi.org/10.1215/00277630-2148583>; locators for arXiv:1208.2913v1: Lemma 3.2, pp. 5–7, and Lemma 5.8, p. 17, for the kernel of a derivation as a stable ring. The statement in this form and its proof are derived here.
