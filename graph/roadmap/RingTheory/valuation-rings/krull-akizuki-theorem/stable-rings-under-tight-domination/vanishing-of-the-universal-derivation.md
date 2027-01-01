# When the universal derivation of a tightly dominating DVR vanishes

Let a discrete valuation ring $V$ [tightly dominate](tight-domination-by-a-discrete-valuation-ring.md) a Noetherian local domain $A$, and let $\mathfrak p$ be the kernel of the surjective map $\widehat A\to\widehat V$ of the completions.

**Theorem.** $\Omega_{V/A}=0$ if and only if the local ring $\widehat A_{\mathfrak p}$ is a field.

1. If $\widehat A$ is a domain and $A$ is not a discrete valuation ring, then $\Omega_{V/A}\ne0$.
2. The hypothesis that $\widehat A$ is a domain cannot be dropped. Let $k$ be a field of characteristic different from $2$, let $A$ be the local ring at the origin of the nodal cubic $y^2=x^2(x+1)$ over $k$, and let $s=y/x$. Then $V=k[s]_{(s-1)}$ is a discrete valuation ring that tightly dominates $A$, and $\Omega_{V/A}=0$, although $A$ is not a discrete valuation ring.

## Depends on

- [Tight domination by a discrete valuation ring](tight-domination-by-a-discrete-valuation-ring.md)
- [Module of Kähler differentials](../../../algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md)

## Proof depends on

- [The kernel of the universal derivation of a tightly dominating DVR is a stable ring](kernel-of-the-universal-derivation-is-a-stable-ring.md), item 1
- [The adic completion of a Noetherian ring is flat over the ring](../../../local-rings/adic-and-derived-completion/adic-completion/completion-flat.md)
- [Adic completion of a Noetherian ring is Noetherian](../../../local-rings/adic-and-derived-completion/adic-completion/is-noetherian-ring-of-is-noetherian-ring.md), for $\widehat A$ and $\widehat V$
- [The completion of a local ring at its finitely generated maximal ideal is local](../../../local-rings/adic-and-derived-completion/adic-completion/maximal-ideals-and-residue-fields-in-completions/locality-of-the-completion.md), for $\widehat A$ and $\widehat V$, which with Krull's intersection theorem makes $\widehat V$ a domain in which every nonzero element is a unit times a power of a uniformizer
- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md)
- [Krull's intersection theorem for finitely generated modules over a Noetherian local ring](../../../local-rings/adic-and-derived-completion/krull-intersection-theorem.md)

## Expansion

- Source check: look for this criterion in the source below, which studies tight domination through the generic formal fiber of $A$.

## Sources

- B. Olberding, *Generic formal fibers and analytically ramified stable rings*, Nagoya Math. J. 211 (2013), 109–135, <https://doi.org/10.1215/00277630-2148583>; locators for arXiv:1208.2913v1: Theorem 5.3, pp. 13–14, as background. The theorem and the example are derived here.
