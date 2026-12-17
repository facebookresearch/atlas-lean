# Pre-De Simone law

Let $\mathcal C$ be a category with finite limits and finite coproducts, $\Sigma$ and $B$ endofunctors on $\mathcal C$, and $T$ a monad on $\mathcal C$. Assume that $\Sigma$ has an initial algebra and a free algebra on each object. As in abstract GSOS, $\Sigma^*$ denotes the free syntax monad: its object $\Sigma^*X$ carries a $\Sigma$-algebra and a map from $X$ through which every map from $X$ to a $\Sigma$-algebra extends uniquely to an algebra morphism. A pre-De Simone law is a family of arrows $\rho_X:\Sigma(X+BX)\to TB\Sigma^*X$ such that, for every arrow $f:X\to Y$ in $\mathcal C$,

$$
TB\Sigma^*(f)\circ\rho_X=\rho_Y\circ\Sigma(f+Bf).
$$

Here $+$ denotes the coproduct on objects and on arrows.

## Depends on

- [Abstract GSOS: universal semantics and bisimilarity as a congruence](abstract-gsos-bisimilarity-is-a-congruence.md)

## Proof depends on

None.

## Sources

- R. Jourde, H. Urbat, S. Goncharov, S. Tsampas and J. Forster, "Compositionality in Coalgebraic Trace Semantics", CONCUR 2026, LIPIcs 391 (2026), doi:10.4230/LIPIcs.CONCUR.2026.38, arXiv:2605.18285v1, Section 5.2, Definition 5.4.
