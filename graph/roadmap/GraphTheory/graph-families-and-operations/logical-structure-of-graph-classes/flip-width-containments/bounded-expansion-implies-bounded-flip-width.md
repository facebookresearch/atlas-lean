# Bounded expansion implies bounded flip-width

If a class $\mathcal C$ of finite simple graphs has bounded expansion, then for every finite radius $r\ge 0$ there is an integer $k_r$ such that $\mathrm{fw}_r(G)\le k_r$ for every $G\in\mathcal C$. The width bound may depend on $r$; the theorem makes no assertion about $\mathrm{fw}_\infty$.

## Proof idea

For each fixed $r$, bounded expansion gives a winning strategy with a bounded number $k$ of cops in the radius-$r$ Cops and Robber game. A flipper can simulate a cop placement on $S$ by isolating its vertices. The singletons in $S$, together with the neighborhood classes outside $S$ determined by adjacency to $S$, form at most $k+2^k$ parts. Deleting the complete pairs incident with the singletons isolates $S$ without introducing any new route for the runner.

## Depends on

- [Bounded expansion via shallow topological minors](shallow-topological-density.md)
- [Flip-width](../flip-width.md)

## Expansion

State the radius-$r$ cop game and its bounded-expansion characterization (Corollary 4.6). Link the simulation of a winning cop strategy by the isolation flips (Lemma 5.5), keeping the runner's move in the *previous* flip.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Corollary 4.6, Lemma 5.5 and the last assertion of Theorem 5.6.
