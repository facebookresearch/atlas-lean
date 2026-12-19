# Galton–Watson total progeny has the law of the first zero of the offspring walk

Let $k\ge1$, and let $N\in\mathbb N\cup\{\infty\}$ be the total number of vertices, including the roots, in $k$ independent Galton–Watson trees with the same offspring law $\nu$ on $\mathbb N=\{0,1,\ldots\}$. Separately, let $(X_j)_{j\ge1}$ be independent with common law $\nu$. Set

$$S_0=k,\qquad S_n=k+\sum_{j=1}^n(X_j-1),\qquad H_0=\inf\{n\ge1:S_n=0\},$$

where $\inf\varnothing=\infty$. Then $N$ and $H_0$ have the same law on $\mathbb N\cup\{\infty\}$. The identity is in law, not an equality for arbitrarily chosen realizations.

## Depends on

- [Labelled Galton–Watson trees and projection to generation counts](../ulam-harris-labelled-galton-watson-trees-and-pro.md)

## Proof depends on

- [Independent offspring in breadth-first forest exploration](offspring-law-under-forest-exploration.md)
- [Total size is the first zero in joint breadth-first forest exploration](joint-breadth-first-forest-first-zero.md)
- [First passage down successive levels of the offspring walk](offspring-walk-passage-time-decomposition.md)
- [Stopped active-queue law for one Galton–Watson tree](single-tree-stopped-active-queue-law.md)

## Expansion


The [passage-time decomposition](offspring-walk-passage-time-decomposition.md) gives a reduction to one root: the walk's first-zero time and the forest's total size both have laws of sums of independent one-root quantities. To finish that proof, use the [stopped active-queue law for one Galton–Watson tree](single-tree-stopped-active-queue-law.md) to identify the one-root laws, retaining the event that the queue never empties. The direct whole-forest proof instead applies the first-zero map to the stopped breadth-first code, assigning infinity to codes that never terminate.

## Sources

- J. Pitman, [*Combinatorial Stochastic Processes*](https://doi.org/10.1007/b11601500), Lecture Notes in Mathematics 1875, Springer, 2006, §6.2, Eq. (6.15), p. 128 of the [author's full text](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf); Eq. (15), p. 7 in the [March 2005 chapter draft](https://bibserver.berkeley.edu/csp/march05/006.pdf).
- R. van der Hofstad, [*Random Graphs and Complex Networks*, Vol. I](https://rhofstad.win.tue.nl/NotesRGCN.pdf), §3.3, Eqs. (3.3.1)–(3.3.2) and Lemma 3.6, pp. 90–92, and §3.5, Eq. (3.5.2) and the paragraph after Theorem 3.14, pp. 97–98, which identifies the law for $k$ ancestors with the hitting time of zero from $k$.
