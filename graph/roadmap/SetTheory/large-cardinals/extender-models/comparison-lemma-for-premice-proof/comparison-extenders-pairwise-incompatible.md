# Extenders used in a comparison of premice are pairwise incompatible

Let $k \le \omega$, let $\mathcal M$ and $\mathcal N$ be $k$-sound premice of cardinality at most $\theta$, and let $\Sigma$ and $\Gamma$ be $(k, \theta^+ + 1)$-iteration strategies for them. Build iteration trees $\mathcal T$ on $\mathcal M$ according to $\Sigma$ and $\mathcal U$ on $\mathcal N$ according to $\Gamma$ by *iterating away the least disagreement*. While the last models $\mathcal P$ of $\mathcal T$ and $\mathcal Q$ of $\mathcal U$ are such that neither is an initial segment of the other, let $\lambda$ be least with $\mathcal J^{\mathcal P}_\lambda \neq \mathcal J^{\mathcal Q}_\lambda$. On each side whose extender at index $\lambda$ is non-empty, apply the pre-extender it codes, by the rules of the iteration game, to extend that tree by one model; leave the other tree as it is. At a limit stage, a tree with no last model is extended by the cofinal wellfounded branch its strategy picks.

Call two extenders $E$ and $F$ *compatible* if for some $\eta$, $E$ is the trivial completion of $F \restriction \eta$ or $F$ is the trivial completion of $E \restriction \eta$. Then, for all $\alpha$ and $\beta$ below $\theta^+$ at which the trees use extenders, $E^{\mathcal T}_\alpha$ and $E^{\mathcal U}_\beta$ are incompatible.

## Depends on

- [Iteration trees and iteration strategies for premice](../iteration-trees-and-iteration-strategies.md)
- [Fine extender sequences and premice](../fine-extender-sequences-and-premice.md), for the trivial completion

## Proof depends on

- [Iteration trees and iteration strategies for premice](../iteration-trees-and-iteration-strategies.md), for the agreement of models along a tree: $\operatorname{lh}(E_\alpha)$ is a cardinal of every later model
- [Fine extender sequences and premice](../fine-extender-sequences-and-premice.md), for the initial segment condition

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §3.2, the comparison process in the proof of Theorem 3.11 (p. 28), the definition of compatible extenders (p. 28), and the Subclaim with its proof (pp. 28–29). Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); numbering and pages were checked in the preprint only.
