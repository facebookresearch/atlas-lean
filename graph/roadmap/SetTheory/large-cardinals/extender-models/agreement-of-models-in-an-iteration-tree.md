# Agreement of models in an iteration tree

Premice $\mathcal M$ and $\mathcal N$ *agree below* an ordinal $\gamma$ if $\mathcal J^{\mathcal M}_\beta = \mathcal J^{\mathcal N}_\beta$ for every $\beta < \gamma$, where $\mathcal J^{\mathcal M}_\beta$ is the initial segment of $\mathcal M$ of height $\beta$, as on [fine extender sequences and premice](fine-extender-sequences-and-premice.md).

Let $k \le \omega$, let $\mathcal M$ be a $k$-sound premouse, and let $\mathcal T$ be a $k$-maximal iteration tree on $\mathcal M$, as on [iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md), with models $\mathcal M_\alpha$ and extenders $E_\alpha$. Then for all $\alpha < \beta < \operatorname{lh}(\mathcal T)$:

1. $\mathcal M_\alpha$ and $\mathcal M_\beta$ agree below $\operatorname{lh}(E_\alpha)$;
2. $\operatorname{lh}(E_\alpha)$ is a cardinal of $\mathcal M_\beta$, so that $\mathcal M_\alpha$ and $\mathcal M_\beta$ do not agree below $\operatorname{lh}(E_\alpha) + 1$.

## Depends on

- [Iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md), for $k$-maximal iteration trees, their models $\mathcal M_\alpha$ and extenders $E_\alpha$
- [Fine extender sequences and premice](fine-extender-sequences-and-premice.md), for premice and their initial segments $\mathcal J^{\mathcal M}_\beta$

## Proof depends on

- [Iteration trees and iteration strategies for premice](iteration-trees-and-iteration-strategies.md), for the rules of the iteration game, by induction on the moves: at a successor move the new model is an ultrapower of an initial segment of an earlier model by an extender with critical point below the relevant projectum, and at a limit move it is a direct limit along a branch
- [Fine extender sequences and premice](fine-extender-sequences-and-premice.md), for coherence: the ultrapower of $\mathcal J^{\mathcal M_\alpha}_{\operatorname{lh}(E_\alpha)}$ by $E_\alpha$ agrees with $\mathcal M_\alpha$ below $\operatorname{lh}(E_\alpha)$, which is a cardinal of that ultrapower

## Sources

- [J. R. Steel, *An Outline of Inner Model Theory*, author's preprint dated October 26, 2006](https://math.berkeley.edu/~steel/papers/steel1.pdf): §3.1, Definition 3.3 and the agreement the rules of $\mathcal G_k(\mathcal M, \theta)$ guarantee, with the remark that the second clause rules out agreement below $\operatorname{lh}(E_\alpha) + 1$ (p. 23); the verification of that agreement in the description of the game (pp. 24–25); Lemma 3.5, which states it as proved there (p. 25). Published in M. Foreman and A. Kanamori (eds.), *Handbook of Set Theory*, Springer, 2010, pp. 1595–1684, [doi:10.1007/978-1-4020-5764-9_20](https://doi.org/10.1007/978-1-4020-5764-9_20); read in the author's copy, not confirmed against the published text.
