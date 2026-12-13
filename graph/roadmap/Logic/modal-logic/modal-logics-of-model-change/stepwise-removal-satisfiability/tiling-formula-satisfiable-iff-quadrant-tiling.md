# The stepwise removal tiling formula is satisfiable exactly when its tiles tile the quadrant

Let $\mathcal T = \{T_1, \dots, T_n\}$ be a finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), with $u(T)$, $r(T)$, $d(T)$ and $l(T)$ the colors of the upper, right, lower and left edges of a tile $T$, and let $\varphi_{\mathcal T}$ be its [tiling formula](tiling-formula.md). Then $\varphi_{\mathcal T}$ is true at some point of some relational model $\mathcal M = (W, R_u, R_r, V)$ with two accessibility relations, in the semantics of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md), if and only if $\mathcal T$ tiles $\mathbb N \times \mathbb N$. The page assumes that $\mathcal T$ tiles $\mathbb N \times \mathbb N$ when there is a map $\tau : \mathbb N \times \mathbb N \to \mathcal T$ with

$$
u(\tau(n, m)) = d(\tau(n, m + 1)) \quad\text{and}\quad r(\tau(n, m)) = l(\tau(n + 1, m)) \qquad \text{for all } n, m \in \mathbb N.
$$

## Remarks

The source states, in the proof of its Theorem 5.3: "We will now define an $\mathsf{MLSR}$ formula $\varphi_\mathcal{T}$ such that the following holds: $\varphi_\mathcal{T}$ is satisfiable if and only if $\mathcal{T}$ tiles the discrete quadrant $\mathbb{N}\times\mathbb{N}$." (Section 5.2, p. 23). It introduces the proof as "a reduction from the tiling problem, a standard technique in modal logic (cf. [Blackburn et al., 2011; Marx, 2006], to which we refer for details)" (p. 23), and its proof places the successors so that "for all $(n,m)\in\mathbb{N}^{2}$, we have $R_{u}(f(n,m), f(n,m+1))$ and $R_{r}(f(n,m), f(n+1,m))$" (p. 24). The page adds the reading of tiling above, which the source does not define, with the matching conditions that (*Vert*) and (*Horiz*) encode in this orientation.

## Depends on

- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [The stepwise removal tiling formula of a set of tile types](tiling-formula.md)
- [Modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md)
- [Relational models with indexed accessibility relations](../rel-model.md)

## Proof depends on

- [The universal modality of stepwise removal logic holds where its argument holds at every point](universal-modality-holds-everywhere.md)
- [The functionality conjuncts force two successor functions with different values](functionality-conjuncts-force-functions.md)
- [The confluence conjunct makes two successor functions commute](confluence-conjunct-makes-functions-commute.md)

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), whose numbering and page numbers are used here: the proof of Theorem 5.3, Section 5.2, pp. 23–24.
