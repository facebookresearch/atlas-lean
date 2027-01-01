# Every cell of a grid contains its expected number of sample points up to a constant factor

Let $X$ and $\mu$ be as for the [bi-Lipschitz cell grids](bi-lipschitz-cell-grids-on-domains-and-manifolds.md): a bounded Lipschitz domain or a closed manifold of dimension $m$, with a probability measure whose density is bounded above and below by positive constants. For an integer $\nu\ge1$ take the $A\nu^m$ cells $P_{a,\kappa}$ of such a grid, with $c\,\nu^{-m}\le\mu(P_{a,\kappa})\le C\,\nu^{-m}$. Let $X_1,\dots,X_n$ with $n\ge1$ be independent with distribution $\mu$.

With probability at least $1-2A\nu^m\exp(-c\,n\,\nu^{-m}/8)$, all cells satisfy at the same time

$$
\tfrac c2\,n\,\nu^{-m}\le\#\{i:X_i\in P_{a,\kappa}\}\le2C\,n\,\nu^{-m}.
$$

On this event every cell contains a sample point.

## Depends on

- [Bi-Lipschitz cell grids on Lipschitz domains and closed manifolds](bi-lipschitz-cell-grids-on-domains-and-manifolds.md)

## Proof depends on

- [Multiplicative Chernoff bounds](../../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

A good expansion states the lower and the upper tail for one measurable set and then adds the probabilities over the cells.

## Sources

- A. Green, S. Balakrishnan and R. J. Tibshirani, [*Minimax Optimal Regression over Sobolev Spaces via Laplacian Regularization on Neighborhood Graphs*](https://proceedings.mlr.press/v130/green21a/green21a.pdf#page=4), AISTATS 2021, PMLR 130, 2602–2610, main PDF pp. 4–5, (P1)–(P2), and p. 9, (P3)–(P4), for the sampling hypotheses only.

The statement and its proof are derived here.
