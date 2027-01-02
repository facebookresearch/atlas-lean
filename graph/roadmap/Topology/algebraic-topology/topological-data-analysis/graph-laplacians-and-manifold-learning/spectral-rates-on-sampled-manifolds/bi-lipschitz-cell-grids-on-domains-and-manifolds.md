# Bi-Lipschitz cell grids on Lipschitz domains and closed manifolds

Let $X\subset\mathbb R^D$ be of one of two kinds:

- a bounded connected open set with Lipschitz boundary, with $m=D\ge1$: near each boundary point and after a rigid motion, $X$ is the region above the graph of a Lipschitz function;
- a compact connected smooth embedded submanifold without boundary, of dimension $m\ge1$.

Let $\mu$ be a Borel probability measure on $X$ whose density with respect to the $m$-dimensional volume lies between two positive constants. Here the volume is the $m$-dimensional Hausdorff measure, normalized to be Lebesgue measure on $\mathbb R^m$; on a submanifold it is the Riemannian volume.

Then there are an integer $A\ge1$, constants $\Lambda\ge1$ and $0<c\le C$, and maps $\Phi_a:I_a\to X$ for $1\le a\le A$, where $I_a$ is a product of $m$ intervals, each equal to $[0,1]$ or to $(0,1]$, with the following properties. Write $Q_a=\Phi_a(I_a)$, and let the interior of $Q_a$ be taken relative to $X$.

1. $\Lambda^{-1}|s-t|\le|\Phi_a(s)-\Phi_a(t)|\le\Lambda|s-t|$ for $s,t\in I_a$.
2. The interiors of $Q_1,\dots,Q_A$ are not empty and cover $X$. Any two indices are joined by a chain of indices such that the interiors of $Q_a$ and $Q_{a'}$ meet for all neighbours $a,a'$ in the chain.
3. For an integer $\nu\ge1$ and $\kappa\in\{1,\dots,\nu\}^m$ let $I_{a,\kappa}$ be the set of all $s\in I_a$ such that, for each $i$, either $(\kappa_i-1)/\nu<s_i\le\kappa_i/\nu$, or $\kappa_i=1$ and $s_i=0$. The *cells* $P_{a,\kappa}=\Phi_a(I_{a,\kappa})$ are Borel sets and satisfy

    $$
    c\,\nu^{-m}\le\mu(P_{a,\kappa})\le C\,\nu^{-m}.
    $$

For fixed $a$ the cells are disjoint with union $Q_a$, so every point of $X$ lies in at least one and at most $A$ of the $A\nu^m$ cells.

## Depends on

- [Hausdorff measure](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Hausdorff measure bound for a Lipschitz image](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-measure-bound-for-a-lipschitz-image.md), for $\Phi_a$ and for its inverse
- [Area formula for locally Lipschitz maps](../../../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/area-formula-for-locally-lipschitz-maps.md), for injective parametrizations, to identify normalized Hausdorff measure with the volume of a submanifold

## Expansion

A good expansion treats the two kinds of sets on separate pages, which give the maps $\Phi_a$ by flattening a Lipschitz graph and by local parametrizations, respectively. The bound for the measure of the cells is common to both.

## Sources

- A. Green, S. Balakrishnan and R. J. Tibshirani, [*Minimax Optimal Regression over Sobolev Spaces via Laplacian Regularization on Neighborhood Graphs*](https://proceedings.mlr.press/v130/green21a/green21a.pdf#page=4), AISTATS 2021, PMLR 130, 2602–2610, main PDF pp. 4–5, (P1)–(P2), and p. 9, (P3)–(P4), for the two settings only.

The grids are derived here.
