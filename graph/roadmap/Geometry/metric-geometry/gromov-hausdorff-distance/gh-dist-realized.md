# The Gromov–Hausdorff distance is attained in $\ell^\infty(\mathbb{R})$

The infimum defining the Gromov–Hausdorff distance is a minimum: some pair of isometric copies in $\ell^\infty(\mathbb{R})$ realises it.

Let $X$ and $Y$ be nonempty compact metric spaces, and let $\ell^\infty(\mathbb{R})$ be the space of bounded real sequences with the supremum metric. There are distance-preserving maps $\Phi \colon X \to \ell^\infty(\mathbb{R})$ and $\Psi \colon Y \to \ell^\infty(\mathbb{R})$ such that

$$d_{GH}(X, Y) = d_H\bigl(\Phi(X), \Psi(Y)\bigr),$$

where $d_{GH}$ is [the Gromov–Hausdorff distance](gh-dist.md) and $d_H$ is the Hausdorff distance in $\ell^\infty(\mathbb{R})$.

## Sources

- A. Petrunin, [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0), SpringerBriefs in Mathematics, Springer, 2023; numbering of [arXiv:2007.09846v9](https://arxiv.org/abs/2007.09846v9), Lecture 5, §C, Proposition 5.11, which gives a realising metric space without naming $\ell^\infty(\mathbb{R})$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`GromovHausdorff.ghDist_eq_hausdorffDist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/GromovHausdorff.lean#L376 "GromovHausdorff.ghDist_eq_hausdorffDist").
