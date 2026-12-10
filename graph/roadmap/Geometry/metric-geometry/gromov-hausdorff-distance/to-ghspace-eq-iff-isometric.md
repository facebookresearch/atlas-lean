# Two compact metric spaces have the same Gromov–Hausdorff point exactly when they are isometric

A nonempty compact metric space determines its point of the Gromov–Hausdorff space up to isometry and no further.

Let $X$ and $Y$ be nonempty compact metric spaces, and let $[X], [Y] \in \mathrm{GH}$ be their points in the Gromov–Hausdorff space (the classes of their images under the Kuratowski embedding into $\ell^\infty(\mathbb{R})$, as in [the Gromov–Hausdorff distance](gh-dist.md)). Then $[X] = [Y]$ if and only if there is an isometry of $X$ onto $Y$, that is, a bijection $f \colon X \to Y$ with $d_Y(f(x), f(x')) = d_X(x, x')$ for all $x, x' \in X$.

## Sources

- A. Petrunin, [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0), SpringerBriefs in Mathematics, Springer, 2023; numbering of [arXiv:2007.09846v9](https://arxiv.org/abs/2007.09846v9), Lecture 5, §A, Theorem 5.2(b), which states the corresponding fact for the Gromov–Hausdorff distance.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/GromovHausdorff.lean#L141 "GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv").
