# The Gromov–Hausdorff distance is at most the Hausdorff distance of any isometric copies

Placing two compact metric spaces isometrically in any common metric space bounds their Gromov–Hausdorff distance by the Hausdorff distance of the two images.

Let $X$ and $Y$ be nonempty compact metric spaces, let $Z$ be any metric space, and let $\Phi \colon X \to Z$ and $\Psi \colon Y \to Z$ be distance-preserving maps: $d_Z(\Phi(x), \Phi(x')) = d_X(x, x')$ and $d_Z(\Psi(y), \Psi(y')) = d_Y(y, y')$ for all $x, x' \in X$ and $y, y' \in Y$. Then

$$d_{GH}(X, Y) \le d_H\bigl(\Phi(X), \Psi(Y)\bigr),$$

where $d_{GH}$ is [the Gromov–Hausdorff distance](gh-dist.md) and $d_H$ is the Hausdorff distance in $Z$,

$$d_H(A, B) = \max\Bigl(\sup_{a \in A} \inf_{b \in B} d_Z(a, b),\ \sup_{b \in B} \inf_{a \in A} d_Z(a, b)\Bigr),$$

finite here because $\Phi(X)$ and $\Psi(Y)$ are nonempty and compact.

## Sources

- A. Petrunin, [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0), SpringerBriefs in Mathematics, Springer, 2023; numbering of [arXiv:2007.09846v9](https://arxiv.org/abs/2007.09846v9), Lecture 5, §C, the inequality opening the section, before Proposition 5.11.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`GromovHausdorff.ghDist_le_hausdorffDist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/GromovHausdorff.lean#L184 "GromovHausdorff.ghDist_le_hausdorffDist").
