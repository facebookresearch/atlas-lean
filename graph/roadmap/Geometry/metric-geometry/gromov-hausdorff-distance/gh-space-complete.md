# The Gromov–Hausdorff space is complete

Every Cauchy sequence of nonempty compact metric spaces, for the Gromov–Hausdorff distance, converges to a nonempty compact metric space.

Let $\mathrm{GH}$ be the set of isometry classes of nonempty compact metric spaces, realised as nonempty compact subsets of $\ell^\infty(\mathbb{R})$ up to isometry, with [the Gromov–Hausdorff metric](gh-space-metric.md). Then $\mathrm{GH}$ is complete: every sequence $(p_n)$ in $\mathrm{GH}$ such that for every $\varepsilon > 0$ there is $N$ with $d(p_m, p_n) < \varepsilon$ for all $m, n \ge N$ converges to some $p \in \mathrm{GH}$.

## Sources

- A. Petrunin, [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0), SpringerBriefs in Mathematics, Springer, 2023; numbering of [arXiv:2007.09846v9](https://arxiv.org/abs/2007.09846v9), Lecture 5, §F, Lemma 5.22.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`GromovHausdorff.instCompleteSpaceGHSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/GromovHausdorff.lean#L937 "GromovHausdorff.instCompleteSpaceGHSpace").
