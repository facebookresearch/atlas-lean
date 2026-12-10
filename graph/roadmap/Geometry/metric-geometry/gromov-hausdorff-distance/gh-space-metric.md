# The Gromov–Hausdorff distance is a metric on isometry classes

The Gromov–Hausdorff space, the nonempty compact metric spaces up to isometry, is a metric space under the Gromov–Hausdorff distance.

Let $\mathrm{GH}$ be the set of nonempty compact subsets of $\ell^\infty(\mathbb{R})$ up to isometry, with

$$d(p, q) = \inf \bigl\{\, d_H(A, B) : [A] = p,\ [B] = q \,\bigr\},$$

the infimum of Hausdorff distances over nonempty compact representatives $A, B \subseteq \ell^\infty(\mathbb{R})$ of $p$ and $q$, as in [the Gromov–Hausdorff distance](gh-dist.md). Then $d$ is a metric on $\mathrm{GH}$: for all $p, q, r \in \mathrm{GH}$,

1. $d(p, p) = 0$;
2. $d(p, q) = d(q, p)$;
3. $d(p, r) \le d(p, q) + d(q, r)$;
4. if $d(p, q) = 0$, then $p = q$.

$\mathrm{GH}$ carries the topology, uniform structure and bounded sets that this metric defines.

## Sources

- A. Petrunin, [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0), SpringerBriefs in Mathematics, Springer, 2023; numbering of [arXiv:2007.09846v9](https://arxiv.org/abs/2007.09846v9), Lecture 5, §A, Theorem 5.2 (stated there for isometry classes of compact metric spaces).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`GromovHausdorff.instMetricSpaceGHSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/GromovHausdorff.lean#L392 "GromovHausdorff.instMetricSpaceGHSpace").
