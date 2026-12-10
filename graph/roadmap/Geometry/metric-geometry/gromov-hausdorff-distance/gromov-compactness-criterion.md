# Gromov's compactness criterion: uniformly totally bounded families are totally bounded

A family of compact metric spaces with uniformly bounded diameters, each coverable by a uniformly bounded number of balls of any given radius, is totally bounded for the Gromov–Hausdorff distance.

Let $\mathrm{GH}$ be the Gromov–Hausdorff space with [its metric](gh-space-metric.md). For $p \in \mathrm{GH}$, let $X_p$ be the nonempty compact metric space representing $p$ (a nonempty compact subset of $\ell^\infty(\mathbb{R})$ in the class $p$, fixed once and for all). Let $t \subseteq \mathrm{GH}$, let $C$ be a real number, let $(u_n)_{n \in \mathbb{N}}$ be real numbers with $u_n \to 0$, and let $(K_n)_{n \in \mathbb{N}}$ be natural numbers. Suppose that for every $p \in t$:

1. $\operatorname{diam} X_p \le C$;
2. for every $n$, there is a set $S \subseteq X_p$ with at most $K_n$ elements such that $X_p$ is the union of the open balls $B(x, u_n) = \{ y \in X_p : d(x, y) < u_n \}$ with $x \in S$.

Then $t$ is totally bounded: for every $\varepsilon > 0$, $t$ is covered by finitely many balls of radius $\varepsilon$ of $\mathrm{GH}$.

An open ball of radius $u_n \le 0$ is empty, so when $t$ is nonempty the second condition forces $u_n > 0$ for every $n$. The set $t$ need not be closed.

## Sources

- A. Petrunin, [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0), SpringerBriefs in Mathematics, Springer, 2023; numbering of [arXiv:2007.09846v9](https://arxiv.org/abs/2007.09846v9), Lecture 5, §E, Definition 5.17 (uniformly totally bounded families) and §F, Theorem 5.21 (Gromov selection theorem), whose "if" direction, for a closed family, is the compact form of this statement.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`GromovHausdorff.totallyBounded`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/GromovHausdorff.lean#L734 "GromovHausdorff.totallyBounded").
