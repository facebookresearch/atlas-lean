# Gromov–Hausdorff distance between compact metric spaces

The Gromov–Hausdorff distance between two nonempty compact metric spaces is the infimum of the Hausdorff distances between isometric copies of them, here taken in the space $\ell^\infty(\mathbb{R})$ of bounded real sequences.

Let $\ell^\infty(\mathbb{R})$ be the space of bounded real sequences $(a_n)_{n \in \mathbb{N}}$ with the metric $\|a - b\|_\infty = \sup_n |a_n - b_n|$. For nonempty compact subsets $A, B \subseteq \ell^\infty(\mathbb{R})$, write

$$d_H(A, B) = \max\Bigl(\sup_{a \in A} \inf_{b \in B} \|a - b\|_\infty,\ \sup_{b \in B} \inf_{a \in A} \|a - b\|_\infty\Bigr)$$

for their Hausdorff distance, which is finite. The **Gromov–Hausdorff space** $\mathrm{GH}$ is the set of nonempty compact subsets of $\ell^\infty(\mathbb{R})$ up to isometry: two such subsets, each with the metric restricted from $\ell^\infty(\mathbb{R})$, give the same point of $\mathrm{GH}$ exactly when there is a distance-preserving bijection between them. Write $[A]$ for the point given by $A$. The distance between two points $p, q \in \mathrm{GH}$ is

$$d(p, q) = \inf \bigl\{\, d_H(A, B) : A, B \subseteq \ell^\infty(\mathbb{R}) \text{ nonempty and compact},\ [A] = p,\ [B] = q \,\bigr\},$$

an infimum of a nonempty set of nonnegative reals.

Every nonempty compact metric space $X$ has a distance-preserving map into $\ell^\infty(\mathbb{R})$ (the Kuratowski embedding, which needs a dense sequence in $X$, and $X$ is separable); its image is a nonempty compact subset, and $[X] \in \mathrm{GH}$ denotes its point. A nonempty compact $A \subseteq \ell^\infty(\mathbb{R})$ has $[A] = [X]$ exactly when $A$ is isometric to $X$.

For nonempty compact metric spaces $X$ and $Y$, the **Gromov–Hausdorff distance** is

$$d_{GH}(X, Y) = d([X], [Y]),$$

that is, the infimum of $d_H(A, B)$ over all nonempty compact $A, B \subseteq \ell^\infty(\mathbb{R})$ with $A$ isometric to $X$ and $B$ isometric to $Y$.

## Sources

- A. Petrunin, [*Pure Metric Geometry*](https://doi.org/10.1007/978-3-031-39162-0), SpringerBriefs in Mathematics, Springer, 2023; numbering of [arXiv:2007.09846v9](https://arxiv.org/abs/2007.09846v9), Lecture 5, §A, Definition 5.1, which takes the infimum over all metric spaces containing isometric copies of $X$ and $Y$; copies in $\ell^\infty(\mathbb{R})$ are among those, and [the bound by Hausdorff distances in any metric space](gh-dist-le-hausdorff-dist.md) gives the reverse inequality, so the two infima agree.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`GromovHausdorff.ghDist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/GromovHausdorff.lean#L175 "GromovHausdorff.ghDist").
