# Upper semicontinuity of the admissible differential pairing

Fix $\kappa\in\mathbb R$. Let $X$ and $X_j$, for integers $j\ge 1$, be nonempty compact finite-dimensional $\mathrm{CBB}(\kappa)$ Alexandrov spaces isometrically embedded in a common metric space $(Z,d_Z)$. Suppose $d_H^Z(X_j,X)\to 0$ and $p_j\in X_j$ converges in $Z$ to $p\in X$. For nonempty compact subsets $C,D\subseteq Z$, the Hausdorff distance used here is $d_H^Z(C,D)=\max\{\sup_{x\in C}\inf_{y\in D}d_Z(x,y),\sup_{y\in D}\inf_{x\in C}d_Z(x,y)\}$.

Let $f,h$ be admissible scalar functions on an open neighborhood of $p$ in $X$, with chosen representations. For each closed set $A$ in either representation choose a nonempty closed set $A_j\subseteq X_j$ with $d_H^Z(A_j,A)\to 0$. Define $f_j,h_j$ by replacing each defining set by its chosen lift and keeping its coefficient and scalar function unchanged. For all sufficiently large $j$, these representations are admissible on a neighborhood of $p_j$. For the differential pairings computed with the chosen representations in the spaces of directions at $p$ and $p_j$, respectively, one has

$$
P_p(f,h)\ge\limsup_{j\to\infty}P_{p_j}(f_j,h_j).
$$

## Depends on

- [Alexandrov space of curvature bounded below](alexandrov-space-curvature-bounded-below.md)
- [Space of directions as a metric completion](completed-space-of-directions.md)
- [Metric tangent cone at a point](metric-tangent-cone.md)
- [Admissible scalar functions on Alexandrov spaces](admissible-distance-function.md)
- [Differential pairing for admissible scalar functions](admissible-differential-pairing.md)

## Proof depends on

- [Toponogov–Burago–Gromov–Perelman globalization theorem](toponogov-globalization-for-alexandrov-spaces.md)

## Sources

- V. Kapovitch, "Perelman's stability theorem", Surveys in Differential Geometry XI (2007), 103–136, doi:10.4310/SDG.2006.v11.n1.a5, §5, Lemma 5.2.
