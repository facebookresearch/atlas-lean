# Quasi-isometry invariance of the space of ends

Every quasi-isometry $f : X \to Y$ between proper geodesic metric spaces induces a canonical homeomorphism $\operatorname{Ends}(f)$ from $\operatorname{Ends}(X)$ to $\operatorname{Ends}(Y)$; in particular, the space of ends and number of ends $e(G)$ of a finitely generated group are independent of the finite generating set and invariant under quasi-isometry.

Let $(X, d_X)$ and $(Y, d_Y)$ be proper geodesic metric spaces, and let $f : X \to Y$ be a $(\lambda, C)$-quasi-isometry with $\lambda \ge 1$, $C \ge 0$, and quasi-inverse $g : Y \to X$.

**Theorem (Bridson–Haefliger, Proposition I.8.29).** For every proper continuous ray $r : [0, \infty) \to X$, choose a subdivision $0 = t_0 < t_1 < t_2 < \cdots \to \infty$ such that $d_X(r(t_n), r(t_{n+1})) \le 1$ for every $n \ge 0$ (for example, $t_n = n$ when $r$ is a unit-speed geodesic ray). Connecting each consecutive pair $f(r(t_n))$ and $f(r(t_{n+1}))$ by a geodesic segment in $Y$ (which has length at most $\lambda + C$) yields a proper ray $\tilde{r}$ in $Y$ whose end class $[\tilde{r}] \in \operatorname{Ends}(Y)$ depends only on the end class $[r] \in \operatorname{Ends}(X)$ and not on the subdivision or connecting geodesics. The induced map

$$
\operatorname{Ends}(f) : \operatorname{Ends}(X) \longrightarrow \operatorname{Ends}(Y), \qquad [r] \longmapsto [\tilde{r}],
$$

is a homeomorphism with inverse $\operatorname{Ends}(g)$.

**Corollary.** For any finitely generated group $G$, the space of ends $\operatorname{Ends}(G) = \operatorname{Ends}(G, S)$ (up to homeomorphism) and the number of ends $e(G) = e(G, S)$ do not depend on the choice of finite generating set $S$. Moreover, if two finitely generated groups $G$ and $H$ are quasi-isometric, then $\operatorname{Ends}(G) \cong \operatorname{Ends}(H)$ and $e(G) = e(H)$.

## Depends on

- [Ends of locally compact spaces](../../../../Topology/compactness/ends-of-locally-compact-spaces.md)
- [Space of ends of a finitely generated group](ends-of-a-finitely-generated-group.md)
- [Quasi-isometry](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometry.md)
- [Complete, locally compact geodesic spaces are proper](../../../metric-geometry/geodesics-in-metric-spaces/properness-of-geodesic-spaces/proper-space.md)
- [Quasi-isometric finitely generated groups](../../actions-and-coarse-geometry/quasi-isometric-groups/quasi-isometric-finitely-generated-groups.md)

## Proof depends on

- [Ends of locally compact spaces](../../../../Topology/compactness/ends-of-locally-compact-spaces.md)
- [Space of ends of a finitely generated group](ends-of-a-finitely-generated-group.md)
- [Quasi-isometry](../../../metric-geometry/coarse-geometry/quasi-isometries/is-quasi-isometry.md)
- [Complete, locally compact geodesic spaces are proper](../../../metric-geometry/geodesics-in-metric-spaces/properness-of-geodesic-spaces/proper-space.md)
- [Change of finite generating set is bi-Lipschitz](../../actions-and-coarse-geometry/comparing-generating-sets/exists-word-length-bilipschitz.md)

## Sources

- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter I.8, Proposition I.8.29.
- Clara Löh, *Geometric Group Theory: An Introduction*, Universitext, Springer, 2017, [DOI 10.1007/978-3-319-72254-2](https://doi.org/10.1007/978-3-319-72254-2), Section 8.2.
