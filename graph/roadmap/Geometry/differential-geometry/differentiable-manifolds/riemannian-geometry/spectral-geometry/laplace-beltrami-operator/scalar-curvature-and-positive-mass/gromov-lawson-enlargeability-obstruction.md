# Gromov–Lawson enlargeability obstruction and positive scalar curvature surgery

Every closed enlargeable spin manifold, including every torus $T^n$ ($n \ge 2$) and every closed spin manifold of nonpositive sectional curvature, admits no metric of positive scalar curvature, and any metric with $R_g \ge 0$ is flat; conversely, positive scalar curvature is preserved under smooth surgery in codimension at least three.

Let $M$ be a closed, connected, oriented smooth $n$-dimensional manifold without boundary ($n \ge 2$). Recall that $M$ is **enlargeable** if for some (equivalently every) Riemannian metric $g_0$ on $M$ and every $\varepsilon > 0$, there exists a finite covering $\pi : \tilde M \to M$ (with lifted metric $\tilde g_0 = \pi^* g_0$) and a smooth map $f : (\tilde M, \tilde g_0) \to (S^n(1), g_{\mathrm{std}})$ of nonzero degree that is $\varepsilon$-contracting ($|df(v)| \le \varepsilon |v|_{\tilde g_0}$ for all $v \in T\tilde M$).

1. (**Gromov–Lawson enlargeability obstruction.**) If $M$ is a closed enlargeable spin $n$-manifold ($n \ge 2$), then $M$ admits no smooth Riemannian metric of strictly positive scalar curvature. Moreover, every smooth Riemannian metric $g$ on $M$ with $R_g \ge 0$ everywhere is flat ($\operatorname{Rm}_g \equiv 0$). In particular, for every $n \ge 2$, the $n$-torus $T^n$, every connected sum $T^n \# X$ with $X$ spin, and every closed spin manifold admitting a metric of nonpositive sectional curvature admits no metric of positive scalar curvature.
2. (**Gromov–Lawson codimension-$3$ surgery theorem.**) If a smooth $n$-manifold $M$ ($n \ge 3$) admits a metric of strictly positive scalar curvature and $M'$ is obtained from $M$ by smooth surgery along an embedded sphere $S^p \hookrightarrow M$ with trivial normal bundle of codimension $q = n - p \ge 3$, then $M'$ also admits a metric of strictly positive scalar curvature (proved independently by Schoen–Yau).

## Depends on

- [Lichnerowicz–Weitzenböck formula and Â-genus obstruction to positive scalar curvature](lichnerowicz-weitzenbock-and-ahat-obstruction.md)
- [Manifolds admitting a metric of positive scalar curvature](../../../curvature-of-riemannian-manifolds/admits-positive-scalar-curvature-metric.md)
- [Round Sphere Metric](../../../conformal-classes-of-riemannian-metrics/round-sphere-metric.md)

## Proof depends on

- [Lichnerowicz–Weitzenböck formula and Â-genus obstruction to positive scalar curvature](lichnerowicz-weitzenbock-and-ahat-obstruction.md)
- [Sectional curvature](../../../curvature-of-riemannian-manifolds/sectional-curvature.md)

## Expansion

A complete expansion should decompose the proof into:

1. The twisted Lichnerowicz–Weitzenböck formula $D_E^2 = \nabla^*\nabla + \frac{1}{4} R_g + \mathcal{R}^E$ for the Dirac operator twisted by a Hermitian vector bundle $(E, \nabla^E)$ with curvature $R^E$, and the pointwise bound $\|\mathcal{R}^E\| \le C(n)\,\|R^E\|$.
2. Construction of a complex vector bundle $E_0 \to S^n$ with nonvanishing top Chern class (in even dimension $n$, reducing odd $n$ via $M \times S^1$) so that $E = f^* E_0$ on $\tilde M$ satisfies $\|R^E\| \le C \varepsilon^2$ while $\operatorname{ind}(D_E^+) = \int_{\tilde M} \hat{\mathbf{A}}(\tilde M)\operatorname{ch}(E) \ne 0$, contradicting $D_E^2 > 0$ for $\varepsilon$ small when $R_g > 0$.
3. Kazdan–Warner conformal deformation (or Ricci flow) proving that a non-Ricci-flat metric with $R_g \ge 0$ can be deformed to $R > 0$, combined with the Cheeger–Gromoll splitting theorem to upgrade $\operatorname{Ric}_g \equiv 0$ on enlargeable manifolds to flatness.
4. The Gromov–Lawson torpedo-metric construction on $S^p \times D^q$ ($q \ge 3$) interpolating smoothly from a positive-scalar-curvature tubular neighborhood metric to a product of round spheres $S^p \times S^{q-1}(\delta)$.

## Sources

- M. Gromov and H. B. Lawson Jr., [*Spin and scalar curvature in the presence of a fundamental group. I*](https://doi.org/10.2307/1971198), Ann. of Math. (2) 111 (1980), 209–230, Theorem A and Corollary A.
- M. Gromov and H. B. Lawson Jr., [*The classification of simply connected manifolds of positive scalar curvature*](https://doi.org/10.2307/1971103), Ann. of Math. (2) 111 (1980), 423–434, Theorem A.
- M. Gromov and H. B. Lawson Jr., [*Positive scalar curvature and the Dirac operator on complete Riemannian manifolds*](https://doi.org/10.1007/BF02953774), Publ. Math. IHÉS 58 (1983), 83–196, §§5–6.
- H. B. Lawson Jr. and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. IV, §§5–6, Theorems 5.5 and 5.10.
