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
- [A complex vector bundle over an even-dimensional sphere with nonzero top-degree Chern character](even-sphere-complex-bundle-chern-character.md)
- [A squared contraction bound for pullbacks of two-forms](two-form-pullback-comass-bound.md)

## Expansion

1. Establish the twisted Lichnerowicz–Weitzenböck identity $D_E^2=\nabla^*\nabla+\tfrac14R_g+\mathcal R^E$ and the pointwise estimate $\|\mathcal R^E\|\le C(n)\|R^E\|$ for the curvature of the unitary twisting connection.
2. In dimension $n=2m$, relate the nonzero top-degree Chern character of the complex vector bundle $E_0\to S^{2m}$ to $c_m(E_0)$. For $E=f^*E_0$ on the finite cover, use curvature naturality and the squared comass estimate to obtain $\|R^E\|\le C\varepsilon^2$. Compute the chiral index $\operatorname{ind}(D_E^+)=\langle\hat A(T\tilde M)\operatorname{ch}(E),[\tilde M]\rangle$ and compare it with the rank of $E$ times the untwisted index to isolate the nonzero degree term. Under positive scalar curvature, the untwisted index vanishes, while the small-curvature estimate forces the twisted index to vanish for sufficiently small $\varepsilon$. Justify the odd-dimensional reduction by verifying that passage to $M\times S^1$ preserves spin, finite-cover enlargeability, and positive scalar curvature for the product metric.
3. Establish the deformation from nonnegative scalar curvature to strictly positive scalar curvature when the initial metric is not Ricci flat, by a Kazdan–Warner deformation argument or by Ricci flow. Separately, use the Cheeger–Gromoll splitting theorem to justify the upgrade from Ricci flatness to flatness under the enlargeability hypothesis.
4. Construct the torpedo metric for $S^p\times D^q$, with $q=n-p\ge 3$, and prove that the interpolation from the original positive-scalar-curvature tubular metric to a product collar with round cross-section $S^p\times S^{q-1}(\delta)$ is smooth and preserves strictly positive scalar curvature.

## Sources

- M. Gromov and H. B. Lawson Jr., [*Spin and scalar curvature in the presence of a fundamental group. I*](https://doi.org/10.2307/1971198), Ann. of Math. (2) 111 (1980), 209–230, Theorem A and Corollary A.
- M. Gromov and H. B. Lawson Jr., [*The classification of simply connected manifolds of positive scalar curvature*](https://doi.org/10.2307/1971103), Ann. of Math. (2) 111 (1980), 423–434, Theorem A.
- M. Gromov and H. B. Lawson Jr., [*Positive scalar curvature and the Dirac operator on complete Riemannian manifolds*](https://doi.org/10.1007/BF02953774), Publ. Math. IHÉS 58 (1983), 83–196, §§5–6.
- H. B. Lawson Jr. and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. IV, §§5–6, Theorems 5.5 and 5.10.
