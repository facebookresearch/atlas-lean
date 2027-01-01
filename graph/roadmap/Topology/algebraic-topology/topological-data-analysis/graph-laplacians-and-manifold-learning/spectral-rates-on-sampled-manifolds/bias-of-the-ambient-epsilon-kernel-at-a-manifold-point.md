# Bias of the ambient epsilon kernel at a manifold point

Use the geometry, density and kernel of the [epsilon graph comparison](epsilon-graph-comparison-parameters.md).
Thus $M\subset\mathbb R^N$ is a smooth, compact, connected, orientable submanifold
without boundary, of dimension $m\ge 2$, with the induced metric and volume $V$.
The probability law $d\mu=p\,dV$ has density $p\in C^{2,\alpha}(M)$ for some
$0 < \alpha < 1$, bounded above and bounded away from zero.

The nonnegative nonincreasing profile $\eta$ vanishes outside $[0,1]$, is Lipschitz
on $[0,1]$ and satisfies $\eta(1/2)>0$. It may jump to zero just beyond $1$. Use

$$
\int_{\mathbb R^m}\eta(|z|)\,dz=1,\qquad
\sigma=\int_{\mathbb R^m}z_1^2\eta(|z|)\,dz.
$$

Let $i_0$ be the injectivity radius, $R$ the reach and $K>0$ a bound on the absolute
sectional curvature. For sufficiently small $\varepsilon>0$ with
$2\varepsilon < \min\{1,i_0,K^{-1/2},R/2\}$ and fixed real $f\in C^3(M)$, put

$$
\bar L_\varepsilon f(x)=\frac{1}{\varepsilon^{m+2}}\int_M
\eta\left(\frac{|x-y|}{\varepsilon}\right)(f(x)-f(y))\,d\mu(y),
\qquad \Delta_p f=-\frac{1}{2p}\operatorname{div}(p^2\nabla f).
$$

Here $|x-y|$ is the ambient Euclidean distance. There is a constant $B_f>0$,
independent of $x$ and $\varepsilon$, such that

$$
\sup_{x\in M}|\bar L_\varepsilon f(x)-\sigma\Delta_p f(x)|\le B_f\varepsilon.
$$

With $\Delta_M=\operatorname{div}\nabla$, the comparison term is
$-\sigma\bigl(p\Delta_M f/2+\langle\nabla p,\nabla f\rangle\bigr)$.
The dependence of $B_f$ on $f$ is through local $C^3$ bounds and a Lipschitz bound.

## Depends on

- [Comparison parameters for the unnormalized epsilon graph](epsilon-graph-comparison-parameters.md): only the manifold, probability law, profile, bandwidth and operator conventions.
- [Riemannian volume](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Riemannian gradient](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Uniqueness of the Levi-Civita connection](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Maximal geodesics and smooth dependence on initial data](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/maximal-geodesic-from-initial-data.md)
- [The differential at zero and normal neighborhoods](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Distance from the center of a normal ball](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/radial-minimisation/distance-from-the-centre.md)
- [The inverse function theorem](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md): apply in local coordinates to the exponential with varying base point.
- [Compactness by finite subcovers](../../../../compactness/compact-subsets/finite-subcover.md)
- [Hausdorff measure bound for a Lipschitz image](../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/hausdorff-measure-bound-for-a-lipschitz-image.md)
- [Area formula for locally Lipschitz maps](../../../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/area-formula-for-locally-lipschitz-maps.md)
- [Taylor's theorem with the Lagrange remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): apply along radial geodesics.
- [Covariant Hessian](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian.md)

## Sources

- J. Calder and N. García Trillos, [*Improved spectral convergence rates for graph Laplacians on $\varepsilon$-graphs and $k$-NN graphs*](https://doi.org/10.1016/j.acha.2022.02.004), Appl. Comput. Harmon. Anal. 60 (2022), 123–175, [arXiv:1910.13476v2](https://arxiv.org/pdf/1910.13476v2#page=17), Theorem 3.3, (3.11), and Lemmas 3.4–3.5, pp. 17–18, using Lemma 3.1, p. 16 (not read; unverified).

The uniform bias estimate is derived here.
