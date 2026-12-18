# Hausdorff measure on an embedded C¹ submanifold

On an embedded $C^1$ submanifold of Euclidean space, the normalized Hausdorff measure of the submanifold's dimension is its volume measure: in a local parametrization $\psi$ it has the density $\sqrt{\det(\partial_i \psi \cdot \partial_j \psi)}$ with respect to Lebesgue measure.

Let $n \ge 1$ and $k \ge 0$ be integers, and let $M \subseteq \mathbb R^{n+k}$ be an $n$-dimensional embedded $C^1$ submanifold: every point of $M$ lies in the image of a local parametrization, that is, an injective continuously differentiable map $\psi : V \to \mathbb R^{n+k}$ on an open set $V \subseteq \mathbb R^n$ whose derivative has rank $n$ at every point, such that $\psi(V) = W \cap M$ for some open set $W \subseteq \mathbb R^{n+k}$ and the inverse map $\psi(V) \to V$ is continuous. Write $\mathcal H^n$ for the normalized $n$-dimensional Hausdorff measure on $\mathbb R^{n+k}$. Then for every local parametrization $\psi$ of $M$ and every Borel set $A \subseteq \psi(V)$,

$$\mathcal H^n(A) = \int_{\psi^{-1}(A)} \sqrt{\det\big(\partial_i \psi(\xi) \cdot \partial_j \psi(\xi)\big)_{i, j = 1}^{n}}\; d\xi,$$

the integral being the lower Lebesgue integral of a nonnegative function with respect to Lebesgue measure on $\mathbb R^n$, with values in $[0, \infty]$; both sides may be infinite. So $\mathcal H^n$, restricted to the Borel subsets of $M$, is the volume measure of $M$ for the metric $g_{ij} = \partial_i \psi \cdot \partial_j \psi$ that $M$ inherits from $\mathbb R^{n+k}$. For $n = 2$ and $k = 1$ it is the area measure of an embedded $C^1$ surface in $\mathbb R^3$.

## Depends on

- [Normalized Hausdorff measure](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/normalized-hausdorff-measure.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative on Euclidean coordinate space](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Lower Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../measures/measures-and-countable-additivity/measures/measure.md): the statement identifies two measures on the Borel subsets of $M$.

## Proof depends on

- [Mean-value estimate from Gâteaux derivatives along a segment](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-estimate-from-gateaux-derivatives.md): $\psi$ is Lipschitz on every closed ball contained in $V$, where its continuous derivative is bounded.
- The [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md) and the [extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): a closed ball contained in $V$ is compact, so the norm of the continuous derivative of $\psi$ attains a maximum on it, which bounds the derivative there.
- [Continuous maps are Borel measurable](../../measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): $\psi^{-1}(A)$ is a Borel subset of $V$ for a Borel set $A$, so the area formula applies to it.
- [Area formula for locally Lipschitz maps](area-formula-for-locally-lipschitz-maps.md): applied to $\psi$ on $\psi^{-1}(A)$, where $\psi$ is injective, so the multiplicity is the indicator function of $A$, whose lower integral is $\mathcal H^n(A)$ by the [integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md) with $c = 1$, $A$ being Borel; its Jacobian $\sqrt{\det(D\psi^{\mathsf T} D\psi)}$ is the density above.
- [Second-countable topological space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md): for the identification on all Borel subsets of $M$, countably many images of local parametrizations cover $M$, a subspace of the second-countable space $\mathbb R^{n+k}$ (Mathlib's `TopologicalSpace.isOpen_iUnion_countable`); a Borel set $A \subseteq M$ splits into pairwise disjoint Borel pieces, each in one of these images (Mathlib's `disjointed`, `disjoint_disjointed` and `iUnion_disjointed`), and both measures are countably additive.
- The [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md), [the image of a compact subset under a map continuous on it](../../../Topology/compactness/compact-subsets/image-of-compact-subset.md) and [a compact subset of a Hausdorff space is closed](../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md): each image $\psi(V)$ is a Borel subset of $\mathbb R^{n+k}$, because $V$ is a countable union of closed balls, which are compact, and their images are compact, hence closed; a Borel subset of $M$ lying in $\psi(V)$ is then a Borel subset of $\mathbb R^{n+k}$ (Mathlib's `MeasurableSet.subtype_image`), as the pieces above require.

## Sources

- L. Simon, *Introduction to Geometric Measure Theory*, lecture notes, version © 2017, 2018, PDF dated 7 March 2018, [Chapter 2, §3, Example 3.5(2), pp. 60–61](https://math.stanford.edu/~lms/ntu-gmt-text.pdf), which proves the identity by the area formula (Theorem 3.3, p. 57), with the local parametrizations ("local coordinate representations") of an embedded $C^q$ submanifold defined in §4, (4.1), p. 61, and the normalization of Hausdorff measure in Chapter 1, §2, equations (2.1)–(2.2), p. 11, under which it agrees with Lebesgue measure on $\mathbb R^n$ (Theorem 2.6, p. 12).
