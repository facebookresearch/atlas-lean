/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.BoundaryDifferentialForms

@[expose] public noncomputable section

namespace WantedExt.Geometry.BoundaryDifferentialFormsWanted

open scoped Manifold ContDiff

/-- **Forms on a manifold with smooth boundary: coordinate expansion and boundary tangent space.**
On a smooth manifold of dimension $n$ with smooth boundary, in every chart and at every point the
local representative of a $k$-form $\alpha$ is $\sum_I a_I\,du_I$ over increasing multi-indices $I$,
with $a_I$ its value on the basis vectors $e_I$; at a boundary point the tangent space to the
boundary has dimension $n - 1$ and, in every smooth chart, consists of the vectors whose image has
normal coordinate $0$.

Mathlib's half-space has normal coordinate $0$; permuting coordinates gives Sjamaar's
last-coordinate convention. Here the dimension $n$ is positive.

Sources: R. Sjamaar, *Manifolds and Differential Forms*, revised 2017,
https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf: Theorem 7.14, Example 7.15 and
Definition 7.16 (forms as alternating maps on tangent spaces, depending smoothly on the point, and
their coordinate expansion), and §9.1 (the half-space, boundary points and the tangent space to the
boundary). The coordinate expansion is stated here for every form, without the source's smoothness;
the vanishing of a wedge containing the normal differential on boundary vectors is derived here. -/
public theorem_wanted boundaryFormCalculus (n : ℕ) [NeZero n] (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] :
    BoundaryFormCalculus n M

end WantedExt.Geometry.BoundaryDifferentialFormsWanted
