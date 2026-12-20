/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Basic
public import MathlibExt.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature

/-!
# Ricci curvature of a spacetime and the null convergence condition

References: O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (Ricci
curvature); Witten, arXiv:1901.03928, §5.4, eq. (5.13) (null energy condition); J. Senovilla and
D. Garfinkle, *The 1965 Penrose singularity theorem*, arXiv:1410.5226, §4, Theorem 2 (the
convergence condition (6), `R_{ρν} u^ρ u^ν ≥ 0`, for null `u`).

## Main definitions

* `Lorentzian.Spacetime.ricci S x v w`: the Ricci curvature `Ric(v, w) = tr (z ↦ R(z, v) w)`,
  with `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`.
* `Lorentzian.Spacetime.NullConvergence S`: `Ric(k, k) ≥ 0` for every null vector `k`.

## Implementation notes

The curvature is `CovariantDerivative.extendCurvature`, computed on extensions of tangent
vectors to vector fields. It is the curvature tensor, independent of the extensions, for a
connection that sends smooth vector fields to smooth ones, which every `Spacetime` connection does
(`Spacetime.connection_contMDiff`); see the documentation of
`MathlibExt.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature`.

With these conventions the unit sphere has positive Ricci curvature, and Einstein's equation
`Ric - (1/2) R g = 8π T` turns the null energy condition `T(k, k) ≥ 0` into `Ric(k, k) ≥ 0`.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M)

/-- **Ricci curvature of a spacetime.** For a spacetime with Levi-Civita connection $\nabla$ and
curvature $R(X, Y)Z = \nabla_X \nabla_Y Z - \nabla_Y \nabla_X Z - \nabla_{[X, Y]} Z$, the Ricci
curvature at $x$ of $v, w \in T_xM$ is $\operatorname{Ric}(v, w) = \operatorname{tr}(z \mapsto
R(z, v) w)$.
Source: O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*; the curvature sign
convention is that of
`CovariantDerivative.extendCurvature`. -/
def ricci (x : M) (v w : TangentSpace I x) : ℝ :=
  S.connection.extendRicci x v w

/-- **Null convergence condition.** A spacetime satisfies the null convergence condition when
$\operatorname{Ric}(k, k) \ge 0$ for every null tangent vector $k$.
Source: Senovilla-Garfinkle, arXiv:1410.5226, §4, Theorem 2 and condition (6); Witten,
arXiv:1901.03928, §5.4, eq. (5.13) (the null energy condition, which gives this condition through
Einstein's equation). -/
def NullConvergence : Prop :=
  ∀ (x : M) (k : TangentSpace I x), S.IsNull x k → 0 ≤ S.ricci x k k

end Spacetime

end Lorentzian
