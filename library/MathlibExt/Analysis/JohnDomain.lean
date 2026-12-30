/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Bounded John domains

A bounded open set `Ω` in `ℝⁿ` is a John domain if every point can be joined to a fixed center
by a path that stays away from the boundary in proportion to how far it has moved from its
starting point. `IsBoundedJohnDomain` records this on main's
`MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.E n`, the Euclidean space
`EuclideanSpace ℝ (Fin n)`, with Mathlib's `Path`, `frontier` and `Metric.infDist`.

Mathlib's `Metric.infDist` to the empty set is `0`. For `n ≥ 1` the boundary of a nonempty
bounded open set is nonempty, so this convention never matters there.
-/

@[expose] public section

namespace MathlibExt.Analysis.JohnDomain

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Bounded John domain.** For a natural number $n$, a set $\Omega \subseteq \mathbb{R}^n$ is a
bounded John domain if it is open and bounded and there are a center $x_0 \in \Omega$ and a
constant $c_J \ge 1$ with the following property: for every $x \in \Omega$ there is a continuous
path $\gamma : [0, 1] \to \Omega$ with $\gamma(0) = x$ and $\gamma(1) = x_0$ such that

$$\operatorname{dist}(\gamma(t), \partial\Omega) \ge c_J^{-1} |\gamma(t) - x| \qquad
(0 \le t \le 1).$$

Here $\operatorname{dist}(y, \partial\Omega)$ is the infimum of the Euclidean distances from $y$
to the points of the boundary $\partial\Omega$, taken to be $0$ when the boundary is empty, and
$|\gamma(t) - x|$ is the displacement from the starting point, not the length travelled along the
path.

The definition is stated for every $n$. For $n \ge 1$ the boundary of a nonempty bounded open set
is nonempty, so the convention for an empty boundary never applies, and the empty set is not a
John domain since it has no center. For $n = 0$ the space $\mathbb{R}^0$ is a single point, and
the whole space, which is open and bounded with empty boundary, is a John domain: all
displacements are $0$.

Source: [J. Kinnunen, *Sobolev Spaces* (Section 5.4, Definition 5.31, printed
p. 141)][kinnunen2026sobolev] (not read; unverified). -/
def IsBoundedJohnDomain {n : ℕ} (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∃ x₀ ∈ Ω, ∃ c : ℝ, 1 ≤ c ∧ ∀ x ∈ Ω, ∃ γ : Path x x₀,
      (∀ t, γ t ∈ Ω) ∧ ∀ t, c⁻¹ * dist (γ t) x ≤ Metric.infDist (γ t) (frontier Ω)

end MathlibExt.Analysis.JohnDomain
