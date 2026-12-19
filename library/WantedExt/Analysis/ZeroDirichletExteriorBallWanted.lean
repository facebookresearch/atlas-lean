/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Topology.AnnulusShared
public import MathlibExt.Analysis.PDE.HarmonicDecay
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter

/-!
# Zero Dirichlet data outside the unit ball (wanted)

The exterior of the closed unit ball carries an explicit nonzero harmonic function vanishing on
the unit sphere, so the boundary value zero does not determine a unique harmonic function there.
-/

@[expose] public section

open MathlibExt.Topology.AnnulusShared
open MathlibExt.Analysis.AMR22Problem3027Wanted

namespace WantedExt.Analysis.ZeroDirichletExteriorBallWanted

-- **Exterior of the closed unit ball.** For a dimension $n$, the exterior of the closed unit
-- ball in $\mathbb{R}^n$ is the set of points $x$ with $\lVert x\rVert > 1$, where $\lVert x\rVert$
-- is the Euclidean norm.
private def exteriorUnitBall (n : ℕ) : Set (Amb n) := {x | 1 < ‖x‖}

-- **Radial zero-Dirichlet function outside the unit ball.** For a dimension $n \ge 2$, the
-- function $u$ on $\mathbb{R}^n$ with $u(x) = \log\lVert x\rVert$ when $n = 2$ and
-- $u(x) = \lVert x\rVert^{2-n} - 1$ when $n \ge 3$, where $\lVert x\rVert$ is the Euclidean norm.
--
-- Source: Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, §4.4,
-- pp. 107–108 (the logarithmic and power radial solutions, including additive constants),
-- https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110.
private noncomputable def zeroDirichletExterior (n : ℕ) : Amb n → ℝ :=
  fun x => if n = 2 then Real.log ‖x‖ else 1 / ‖x‖ ^ (n - 2) - 1

/-- **Zero Dirichlet data outside the unit ball.** Let $n \ge 2$ and let $D$ be the exterior of
the closed unit ball in $\mathbb{R}^n$, the set of $x$ with $\lVert x\rVert > 1$. The function $u$
with $u(x) = \log\lVert x\rVert$ when $n = 2$ and $u(x) = \lVert x\rVert^{2-n} - 1$ when
$n \ge 3$ is harmonic in $D$ (twice continuously differentiable with vanishing Laplacian),
extends continuously to the closure of $D$ with value zero on the unit sphere, and is not
identically zero on $D$. In particular, the boundary value zero does not determine a unique
harmonic function in $D$: there are two harmonic functions on $D$ differing at a point of $D$,
both continuous on the closure of $D$ and zero on the unit sphere.

Sources: Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, §4.10,
Remark 4.57(3), p. 135 (nonzero solutions for zero boundary data outside the closed unit ball),
https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=138; §4.4, pp. 107–108 (the logarithmic and
power radial solutions, including additive constants),
https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=110; see also §4.3, Example 4.11, p. 104
(invariance under addition of a constant),
https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=107. -/
public theorem_wanted zeroDirichlet_exteriorBall (n : ℕ) (hn : 2 ≤ n) :
    IsHarmonicOn (exteriorUnitBall n) (zeroDirichletExterior n) ∧
    ContinuousOn (zeroDirichletExterior n) (closure (exteriorUnitBall n)) ∧
    (∀ x ∈ Sph n, zeroDirichletExterior n x = 0) ∧
    (∃ x ∈ exteriorUnitBall n, zeroDirichletExterior n x ≠ 0) ∧
    (∃ v w : Amb n → ℝ,
      IsHarmonicOn (exteriorUnitBall n) v ∧
      IsHarmonicOn (exteriorUnitBall n) w ∧
      ContinuousOn v (closure (exteriorUnitBall n)) ∧
      ContinuousOn w (closure (exteriorUnitBall n)) ∧
      (∀ x ∈ Sph n, v x = 0) ∧ (∀ x ∈ Sph n, w x = 0) ∧
      (∃ x ∈ exteriorUnitBall n, v x ≠ w x))

end WantedExt.Analysis.ZeroDirichletExteriorBallWanted
