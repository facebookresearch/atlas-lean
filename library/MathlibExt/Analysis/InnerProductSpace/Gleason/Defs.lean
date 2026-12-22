/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/Gleason.lean` (leanprover/lean-eval, https://github.com/leanprover/lean-eval),
revision `38361be884302c7edce1908c4aef8296eb2cb27e`, problems `gleason_theorem_finite` and
`gleason_theorem_separable` (submitter Kim Morrison).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
lean-eval ships no `NOTICE` file.
Changes made: the definitions are placed in the `MathlibExt.Analysis.GleasonWanted.Analysis`
namespace and moved here from `WantedExt/Analysis/GleasonWanted.lean`; they are unchanged.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Trace

/-!
# Definitions for Gleason's theorem

The notions in the statements of Gleason's theorem (`Gleason/Finite.lean`,
`Gleason/Separable.lean`): orthogonal projections, frame functions on the projections and on the
unit sphere of a complex Hilbert space, and the real part of the trace of an operator on a
finite-dimensional space.
-/

@[expose] public section

-- The declaration names are kept from the wanted statements these definitions served.
set_option linter.dupNamespace false

namespace MathlibExt.Analysis.GleasonWanted
namespace Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Orthogonal projection.** A continuous linear operator $P$ on a complex Hilbert space $H$ is
an orthogonal projection if it is idempotent, $P^2 = P$, and self-adjoint, $P^* = P$. -/
def IsOrthProj (P : H →L[ℂ] H) : Prop :=
  IsIdempotentElem P ∧ IsSelfAdjoint P

/-- **Frame function on projections.** Let $H$ be a complex Hilbert space. A frame function on
the projection lattice of $H$ is a function $\mu$ from the continuous linear operators on $H$ to
$\mathbb{R}$ such that $\mu(P) \ge 0$ for every orthogonal projection $P$ on $H$,
$\mu(P + Q) = \mu(P) + \mu(Q)$ for all orthogonal projections $P$ and $Q$ on $H$ with $PQ = 0$,
and $\mu(I) = 1$ for the identity operator $I$ on $H$.

Only the values of $\mu$ on orthogonal projections are constrained. In finite dimensions every
orthogonal family of nonzero projections is finite, so additivity on orthogonal pairs already
yields countable additivity. -/
structure FrameFunction (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  μ : (H →L[ℂ] H) → ℝ
  nonneg : ∀ P : H →L[ℂ] H, IsOrthProj P → 0 ≤ μ P
  additive : ∀ P Q : H →L[ℂ] H, IsOrthProj P → IsOrthProj Q → P * Q = 0 →
    μ (P + Q) = μ P + μ Q
  normalized : μ (1 : H →L[ℂ] H) = 1

/-- **Real part of the trace.** For a continuous linear operator $A$ on a finite-dimensional
complex Hilbert space $H$, let $\operatorname{tr}(A) \in \mathbb{C}$ be the trace of $A$ as a
$\mathbb{C}$-linear map on $H$. The real part of the trace of $A$ is the real number
$\operatorname{Re} \operatorname{tr}(A)$. -/
noncomputable def reTr [FiniteDimensional ℂ H] (A : H →L[ℂ] H) : ℝ :=
  (LinearMap.trace ℂ H A.toLinearMap).re

/-- **Frame function on the unit sphere.** Let $H$ be a complex Hilbert space. A frame function
on the unit sphere of $H$ is a function $f$ from the unit vectors of $H$ to $\mathbb{R}$ such that
$f(x) \ge 0$ for every unit vector $x$ in $H$ and, for every Hilbert basis $(b_i)_{i \in \iota}$
of $H$, the family $(f(b_i))_{i \in \iota}$ is unconditionally summable with sum $1$.

This is Gleason's 1957 notion of a frame function, normalized to weight $1$ and required to be
non-negative. -/
structure SphereFrameFunction (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  f : Metric.sphere (0 : H) 1 → ℝ
  nonneg : ∀ x : Metric.sphere (0 : H) 1, 0 ≤ f x
  basis_sum : ∀ {ι : Type*} (b : HilbertBasis ι ℂ H),
    HasSum
      (fun i : ι => f ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.norm_eq_one i)⟩)
      1

end Analysis

end MathlibExt.Analysis.GleasonWanted
