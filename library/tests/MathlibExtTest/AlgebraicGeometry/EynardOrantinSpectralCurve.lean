/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.EynardOrantinSpectralCurve

open scoped ContDiff

open WantedExt.AlgebraicGeometry.EynardOrantinSpectralCurve

universe u

-- The bidifferential of a regular spectral curve is a fundamental bidifferential, and
-- both maps are meromorphic.
example {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace ℂ S] [IsManifold (modelWithCornersSelf ℂ ℂ) ω S]
    {x y : S → OnePoint ℂ} {B : Bidifferential S}
    (h : (regularSpectralCurve S).1 x y B) :
    IsMeromorphicMap x ∧ IsMeromorphicMap y ∧ IsFundamentalBidifferential B := by
  obtain ⟨hx, hy, -, -, -, hB⟩ := ((regularSpectralCurve S).2 x y B).1 h
  exact ⟨hx, hy, hB⟩

-- The predicate holds by its definition once its clauses do.
example {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace ℂ S] [IsManifold (modelWithCornersSelf ℂ ℂ) ω S]
    {x y : S → OnePoint ℂ} {B : Bidifferential S}
    (h : IsMeromorphicMap x ∧ IsMeromorphicMap y ∧
        (ramificationLocus x).Finite ∧
        (∀ a ∈ ramificationLocus x, ∀ e ∈ atlas ℂ S, a ∈ e.source →
          x a ≠ OnePoint.infty ∧ y a ≠ OnePoint.infty ∧
          AnalyticAt ℂ (coordinateFunction x e) (e a) ∧
          AnalyticAt ℂ (coordinateFunction y e) (e a) ∧
          meromorphicOrderAt (deriv (coordinateFunction x e)) (e a) = (1 : ℤ) ∧
          deriv (coordinateFunction y e) (e a) ≠ 0) ∧
        (∀ a ∈ ramificationLocus x, ∃ U σ,
          IsLocalGaloisInvolution x a U σ ∧
          (∀ V τ, IsLocalGaloisInvolution x a V τ → Filter.EventuallyEq (nhds a) σ τ)) ∧
        IsFundamentalBidifferential B) :
    (regularSpectralCurve S).1 x y B :=
  ((regularSpectralCurve S).2 x y B).2 h
