/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSectionFacts

@[expose] public noncomputable section

/-!
# The Riemann–Roch lower bound for global sections

On a proper curve with constant global functions, a vector bundle `E` of rank `r` has at least
`deg E + r (1 - g)` linearly independent global sections.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.WantedExt.AlgebraicGeometry.HermitianModels

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsProperCurve f] [HasConstantGlobalSections f]

omit [_root_.AlgebraicGeometry.IsIntegral X] in
-- **Riemann–Roch lower bound.** On a proper curve of genus `g` over a field `k` with only constant
-- global functions, a vector bundle `E` of rank `r` satisfies `deg E + r (1 - g) ≤ dim_k H⁰(E)`.
theorem le_finrank_cohomology_zero {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r) :
    bundleDegree f E r hE + r * (1 - (genus f : ℤ)) ≤ Module.finrank k (cohomology f E 0) := by
  have h0 := finrank_cohomology_zero_structureModule f
  simp only [bundleDegree, h0, genus]
  have : (0 : ℤ) ≤ Module.finrank k (cohomology f E 1) := Int.natCast_nonneg _
  push_cast
  linarith

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
