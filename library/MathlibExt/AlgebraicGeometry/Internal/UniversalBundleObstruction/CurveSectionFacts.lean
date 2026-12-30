/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.AffineVanishing
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveTwist
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.FrameTrivialization
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

@[expose] public noncomputable section

/-!
# A closed point on an integral proper curve
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.WantedExt.AlgebraicGeometry.HermitianModels

universe u

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 f] in
include f in
-- An integral proper curve has a closed point.
theorem exists_isClosed_singleton_of_isProperCurve : ∃ x : X, IsClosed ({x} : Set X) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨x, -, hx⟩ := isClosed_univ.exists_closed_singleton (X := X) Set.univ_nonempty
  exact ⟨x, hx⟩

end Curve

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
