/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableBundleEndomorphisms

@[expose] public noncomputable section

/-!
# Transport of stability under an isomorphism
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

section Curve

variable [IsAlgClosed k] [IsIntegral X] [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

omit [IsAlgClosed k] [IsIntegral X] [SmoothOfRelativeDimension 1 f] in
-- On a proper curve over a field, a vector bundle of positive rank isomorphic to a stable one is
-- stable.
theorem isStable_of_iso {E E' : X.Modules} (e : E ≅ E') {r : ℕ} (hE : IsVectorBundle E r)
    (hE' : IsVectorBundle E' r) (hr : 0 < r) (h : StableBundleModuli.IsStable f E' r hE' hr) :
    StableBundleModuli.IsStable f E r hE hr := by
  intro s hs hsr F i hi hF hcok
  have hcok' : IsVectorBundle (cokernel (i ≫ e.hom)) (r - s) :=
    vb_of_iso hcok (cokernelCompIsIso i e.hom).symm
  have := h s hs hsr F (i ≫ e.hom) (mono_comp _ _) hF hcok'
  unfold CurveVectorBundles.slope at this ⊢
  rwa [bundleDegree_eq_of_iso f e hE hE']

end Curve

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
