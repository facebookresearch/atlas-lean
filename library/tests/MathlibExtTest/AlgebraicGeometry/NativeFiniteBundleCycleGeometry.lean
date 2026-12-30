/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeFiniteBundleCycleGeometry
import MathlibExt.AlgebraicGeometry.SplitBundleTotalSpace

/-! # The support of the framed cycle -/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open NisnevichTransferModels MotivicStandardSchemes MotivicBundleModels FiniteBundleCycleRealization
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {P : SmoothProductSystem k} (A : StandardSchemes P) {X : SmoothScheme k}
  {M L : X.scheme.left.Modules} {d e n : ℕ}
  (G : BundleGeometry X M d) (G_L : BundleGeometry X L e) (G_S : BundleGeometry X (M ⊞ L) n)
  (φ : (M ⊞ L) ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin n))
  (z : G.RelativeGenerator)

local notation "C" => native_finite_bundle_cycle_geometry k P A X M L d e n G G_L G_S φ z
local notation "F" => cycleProjection A G G_L G_S φ z

-- The support is the entire closed range of the prescribed morphism.
private theorem support_range (w : irreducibleComponents (cycleScheme G G_L z)) :
    (((C).image w).support : Set (productScheme G_L.smoothTotal (A.affine n))) = Set.range F := by
  have : IsIntegral (cycleScheme G G_L z) :=
    G_L.total.isIntegral_pullback_of_split G_L.totalIso (relativeBase G z)
      (biprod.inr ≫ φ.hom) (φ.inv ≫ (biprod.snd : M ⊞ L ⟶ L)) (by simp)
  have := (C).finite
  have hw : w.val = Set.univ := by simpa [irreducibleComponents_eq_singleton] using w.property
  have hg := w.2.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ w.2)
  rw [(C).image_eq, (hg.image (F).continuous).def, hw, Set.image_univ,
    (F).isClosedMap.isClosed_range.closure_eq]

-- The presented image covers exactly the same part of the complement bundle as the pullback.
example (w : irreducibleComponents (cycleScheme G G_L z)) :
    Set.range (((C).image w).presentation.inclusion ≫
      pullback.fst G_L.smoothTotal.scheme.hom (A.affine n).scheme.hom) =
    Set.range (pullback.snd (relativeBase G z) G_L.projection.left) := by
  let p := pullback.fst G_L.smoothTotal.scheme.hom (A.affine n).scheme.hom
  change Set.range (p ∘ ((C).image w).presentation.inclusion) = _
  rw [Set.range_comp, ((C).image w).presentation.support_eq, support_range, ← Set.range_comp]
  change Set.range (F ≫ p) = _
  rw [cycleProjection, pullback.lift_fst]
  rfl
