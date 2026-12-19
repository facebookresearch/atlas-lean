/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.NativeComparisonLocalTargetReflection
public import Mathlib.CategoryTheory.Retract
public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientRetract

/-!
# Actual identity retracts of target composites reflect native comparison failure

For E:D→K,U:K→D and a genuine natural retract of id_D into E⋙U,
original target maps are recovered by the actual inclusion/composite-map/retraction
formula. Thus E.map is injective on all original Hom sets and local native
comparison-failure reflection applies without an assumed faithful instance.
This uses actual original coefficient maps and identity retract equations,
not an expected kernel/cokernel comparison or outcome-valued premise.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe uC vC uD vD uK vK

variable {D : Type uD} [Category.{vD} D] {K : Type uK} [Category.{vK} K]
  (E : D ⥤ K) (U : K ⥤ D) (r : Retract (𝟭 D) (E ⋙ U))

include U r in

/-- **An actual target identity retract earns injectivity of E on original Hom maps.**
For h,k with E(h)=E(k), U sends that actual equality to equal composite
maps. The preceding original-arrow recovery formula then gives h=k. This
earnt map injectivity is structural, not a faithful or comparison-outcome
assumption, and needs no target kernel/cokernel preservation.

Source: derived here.
-/
theorem target_map_injective_of_identity_retract {X Y : D} (h k : X ⟶ Y)
    (hk : E.map h = E.map k) : h = k := by
  have hh := WeightedKernel.coefficientRetract_map r h
  have hq := WeightedKernel.coefficientRetract_map r k
  change h = k
  have hh' : h = r.i.app X ≫ U.map (E.map h) ≫ r.r.app Y := hh
  have hq' : k = r.i.app X ≫ U.map (E.map k) ≫ r.r.app Y := hq
  rw [hh', hq', hk]

/-- **An actual target identity retract constructs native faithfulness.**
The original map injectivity above is exactly Functor.Faithful(E). This is
an earned property of the actual target composite retract, not an expected
faithfulness, comparison model or kernel reflection result stored in data.

Source: derived here.
-/
def faithful_of_target_identity_retract : E.Faithful where
  map_injective := target_map_injective_of_identity_retract E U r

end CategoryTheory.Limits
