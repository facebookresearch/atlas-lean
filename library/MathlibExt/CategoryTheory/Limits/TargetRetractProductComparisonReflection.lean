/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.TargetProductComparisonDetection
public import MathlibExt.CategoryTheory.Limits.NativeComparisonTargetRetractIdentity

/-!
# Actual identity-coordinate target products reflect native comparison criteria

If one actual target coefficient E_j has id_D as a natural retract after
another original target functor U, then the native product target P contains
enough original-arrow information to be faithful. Recovering E_j from P and
then original arrows from E_j⋙U proves map injectivity. Native comparison
failure therefore persists under P without product finiteness or arbitrary
kernel preservation. All coordinate/retract maps are the existing canonical ones.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

open WeightedKernel

universe uD vD uK vK uJ

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {K : Type uK} [Category.{vK} K] [HasZeroMorphisms K]
  {J : Type uJ} [HasProductsOfShape J K]
  (E : J → D ⥤ K) (j : J) (U : K ⥤ D)
  (r : Retract (𝟭 D) (E j ⋙ U))

/-- **An actual recoverable coordinate earns faithfulness of the native product target.**
For coordinate j and original id_D◁E_j⋙U, equality P(h)=P(k) descends
through the actual coordinate inclusion/projection formula to E_j(h)=E_j(k).
The original identity retract then recovers h=k. This constructs native product
faithfulness without expected comparison outcomes or finite-index assumptions.

Source: derived here.
-/
def productTarget_faithful_of_recoverable_coordinate :
    (Functor.pi' E ⋙ (Pi.functor J : (J → K) ⥤ K)).Faithful where
  map_injective {X Y h k} hk := by
    apply target_map_injective_of_identity_retract (E j) U r h k
    have hh := coefficientRetract_map (coefficientProductRetract E j) h
    have hq := coefficientRetract_map (coefficientProductRetract E j) k
    rw [hh, hq, hk]

end CategoryTheory.Limits
