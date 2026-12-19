/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitCokernelTargetNaturality
public import MathlibExtTest.CategoryTheory.Abelian.DualNumberNativeUnitExtensionTests

/-!
# A genuine monic target map kills the original unit-extension obstruction

The original dual-number unit embeds the simple module into its native
coextension. The unit at that right-adjoint target splits by the native right
triangle. The actual original unit-extension class is nonzero, but its
postcomposition by the original monic unit inclusion is zero.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.DualNumberMonicTargetUnitObstructionTests

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberNativeUnitNonsplittingTests
open MathlibExtTest.DualNumberNativeUnitExtensionTests

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : scalarRestriction.Additive := by infer_instance
private instance : scalarRestriction.Faithful := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance

/-- **A monic original target map carries a nonzero unit obstruction into a split-unit target.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, $C=\operatorname{ModuleCat}^{0}(R)$,
quotient $M=k$, native scalar restriction $F$, coextension $G$ and $h:F\dashv G$.
Let $f=\eta_M:M\to GFM$ and let $U$ be the actual short exact unit cokernel
sequence. The actual $f$ is monic, the unit at $GFM$ has retraction
$G(\varepsilon_{FM})$, and $[U]\ne0$ while $[U];\operatorname{mk}_0(f)=0$ in
$\operatorname{Ext}^{1,\{0\}}_R(\operatorname{coker}(f),GFM)$.
The native right triangle supplies the target retraction, and the proved
original unit-cokernel square kills the transported class. This explicit original
target map therefore does not reflect the unit-extension obstruction.

Source: derived here. -/
lemma monic_native_unit_nonzero_class_into_split_unit_target :
    Mono (nativeRestrictionCoextensionAdjunction.unit.app M) ∧
      (∃ r : nativeCoextensionReturn.obj
          (scalarRestriction.obj (nativeCoextensionReturn.obj (scalarRestriction.obj M))) ⟶
            nativeCoextensionReturn.obj (scalarRestriction.obj M),
        nativeRestrictionCoextensionAdjunction.unit.app
            (nativeCoextensionReturn.obj (scalarRestriction.obj M)) ≫ r =
          𝟙 (nativeCoextensionReturn.obj (scalarRestriction.obj M))) ∧
      ((Adjunction.unit_cokernelSequence_shortExact nativeRestrictionCoextensionAdjunction M)
        .extClass :
        Ext.{0} (cokernel (nativeRestrictionCoextensionAdjunction.unit.app M)) M 1) ≠ 0 ∧
      (Adjunction.unit_cokernelSequence_shortExact nativeRestrictionCoextensionAdjunction M)
        .extClass.comp (Ext.mk₀ (nativeRestrictionCoextensionAdjunction.unit.app M)) (add_zero 1) =
          (0 : Ext.{0} (cokernel (nativeRestrictionCoextensionAdjunction.unit.app M))
            (nativeCoextensionReturn.obj (scalarRestriction.obj M)) 1) := by
  refine ⟨native_unit_mono, ?_, native_unit_extension_extClass_ne_zero, ?_⟩
  · exact ⟨nativeCoextensionReturn.map
      (nativeRestrictionCoextensionAdjunction.counit.app (scalarRestriction.obj M)),
        nativeRestrictionCoextensionAdjunction.right_triangle_components (scalarRestriction.obj M)⟩
  · exact Adjunction.unit_cokernelSequence_extClass_postcomp_zero_of_target_retract
      nativeRestrictionCoextensionAdjunction (nativeRestrictionCoextensionAdjunction.unit.app M)
      (nativeCoextensionReturn.map
        (nativeRestrictionCoextensionAdjunction.counit.app (scalarRestriction.obj M)))
      (nativeRestrictionCoextensionAdjunction.right_triangle_components (scalarRestriction.obj M))

end MathlibExtTest.DualNumberMonicTargetUnitObstructionTests
