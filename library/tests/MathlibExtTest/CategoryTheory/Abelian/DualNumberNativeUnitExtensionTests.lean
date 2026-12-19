/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitCokernelExtensionReflection
public import MathlibExtTest.CategoryTheory.Abelian.DualNumberNativeUnitNonsplittingTests

/-!
# The native dual-number unit supplies a lost original cokernel extension

The actual restriction/coextension unit is monic and has no retraction. Its
native cokernel sequence therefore has nonzero original extension class, while
the native counit triangle kills its scalar-restriction image. The original
source object is the actual unit cokernel, not a supplied test quotient.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.DualNumberNativeUnitExtensionTests

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberNativeUnitNonsplittingTests

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : scalarRestriction.Additive := by infer_instance
private instance : scalarRestriction.Faithful := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance

/-- **The actual native unit cokernel extension has nonzero original class.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, $C=\operatorname{ModuleCat}^{0}(R)$,
the quotient module $M=k$, scalar restriction $F$ and native coextension $G$.
Let $h:F\dashv G$ be the native adjunction, $\eta_M:M\to GFM$ its actual unit,
and $U=(M\to^{\eta_M}GFM\to\operatorname{coker}(\eta_M))$ the proved short exact
sequence. Its native class $[U]\in\operatorname{Ext}^{1,\{0\}}_R
(\operatorname{coker}(\eta_M),M)$ is nonzero. A zero class would retract
$\eta_M$, contradicting the previously proved nonsplitting of this native unit.

Source: derived here. -/
lemma native_unit_extension_extClass_ne_zero :
    ((Adjunction.unit_cokernelSequence_shortExact nativeRestrictionCoextensionAdjunction M)
      .extClass :
      Ext.{0} (cokernel (nativeRestrictionCoextensionAdjunction.unit.app M)) M 1) ≠ 0 := by
  intro hz
  exact native_unit_no_retraction
    ((ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
      (Adjunction.unit_cokernelSequence_shortExact nativeRestrictionCoextensionAdjunction M)).1 hz)

/-- **Scalar restriction kills the actual native unit extension class.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, native scalar restriction
$F$, coextension $G$, adjunction $h:F\dashv G$, and the actual unit sequence
$U=(M\to^{\eta_M}GFM\to\operatorname{coker}(\eta_M))$.
The native coefficient image satisfies $F_*[U]=0$ in
$\operatorname{Ext}^{1,\{0\}}_k(F\operatorname{coker}(\eta_M),FM)$.
The actual counit retracts $F(\eta_M)$ by the native triangle equation, so the
general unit-extension theorem applies without a mapped-projectivity assumption.

Source: derived here. -/
lemma native_unit_extension_extClass_scalarRestriction_zero :
    ((Adjunction.unit_cokernelSequence_shortExact nativeRestrictionCoextensionAdjunction M).extClass
      .mapExactFunctor scalarRestriction :
      Ext.{0} (scalarRestriction.obj (cokernel (nativeRestrictionCoextensionAdjunction.unit.app M)))
        (scalarRestriction.obj M) 1) = 0 :=
  Adjunction.unit_cokernelSequence_extClass_map_zero nativeRestrictionCoextensionAdjunction M

/-- **The native degree-one coefficient map from the actual unit cokernel is not injective.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, native scalar restriction
$F$, coextension $G$, and $X=\operatorname{coker}(\eta_M)$ for their actual unit.
The native additive map $\operatorname{Ext}^{1,\{0\}}_R(X,M)\to
\operatorname{Ext}^{1,\{0\}}_k(FX,FM)$ is not injective.
The actual nonzero unit-extension class and zero have the same coefficient image.
No loss-of-injectivity outcome, expected Ext group or nonprojective-image premise
is an assumption.

Source: derived here. -/
lemma native_unit_cokernel_coefficient_Ext1_not_injective :
    ¬ Function.Injective (scalarRestriction.mapExtAddHom
      (cokernel (nativeRestrictionCoextensionAdjunction.unit.app M)) M 1 :
      Ext.{0} (cokernel (nativeRestrictionCoextensionAdjunction.unit.app M)) M 1 →+
        Ext.{0}
          (scalarRestriction.obj (cokernel (nativeRestrictionCoextensionAdjunction.unit.app M)))
          (scalarRestriction.obj M) 1) := by
  intro hinj
  apply native_unit_extension_extClass_ne_zero
  apply hinj
  simpa only [map_zero] using native_unit_extension_extClass_scalarRestriction_zero

end MathlibExtTest.DualNumberNativeUnitExtensionTests
