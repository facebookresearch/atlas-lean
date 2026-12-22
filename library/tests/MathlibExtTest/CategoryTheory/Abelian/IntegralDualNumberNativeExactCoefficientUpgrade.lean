/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeMappedCokernel
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The actual integral native coextension earns finite exactness

The original rank-two Hom lift and mapped image/cokernel universal properties
earn preservation of every actual cokernel. Native preadditive finite-colimit
preservation then applies. The native right adjunction preserves finite limits,
so exactness is earned rather than an input assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeExactCoefficientUpgrade

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeMappedCokernel

private instance : F.Additive := by infer_instance
private instance : G.Additive := nativeAdjunction.right_adjoint_additive

/-- **The actual native integral coextension preserves finite colimits.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and native restriction/coextension $F\dashv G$.
The actual $G:\operatorname{ModuleCat}^{0}(\mathbb Z)\to\operatorname{ModuleCat}^{0}(R)$
preserves finite colimits. For every original integer-module arrow, the proved
mapped cokernel cofork supplies native cokernel preservation.
The native additive right adjoint and preadditive finite-colimit theorem apply
those actual universal properties. No exactness, flatness or expected comparison
outcome is assumed.

Source: derived here. -/
lemma native_coextension_preservesFiniteColimits : PreservesFiniteColimits G := by
  letI : ∀ {X Y : ModuleCat.{0} ℤ} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) G :=
    fun f => native_coextension_preserves_cokernel f
  exact Functor.preservesFiniteColimits_of_preservesCokernels G

/-- **The actual native integral coextension has both finite exactness properties.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and actual native $F\dashv G$.
The original right adjunction earns finite-limit preservation, and the proved
actual cokernel universal properties earn finite-colimit preservation.
Thus $G$ has both native exact additive coefficient hypotheses required by the
existing Ext map; neither property is supplied as an expected outcome premise.

Source: derived here. -/
lemma native_coextension_finite_exactness :
    PreservesFiniteLimits G ∧ PreservesFiniteColimits G := by
  letI : PreservesLimits G := nativeAdjunction.rightAdjoint_preservesLimits
  exact ⟨inferInstance, native_coextension_preservesFiniteColimits⟩

end MathlibExtTest.IntegralDualNumberNativeExactCoefficientUpgrade
