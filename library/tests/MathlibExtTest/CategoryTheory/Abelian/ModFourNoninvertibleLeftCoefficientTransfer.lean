/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtLeftCoefficientNaturality
public import MathlibExtTest.CategoryTheory.Abelian.ScalarExtensionModFourFiniteLimitsFailure

/-!
# A nonzero noninvertible left coefficient map changes an actual native transfer

Integer doubling is a natural endomorphism of the native scalar-extension
functor. At the extended free integer module it is nonzero and square-zero,
so it is noninvertible. Its actual source-unit composite vanishes at the
modulo-two source, where the original source unit transfers a proved nonzero
coefficient class. The native left-coefficient transfer law gives the exact
change without assuming exactness of the left functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.ModFourNoninvertibleLeftCoefficientTransfer

open MathlibExtTest.NonexactScalarExtensionNativeExtTransfer
open MathlibExtTest.ScalarExtensionModFourFiniteLimitsFailure

private instance : G.Additive := by infer_instance
private instance : PreservesFiniteLimits G := by infer_instance
private instance : PreservesFiniteColimits G := by infer_instance

/-- **Actual integer doubling is a natural coefficient endomorphism of scalar extension.**
Fix native integer-to-modulo-four scalar extension $F$.
The actual natural endomorphism $\tau:F\to F$ is $2\cdot\mathrm{id}_F$.
Its component on each actual $FX$ is integer doubling; native preadditivity of
the functor category gives its naturality without exactness of $F$.

Source: derived here. -/
def doubleCoefficient : F ⟶ F := (2 : ℤ) • 𝟙 F

/-- **The actual coefficient map gives its composite original source unit.**
Fix native scalar extension/restriction $F\dashv G$, actual source unit $\eta$
and original coefficient doubling $\tau$.
The changed source map is $\theta=\eta;G\tau:\mathrm{id}_C\to GF$.
The native whiskered natural transformation preserves the actual component maps.

Source: derived here. -/
def changedSourceUnit : 𝟭 C ⟶ F ⋙ G :=
  nativeAdjunction.unit ≫ Functor.whiskerRight doubleCoefficient G

/-- **The actual doubled free-source unit generator is nonzero.**
Fix native integer-to-modulo-four $F\dashv G$ and original free integers.
The actual element $2\eta_{\mathbb Z}(1)$ of $GF\mathbb Z$ is nonzero.
The proved native evaluation sends it to the original nonzero modulo-four
element $2$, so zero input would contradict that actual coefficient value.

Source: derived here. -/
lemma doubled_native_unit_generator_ne_zero :
    (2 : ℤ) • (nativeAdjunction.unit.app OriginalFree).hom (1 : ℤ) ≠ 0 := by
  intro h
  have he := congrArg (fun a : OriginalFree ⟶ G.obj P => a.hom (1 : ℤ))
    nativeFreeEvaluation_unit
  change (G.map nativeFreeEvaluation).hom
    ((nativeAdjunction.unit.app OriginalFree).hom (1 : ℤ)) =
      (1 : ℤ) • (1 : G.obj P) at he
  rw [one_smul] at he
  have hd := congrArg (fun x : G.obj P => (2 : ℤ) • x) he
  rw [← (G.map nativeFreeEvaluation).hom.map_smul, h, map_zero] at hd
  exact (by decide : (0 : G.obj P) ≠ (2 : ℤ) • (1 : G.obj P)) hd

/-- **The actual free-source coefficient doubling is nonzero.**
Fix native scalar extension $F$ and original free integers.
The actual component $\tau_{\mathbb Z}:F\mathbb Z\to F\mathbb Z$ is nonzero.
Its value at the native source-unit generator is the proved nonzero doubled
generator; the actual coefficient map is not a zero-map surrogate.

Source: derived here. -/
lemma doubleCoefficient_free_ne_zero : doubleCoefficient.app OriginalFree ≠ 0 := by
  intro h
  have hx := congrArg (fun f : F.obj OriginalFree ⟶ F.obj OriginalFree =>
    f.hom ((nativeAdjunction.unit.app OriginalFree).hom (1 : ℤ))) h
  change (2 : ℤ) • (nativeAdjunction.unit.app OriginalFree).hom (1 : ℤ) = 0 at hx
  exact doubled_native_unit_generator_ne_zero hx

/-- **The actual free-source coefficient doubling has zero square.**
Fix native scalar extension $F$ and original free integers.
The actual component satisfies $\tau_{\mathbb Z};\tau_{\mathbb Z}=0$.
Its pointwise value is integer multiplication by four, which vanishes on
every actual modulo-four coefficient module.

Source: derived here. -/
lemma doubleCoefficient_free_square_zero :
    doubleCoefficient.app OriginalFree ≫ doubleCoefficient.app OriginalFree = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • ((2 : ℤ) • x) = 0
  rw [smul_smul]
  exact modulo_four_zsmul_zero (F.obj OriginalFree) x

/-- **The actual nonzero coefficient doubling is noninvertible.**
Fix native scalar extension $F$ and original free integers.
The actual component $\tau_{\mathbb Z}$ is not an isomorphism.
If it were invertible, cancellation of its proved zero square would force the
actual nonzero component to be zero.

Source: derived here. -/
lemma doubleCoefficient_free_not_isIso : ¬ IsIso (doubleCoefficient.app OriginalFree) := by
  intro h
  letI := h
  have hz : doubleCoefficient.app OriginalFree = 0 :=
    (cancel_mono (doubleCoefficient.app OriginalFree)).1
      (by rw [doubleCoefficient_free_square_zero, zero_comp])
  exact doubleCoefficient_free_ne_zero hz

/-- **The actual changed source unit vanishes at the original modulo-two source.**
Fix native integer-to-modulo-four $F\dashv G$, actual coefficient doubling
$\tau$ and its original unit composite $\theta$.
At $GM=\mathbb Z/2$, $\theta_{GM}=0$.
Native integer linearity of the actual source unit sends every original
doubling-zero element to an actual doubling-zero coefficient element.

Source: derived here. -/
lemma changedSourceUnit_modTwo_zero : changedSourceUnit.app (G.obj M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℤ) • (nativeAdjunction.unit.app (G.obj M)).hom x = 0
  have hx : (2 : ℤ) • x = 0 := (show ∀ x : G.obj M, (2 : ℤ) • x = 0 by decide) x
  rw [← (nativeAdjunction.unit.app (G.obj M)).hom.map_smul, hx, map_zero]

/-- **The actual changed source unit kills the nonzero native coefficient prelift transfer.**
Fix the original modulo-four quotient counit prelift and native left coefficient
doubling $\tau$. Transfer with $\theta=\eta;G\tau$ is zero.
The actual source-unit component at $GM$ is zero, so native degree-zero
precomposition kills the coefficient class. Transfer with the original
$\eta$ remains the separately proved nonzero original integer class.

Source: derived here. -/
lemma changedSourceUnit_counitPrelift_transfer_zero :
    Ext.unitSourceExtTransfer F G changedSourceUnit (𝟙 (G.obj (kernel projection)))
      1 counitPrelift = 0 := by
  change ((Ext.mk₀ (changedSourceUnit.app (G.obj M))).comp
      (counitPrelift.mapExactFunctor G) (zero_add 1)).comp
      (Ext.mk₀ (𝟙 (G.obj (kernel projection)))) (add_zero 1) = 0
  rw [changedSourceUnit_modTwo_zero, Ext.mk₀_zero, Ext.zero_comp, Ext.zero_comp]

end MathlibExtTest.ModFourNoninvertibleLeftCoefficientTransfer
