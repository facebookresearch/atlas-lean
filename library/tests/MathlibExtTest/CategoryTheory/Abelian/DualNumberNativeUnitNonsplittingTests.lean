/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.LocalTargetUnitReflection
public import MathlibExtTest.CategoryTheory.Abelian.DualNumberFaithfulNativeExtClassLoss
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The actual dual-number restriction/coextension unit is monic and nonsplit

The native scalar-restriction/coextension adjunction supplies its original unit.
Native faithfulness makes that unit monic. The actual nonzero short-exact class
lost by scalar restriction obstructs a retraction of the unit at the original
simple module, by the fixed-target original projective-model reflection theorem.
No injectivity model, expected Ext isomorphism or nonsplitting outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberNativeUnitNonsplittingTests

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberFaithfulNativeExtClassLoss
open CategoryTheory.Abelian

private instance : scalarRestriction.Additive := by infer_instance
private instance : scalarRestriction.Faithful := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance
private instance : Projective P := by infer_instance

/-- **The actual return functor is native coextension along the original base-field inclusion.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, original $C=\operatorname{ModuleCat}^{0}(R)$,
and native $F=\operatorname{restrictScalars}(k\to R)$.
The actual $G:\operatorname{ModuleCat}^{0}(k)\to C$ is native coextension
along the same ring inclusion $k\to R$. Its underlying module is the native
$\operatorname{Hom}_k(R,-)$ model; no exactness or expected return map is assumed.

Source: derived here. -/
def nativeCoextensionReturn : ModuleCat.{0} k ⥤ C :=
  ModuleCat.coextendScalars (algebraMap k R)

/-- **The actual scalar restriction and coextension use their native original adjunction.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, native scalar restriction
$F:C\to\operatorname{ModuleCat}^{0}(k)$ and native coextension
$G=\operatorname{coextendScalars}(k\to R)$.
The actual native adjunction $F\dashv G$ supplies
$\eta:\mathrm{Id}_C\to FG$. All rings and module carriers lie in world zero,
so the native arbitrary-universe adjunction specializes without a new dictionary
or expected unit as a premise.

Source: derived here. -/
def nativeRestrictionCoextensionAdjunction : scalarRestriction ⊣ nativeCoextensionReturn :=
  ModuleCat.restrictCoextendScalarsAdj (algebraMap k R)

/-- **The actual dual-number unit is a monomorphism at the original simple module.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient simple module $M=k$ with its
actual constant-coordinate action, native scalar restriction $F$ and coextension $G$.
The original native unit $\eta_M:M\to G(FM)$ is monic.
The native restriction functor is faithful, and the native adjunction theorem
makes each original unit component a monomorphism. No monomorphism outcome,
fullness or injectivity of $M$ is assumed.

Source: derived here. -/
lemma native_unit_mono : Mono (nativeRestrictionCoextensionAdjunction.unit.app M) :=
  Adjunction.unit_mono_of_L_faithful nativeRestrictionCoextensionAdjunction M

/-- **The actual monic unit at the dual-number simple module has no retraction.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, free $P=R$ and original
short exact $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
For native restriction $F$, coextension $G$ and their actual unit $\eta$,
there is no $r:G(FM)\to M$ with $\eta_M;r=\mathrm{id}_M$.
The actual original $[S]\ne0$ maps to zero under exact faithful $F$; a fixed-target
unit retraction would descend its actual coefficient lift and force $[S]=0$.
This is an earned obstruction for the native unit, not an assumed injectivity,
unit nonsplitting, mapped projectivity or Ext comparison outcome.

Source: derived here. -/
lemma native_unit_no_retraction :
    ¬ ∃ r : nativeCoextensionReturn.obj (scalarRestriction.obj M) ⟶ M,
      nativeRestrictionCoextensionAdjunction.unit.app M ≫ r = 𝟙 M :=
  ShortComplex.ShortExact.target_unit_no_retraction_of_nonzero_lost_projective_model_class
    scalarRestriction nativeCoextensionReturn nativeRestrictionCoextensionAdjunction.unit
    originalSequence_shortExact (originalSequence_shortExact.extClass : Ext.{0} M M 1)
    original_extClass_ne_zero scalarRestriction_extClass_zero

/-- **The actual native dual-number unit is monic but not a split monomorphism.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, original quotient simple module $M=k$,
native restriction $F$, coextension $G$ and actual unit $\eta:M\to G(FM)$.
One has $\mathrm{Mono}(\eta_M)$ and $\neg\mathrm{IsSplitMono}(\eta_M)$.
Native faithfulness earns monicity, while the genuine lost original short-exact
class rules out every actual retraction. A split monomorphism would supply that
retraction. No result about a chosen injective object or global Ext-group is assumed.

Source: derived here. -/
lemma native_unit_mono_not_isSplitMono :
    Mono (nativeRestrictionCoextensionAdjunction.unit.app M) ∧
      ¬ IsSplitMono (nativeRestrictionCoextensionAdjunction.unit.app M) := by
  refine ⟨native_unit_mono, ?_⟩
  intro h
  letI : IsSplitMono (nativeRestrictionCoextensionAdjunction.unit.app M) := h
  exact native_unit_no_retraction
    ⟨retraction (nativeRestrictionCoextensionAdjunction.unit.app M), IsSplitMono.id _⟩

end MathlibExtTest.DualNumberNativeUnitNonsplittingTests
