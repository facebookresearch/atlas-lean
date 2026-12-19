/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberAllPositiveLoss
public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNoninjectiveTargetReflection
public import MathlibExt.CategoryTheory.Abelian.Ext.EnoughProjectivesUnitExt1Injectivity
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The same integral coefficient reflects one target and loses another

The actual native unit splits at the regular ring target but not at the quotient
integer target. Original enough-projectives then gives injectivity of every
degree-one coefficient map into the regular ring. A genuine lost quotient class
gives a concrete failure at the quotient, without a global natural recovery map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralDualNumberLocalUnitReflectionComparison

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNonsplitNativeSequence
open MathlibExtTest.IntegralDualNumberAllPositiveLoss
open MathlibExtTest.IntegralDualNumberNoninjectiveTargetReflection

private instance : F.Additive := by infer_instance
private instance : F.Faithful := by infer_instance
private instance : PreservesFiniteLimits F := by infer_instance
private instance : PreservesFiniteColimits F := by infer_instance

/-- **Every original degree-one coefficient map into the noninjective regular target is injective.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, original category $C=\operatorname{ModuleCat}^{0}(R)$,
regular $P=R$ and native integer restriction/coextension $F\dashv G$.
For every original $X:C$, the native map
$\operatorname{Ext}^{1,\{0\}}_R(X,P)\to\operatorname{Ext}^{1,\{0\}}_{\mathbb Z}(FX,FP)$
is injective. The explicit actual unit retraction at $P$ and native enough
projectives in the original module category apply the proved degree-one theorem.
The actual original $P$ is noninjective; no mapped projectivity or exactness of $G$
is a premise.

Source: derived here. -/
lemma every_regular_target_Ext1_map_injective (X : C) :
    Function.Injective (F.mapExtAddHom X P 1 :
      Ext.{0} X P 1 →+ Ext.{0} (F.obj X) (F.obj P) 1) :=
  Adjunction.coefficient_Ext1_injective_of_split_target_unit nativeAdjunction
    nativeFreeUnitRetraction native_free_unit_retraction X

/-- **The same actual coefficient map is not injective at the quotient target.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$ with first-coordinate
action, and native integer restriction $F$.
The map $\operatorname{Ext}^{1,\{0\}}_R(M,M)\to
\operatorname{Ext}^{1,\{0\}}_{\mathbb Z}(FM,FM)$ is not injective: the actual
nonzero original class of $S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$ and zero have
the same native coefficient image. The original sequence and scalar map supply
the counterexample without an assumed Ext computation.

Source: derived here. -/
lemma quotient_target_Ext1_map_not_injective :
    ¬ Function.Injective (F.mapExtAddHom M M 1 :
      Ext.{0} M M 1 →+ Ext.{0} (F.obj M) (F.obj M) 1) := by
  intro hinj
  apply original_extClass_ne_zero
  apply hinj
  simpa only [map_zero] using original_extClass_integerRestriction_zero

/-- **The actual native unit has no global natural retraction.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, original $C=\operatorname{ModuleCat}^{0}(R)$,
quotient $M=\mathbb Z$, and native integer restriction/coextension $F\dashv G$.
There is no actual natural $\rho:GF\to\mathrm{Id}_C$ with
$\eta;\rho=\mathrm{id}_{\mathrm{Id}_C}$.
Taking its original component at $M$ would retract the actual quotient unit,
contradicting the proved genuine lost-class obstruction. The explicit local
regular-target retraction remains valid and is not asserted natural globally.

Source: derived here. -/
lemma native_unit_no_global_natural_retraction :
    ¬ ∃ ρ : F ⋙ G ⟶ 𝟭 C, nativeAdjunction.unit ≫ ρ = 𝟙 (𝟭 C) := by
  rintro ⟨ρ, hρ⟩
  apply native_quotient_unit_no_retraction
  refine ⟨ρ.app M, ?_⟩
  have h := congrArg (fun a : 𝟭 C ⟶ 𝟭 C => a.app M) hρ
  exact h

end MathlibExtTest.IntegralDualNumberLocalUnitReflectionComparison
