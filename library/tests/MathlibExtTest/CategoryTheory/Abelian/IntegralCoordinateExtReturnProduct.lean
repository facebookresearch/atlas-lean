/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralCoordinateExtImageObstruction
public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeCoextensionCoordinates
public import MathlibExt.CategoryTheory.Abelian.Ext.SplitTargetUnitExtProduct

/-!
# A positive-degree product defect of the integral return

The first-coordinate morphism and the projected doubling class both return to zero.
Composing the projected class with epsilon instead returns a nonzero source extension. This
computes a degree-one product failure despite the target unit retracting.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralCoordinateExtReturnProduct

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeCoextensionCoordinates
open MathlibExtTest.IntegralDualNumberNativeExactCoefficientUpgrade
open MathlibExtTest.IntegralDualNumberNoninjectiveTargetReflection
open MathlibExtTest.IntegralCoordinateExtImageObstruction

private instance instRestrictionAdditive : F.Additive :=
   by infer_instance
private instance instCoextensionAdditive : G.Additive :=
   nativeAdjunction.right_adjoint_additive
private instance instRestrictionFiniteLimits : PreservesFiniteLimits F :=
   by infer_instance
private instance instRestrictionFiniteColimits : PreservesFiniteColimits F :=
   by infer_instance
private instance instCoextensionFiniteLimits : PreservesFiniteLimits G :=
   native_coextension_finite_exactness.1
private instance instCoextensionFiniteColimits : PreservesFiniteColimits G :=
   native_coextension_finite_exactness.2

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
descended morphism $\eta_P; G(p); \rho:P\to P$ is zero. -/
lemma native_return_firstProjection_morphism_zero :
    nativeAdjunction.unit.app P ≫ G.map firstProjection ≫ nativeFreeUnitRetraction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let x : G.obj (F.obj P) := (nativeAdjunction.unit.app P).hom m
  have hc := coextensionCoordinates_map firstProjection x
  have h1 := congrArg (fun p : F.obj P × F.obj P => p.1.snd) hc
  have hε := congrArg (fun p : F.obj P × F.obj P => p.2.snd) hc
  change ((G.map firstProjection).hom x (1 : R)).snd = 0 at h1
  change ((G.map firstProjection).hom x epsilon).snd = 0 at hε
  change nativeFreeUnitRetraction.hom ((G.map firstProjection).hom x) = 0
  apply TrivSqZeroExt.ext
  · exact hε
  · exact h1

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
return through $\rho$ of $[p]\in\operatorname{Ext}^0_{\mathbb Z}(FP,FP)$ is zero. -/
lemma native_return_firstProjection_ext_zero :
    Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
      P 0 (Ext.mk₀ firstProjection) = 0 := by
  rw [Ext.splitTargetUnitReturn_mk₀ F G nativeAdjunction.unit,
    native_return_firstProjection_morphism_zero, Ext.mk₀_zero]

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
return through $\rho$ of the projected doubling class $u; [p]$ is zero in
$\operatorname{Ext}^1_R(Q,P)$. -/
lemma native_return_projectedExtension_zero :
    Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
      (cokernel doubling) 1 projectedExtension = 0 := by
  rw [projectedExtension, baseExtension,
    Ext.splitTargetUnitReturn_original_left_action F G nativeAdjunction.unit
      nativeFreeUnitRetraction 1 0 1 (add_zero 1),
    native_return_firstProjection_ext_zero, Ext.comp_zero]

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. For
the doubling extension class $e=[P\xrightarrow{d}P\to Q]$ and multiplication by epsilon
$E:P\to P$, the postcomposition $e; [E]$ is nonzero. -/
lemma original_epsilon_postcomposition_ne_zero :
    doubling_sequence_shortExact.extClass.comp
      (Ext.mk₀ (epsilonNatural.app P)) (add_zero 1) ≠ 0 := by
  intro h
  apply baseExtension_comp_epsilonRestricted_ne_zero
  have hm := congrArg (fun e : Ext.{0} (cokernel doubling) P 1 =>
    e.mapExactFunctor F) h
  simpa only [Ext.mapExactFunctor_comp F, Ext.mapExactFunctor_mk₀ F,
    Ext.mapExactFunctor_zero, baseExtension, epsilonRestricted] using hm

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
return through $\rho$ of $(u; [p]); [N]$ is the doubling extension class $e$ postcomposed by
$[E]$. -/
lemma native_return_projectedExtension_comp_epsilon :
    Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
        (cokernel doubling) 1
        (projectedExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1)) =
      doubling_sequence_shortExact.extClass.comp
        (Ext.mk₀ (epsilonNatural.app P)) (add_zero 1) := by
  rw [projectedExtension, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    firstProjection_comp_epsilonRestricted]
  change Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
      (cokernel doubling) 1
      ((doubling_sequence_shortExact.extClass.mapExactFunctor F).comp
        (Ext.mk₀ (F.map (epsilonNatural.app P))) (add_zero 1)) = _
  rw [← Ext.mapExactFunctor_mk₀ F, ← Ext.mapExactFunctor_comp F,
    Ext.splitTargetUnitReturn_mapExactFunctor F G nativeAdjunction.unit
      nativeFreeUnitRetraction native_free_unit_retraction]

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
product of the separate returns of $u; [p]$ and $[N]$ is zero, while the return of their
degree-$1+0$ product is $e; [E]\ne0$. -/
lemma native_return_actual_positive_product_ne :
    (Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
        (cokernel doubling) 1 projectedExtension).comp
        (Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
          P 0 (Ext.mk₀ epsilonRestricted)) (add_zero 1) ≠
      Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
        (cokernel doubling) 1
        (projectedExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1)) := by
  rw [native_return_projectedExtension_zero, Ext.zero_comp,
    native_return_projectedExtension_comp_epsilon]
  exact Ne.symm original_epsilon_postcomposition_ne_zero

end MathlibExtTest.IntegralCoordinateExtReturnProduct
