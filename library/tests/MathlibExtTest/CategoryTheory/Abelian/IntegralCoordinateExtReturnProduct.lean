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
# An actual positive-degree product defect of the integral native Ext return

The original free-target unit retracts, but the explicit return of the
first-coordinate coefficient morphism is zero. The projected doubling class
therefore also returns to zero. Composing it with the restricted epsilon map
returns to a proved nonzero original degree-one class. This supplies an actual
nonmultiplicative coefficient-return example and exhibits the middle-unit
defect, without replacing the opposite unit composite by an identity.

Source: derived here.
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

private instance : F.Additive := by infer_instance
private instance : G.Additive := nativeAdjunction.right_adjoint_additive
private instance : PreservesFiniteLimits F := by infer_instance
private instance : PreservesFiniteColimits F := by infer_instance
private instance : PreservesFiniteLimits G := native_coextension_finite_exactness.1
private instance : PreservesFiniteColimits G := native_coextension_finite_exactness.2

/-- **The actual integral free-target return annihilates first-coordinate projection.**
Fix integral $R=\mathbb Z\ltimes\mathbb Z$, regular original $P=R$, native
exact restriction/coextension $F\dashv G$, actual unit $\eta$ and original
free-target retraction $\rho$.
For actual coefficient projection $p(a,b)=(a,0)$, the original morphism
$\eta_P;G(p);\rho:P\to P$ is zero.
Both evaluations used by $\rho$ have zero second coordinate after $p$.
The actual coextension-coordinate naturality equation proves those values.

Source: derived here. -/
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

/-- **The actual degree-zero native return of first projection is zero.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native exact $F\dashv G$,
actual unit $\eta$, original retraction $\rho$ and actual coefficient first
projection $p$. The explicit native return of $[p]$ is zero in
$\operatorname{Ext}^0_R(P,P)$.
The actual degree-zero morphism characteristic and the two-coordinate
calculation give this original Ext value.

Source: derived here. -/
lemma native_return_firstProjection_ext_zero :
    Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
      P 0 (Ext.mk₀ firstProjection) = 0 := by
  rw [Ext.splitTargetUnitReturn_mk₀ F G nativeAdjunction.unit,
    native_return_firstProjection_morphism_zero, Ext.mk₀_zero]

/-- **The actual projected degree-one coefficient class has zero native return.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native exact $F\dashv G$,
original doubling cokernel $Q$, original class $[T]$, actual coefficient class
$u=F_*[T]$, first projection $p$ and original unit retraction $\rho$.
The native return of the actual projected class $u;[p]$ is zero in
$\operatorname{Ext}^1_R(Q,P)$. The original left Yoneda action reduces its
return to $[T]$ followed by the proved zero degree-zero return of $p$.

Source: derived here. -/
lemma native_return_projectedExtension_zero :
    Ext.splitTargetUnitReturn F G nativeAdjunction.unit nativeFreeUnitRetraction
      (cokernel doubling) 1 projectedExtension = 0 := by
  rw [projectedExtension, baseExtension,
    Ext.splitTargetUnitReturn_original_left_action F G nativeAdjunction.unit
      nativeFreeUnitRetraction 1 0 1 (add_zero 1),
    native_return_firstProjection_ext_zero, Ext.comp_zero]

/-- **The actual original epsilon postcomposition class is nonzero.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, original doubling cokernel
$Q$, actual original class $[T]$ and original epsilon endomorphism $E$ on $P$.
Then $[T];[E]\ne0$ in $\operatorname{Ext}^1_R(Q,P)$.
Its actual integer coefficient image is the proved nonzero native class
$u;[N]$, so original vanishing would contradict that native coefficient value.

Source: derived here. -/
lemma original_epsilon_postcomposition_ne_zero :
    doubling_sequence_shortExact.extClass.comp
      (Ext.mk₀ (epsilonNatural.app P)) (add_zero 1) ≠ 0 := by
  intro h
  apply baseExtension_comp_epsilonRestricted_ne_zero
  have hm := congrArg (fun e : Ext.{0} (cokernel doubling) P 1 =>
    e.mapExactFunctor F) h
  simpa only [Ext.mapExactFunctor_comp F, Ext.mapExactFunctor_mk₀ F,
    Ext.mapExactFunctor_zero, baseExtension, epsilonRestricted] using hm

/-- **The actual projected class followed by epsilon returns to the original nonzero class.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native exact $F\dashv G$,
original doubling class $[T]$, actual projected class $u;[p]$ and restricted
epsilon $N$. The native return of $(u;[p]);[N]$ is $[T];[E]$.
The actual coefficient equation $p;N=N$ identifies the input with the
coefficient image of that original class, and the actual unit retraction
returns it exactly.

Source: derived here. -/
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

/-- **The actual native integral return does not preserve this positive-degree product.**
Fix integral regular $P=\mathbb Z\ltimes\mathbb Z$, native exact $F\dashv G$,
original doubling cokernel $Q$, actual projected class $u;[p]$, restricted
epsilon $N$ and original free-target unit retraction $\rho$.
Returning the two coefficient factors and then composing gives zero, whereas
returning their native degree-$1+0$ product gives $[T];[E]\ne0$.
This is an actual nonmultiplicative value, despite the original target unit
retracting. It retains the nonfull coefficient and noninjective target controls.

Source: derived here. -/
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
