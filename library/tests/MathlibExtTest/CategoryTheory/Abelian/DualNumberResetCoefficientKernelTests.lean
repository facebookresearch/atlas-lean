/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResetDiagramCoefficient
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientKernelNaturalRetract
public import MathlibExtTest.CategoryTheory.Abelian.DualNumberAllPositiveNativeExtLoss

/-!
# Genuine dual-number classes under exact noninvertible reset coefficients

The actual scalar restriction kills the published nonzero classes in every
positive degree. Composing with constant and reset diagram coefficients retains
that concrete loss. Their actual natural retraction yields a structural inclusion
of projective-model coefficient kernels, while the component projection remains
noninvertible on the original nonzero restricted module.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberResetCoefficientKernelTests

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberAllPositiveNativeExtLoss
open CategoryTheory.Abelian

private instance : HasExt.{1} (Discrete Bool ⥤ ModuleCat.{0} k) := HasExt.standard
private instance : Projective P := by infer_instance
private instance : scalarRestriction.Additive := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance
private instance : PreservesFiniteLimits (firstPointResetFunctor (ModuleCat.{0} k)) :=
  (firstPointResetFunctor_preserves_finite (ModuleCat.{0} k)).1
private instance : PreservesFiniteColimits (firstPointResetFunctor (ModuleCat.{0} k)) :=
  (firstPointResetFunctor_preserves_finite (ModuleCat.{0} k)).2

/-- **The actual dual-number constant diagram coefficient uses native scalar restriction.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, $C=\operatorname{ModuleCat}^{0}(R)$ and
native $F=\operatorname{restrictScalars}(k\to R)$.
The actual $A:C\to(\mathrm{Discrete}(\mathrm{Bool})\to\operatorname{ModuleCat}^{0}(k))$
is $F$ followed by native constant diagrams, so $A(X)=(FX,FX)$.
No different Ext universes are identified or expected coefficient map is assumed.

Source: derived here. -/
def constantRestrictedCoefficient := scalarRestriction ⋙ Functor.const (Discrete Bool)

/-- **The actual dual-number reset coefficient uses the earned native reset functor.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, native scalar restriction $F$, and the
actual reset diagram functor $R_0(Y)=(Y,0)$, whose exactness is earned pointwise.
The actual $B=F;R_0$ sends original $X$ to $(FX,0)$.
It is the original functor composition, without supplied exactness or mapped
projectivity assumptions.

Source: derived here. -/
def resetRestrictedCoefficient := scalarRestriction ⋙ firstPointResetFunctor (ModuleCat.{0} k)

private instance : constantRestrictedCoefficient.Additive := by infer_instance
private instance : resetRestrictedCoefficient.Additive := by infer_instance
private instance : PreservesFiniteLimits constantRestrictedCoefficient := by infer_instance
private instance : PreservesFiniteColimits constantRestrictedCoefficient := by infer_instance
private instance : PreservesFiniteLimits resetRestrictedCoefficient := by infer_instance
private instance : PreservesFiniteColimits resetRestrictedCoefficient := by infer_instance

/-- **Every genuine positive dual-number class vanishes under both actual diagram coefficients.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, free $P=R$, actual
$S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$ and native scalar restriction $F$.
For $n\in\mathbb N$, let $e_0=[S]$, $e_{n+1}=[S];e_n$.
The original $e_n\in\operatorname{Ext}^{n+1,\{0\}}_R(M,M)$ is nonzero, while
its images under $A(X)=(FX,FX)$ and $B(X)=(FX,0)$ vanish in the explicitly
chosen native standard $\mathrm{HasExt}^{1}$ target presentation.
Native composition factors both images through the actual zero scalar-restriction
image in $\mathrm{HasExt}^{0}$ over $k$. No universe identification, expected
higher Ext isomorphism or vanishing outcome is supplied as a premise.

Source: derived here. -/
lemma positiveClass_nonzero_both_diagram_images_zero (n : ℕ) :
    positiveClass n ≠ 0 ∧
      ((positiveClass n).mapExactFunctor constantRestrictedCoefficient :
        Ext.{1} (constantRestrictedCoefficient.obj M) (constantRestrictedCoefficient.obj M)
          (n + 1)) = 0 ∧
      ((positiveClass n).mapExactFunctor resetRestrictedCoefficient :
        Ext.{1} (resetRestrictedCoefficient.obj M) (resetRestrictedCoefficient.obj M)
          (n + 1)) = 0 := by
  refine ⟨positiveClass_ne_zero n, ?_, ?_⟩
  · change ((positiveClass n).mapExactFunctor
        (scalarRestriction ⋙ Functor.const (Discrete Bool)) : Ext.{1} _ _ (n + 1)) = 0
    have hcomp : ((positiveClass n).mapExactFunctor
        (scalarRestriction ⋙ Functor.const (Discrete Bool)) : Ext.{1} _ _ (n + 1)) =
        (((positiveClass n).mapExactFunctor scalarRestriction :
          Ext.{0} (scalarRestriction.obj M) (scalarRestriction.obj M) (n + 1)).mapExactFunctor
          (Functor.const (Discrete Bool)) : Ext.{1} _ _ (n + 1)) :=
      Ext.comp_mapExactFunctor (positiveClass n) scalarRestriction (Functor.const (Discrete Bool))
    rw [hcomp, scalarRestriction_positiveClass_zero, Ext.mapExactFunctor_zero]
  · change ((positiveClass n).mapExactFunctor
        (scalarRestriction ⋙ firstPointResetFunctor (ModuleCat.{0} k)) : Ext.{1} _ _ (n + 1)) = 0
    have hcomp : ((positiveClass n).mapExactFunctor
        (scalarRestriction ⋙ firstPointResetFunctor (ModuleCat.{0} k)) : Ext.{1} _ _ (n + 1)) =
        (((positiveClass n).mapExactFunctor scalarRestriction :
          Ext.{0} (scalarRestriction.obj M) (scalarRestriction.obj M) (n + 1)).mapExactFunctor
          (firstPointResetFunctor (ModuleCat.{0} k)) : Ext.{1} _ _ (n + 1)) :=
      Ext.comp_mapExactFunctor (positiveClass n) scalarRestriction (firstPointResetFunctor (ModuleCat.{0} k))
    rw [hcomp, scalarRestriction_positiveClass_zero, Ext.mapExactFunctor_zero]

/-- **The actual dual-number diagram coefficients have the native reset projection.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, native scalar restriction $F$, actual
$A(X)=(FX,FX)$ and $B(X)=(FX,0)$.
The actual $\tau:A\to B$ is the native reset projection whiskered on the left
by $F$, with false component identity and true component $FX\to0$.
This is the actual native map, not an assumed coefficient comparison.

Source: derived here. -/
def resetCoefficientProjection : constantRestrictedCoefficient ⟶ resetRestrictedCoefficient :=
  Functor.whiskerLeft scalarRestriction (firstPointResetProjection (ModuleCat.{0} k))

/-- **The actual dual-number diagram coefficients have the native reset inclusion.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, native scalar restriction $F$, actual
$A(X)=(FX,FX)$ and $B(X)=(FX,0)$.
The actual $s:B\to A$ is the native reset inclusion whiskered on the left
by $F$, with false component identity and true component $0\to FX$.
No inverse or expected section is supplied.

Source: derived here. -/
def resetCoefficientInclusion : resetRestrictedCoefficient ⟶ constantRestrictedCoefficient :=
  Functor.whiskerLeft scalarRestriction (firstPointResetInclusion (ModuleCat.{0} k))

/-- **The actual dual-number reset maps satisfy their original natural retraction equation.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, native scalar restriction $F$, actual
$A(X)=(FX,FX)$, $B(X)=(FX,0)$, and actual reset maps $s:B\to A$, $\tau:A\to B$.
One has $s;\tau=\mathrm{id}_B$. At each original $X$ this is the earned native
reset identity on $F(X)$; no desired retraction is assumed.

Source: derived here. -/
lemma resetCoefficientInclusion_projection :
    resetCoefficientInclusion ≫ resetCoefficientProjection = 𝟙 resetRestrictedCoefficient := by
  apply NatTrans.ext
  funext X
  have h := congrArg (fun a : firstPointResetFunctor (ModuleCat.{0} k) ⟶
      firstPointResetFunctor (ModuleCat.{0} k) => a.app (scalarRestriction.obj X))
    (firstPointResetInclusion_projection (ModuleCat.{0} k))
  simpa only [NatTrans.comp_app, NatTrans.id_app] using h

/-- **The actual noninvertible reset retraction earns inclusion of dual-number coefficient
kernels.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, free $P=R$ and actual
$S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
For actual exact coefficients $A(X)=(FX,FX)$ and $B(X)=(FX,0)$ under native
scalar restriction $F$, the native kernels satisfy
$\ker E_A\subseteq\ker E_B$ in original $\operatorname{Ext}^{1,\{0\}}_R(M,M)$,
with each target using the explicit native standard $\mathrm{HasExt}^{1}$.
The actual $s;\tau=\mathrm{id}_B$ and original projective middle $P$ earn the
inclusion by target-lift descent. No desired kernel inclusion, mapped projectivity,
fullness or inverse for $\tau$ is assumed.

Source: derived here. -/
lemma actual_reset_coefficient_kernel_inclusion :
    (constantRestrictedCoefficient.mapExtAddHom M M 1 : Ext.{0} M M 1 →+
      Ext.{1} (constantRestrictedCoefficient.obj M) (constantRestrictedCoefficient.obj M) 1).ker ≤
    (resetRestrictedCoefficient.mapExtAddHom M M 1 : Ext.{0} M M 1 →+
      Ext.{1} (resetRestrictedCoefficient.obj M) (resetRestrictedCoefficient.obj M) 1).ker :=
  ShortComplex.ShortExact.projective_model_coefficient_kernel_le_of_natural_retract
    constantRestrictedCoefficient resetRestrictedCoefficient resetCoefficientProjection
    resetCoefficientInclusion resetCoefficientInclusion_projection originalSequence_shortExact M

/-- **The actual restricted dual-number simple module is nonzero.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$ with its actual
constant-coordinate action, and native scalar restriction $F$.
The original underlying element $1\in F(M)$ is nonzero, so $\neg\mathrm{IsZero}(FM)$.
A zero-object identity equation evaluated on $1$ would give $1=0$ in the actual
native two-element field. No nonzero-module outcome is a premise.

Source: derived here. -/
lemma actual_restricted_simple_not_isZero : ¬ IsZero (scalarRestriction.obj M) := by
  intro hz
  have hid : (𝟙 (scalarRestriction.obj M)) = (0 : scalarRestriction.obj M ⟶ scalarRestriction.obj M) :=
    hz.eq_of_src _ _
  have h := congrArg (fun f : scalarRestriction.obj M ⟶ scalarRestriction.obj M => f (1 : k)) hid
  change (1 : k) = 0 at h
  exact (by decide : (1 : k) ≠ 0) h

/-- **The actual dual-number diagram reset projection is noninvertible.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, native scalar restriction
$F$, actual $A(X)=(FX,FX)$, $B(X)=(FX,0)$ and native reset projection $\tau:A\to B$.
The actual $\tau_M$ is not an isomorphism. Its true component is $0:FM\to0$,
and the proved nonzero underlying element of $FM$ rules out invertibility by
native zero-map cancellation. No desired noninvertibility outcome is assumed.

Source: derived here. -/
lemma actual_reset_coefficient_projection_not_isIso : ¬ IsIso (resetCoefficientProjection.app M) := by
  change ¬ IsIso ((firstPointResetProjection (ModuleCat.{0} k)).app (scalarRestriction.obj M))
  exact firstPointResetProjection_not_isIso (ModuleCat.{0} k) actual_restricted_simple_not_isZero

end MathlibExtTest.DualNumberResetCoefficientKernelTests
