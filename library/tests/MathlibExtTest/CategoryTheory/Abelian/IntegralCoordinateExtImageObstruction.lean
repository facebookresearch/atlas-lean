/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientNaturalEndExtObstruction
public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeExactCoefficientUpgrade
public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNoninjectiveTargetReflection
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Lean.Elab.Tactic.Omega

/-!
# An integral coefficient class outside the Ext image

For the integral dual-number ring, restrict the doubling extension and postcompose with
first-coordinate projection. The epsilon endpoint obstruction is the negative of a nonzero
extension class. Thus the projected class is nonzero and is outside the source Ext image.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralCoordinateExtImageObstruction

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeExactCoefficientUpgrade
open MathlibExtTest.IntegralDualNumberNoninjectiveTargetReflection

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
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$.
Define the natural endomorphism of the identity on $R$-modules whose component is
multiplication by $\varepsilon$. -/
def epsilonNatural : 𝟭 C ⟶ 𝟭 C where
  app X := ModuleCat.ofHom
    { toFun := fun x => epsilon • x
      map_add' x y := smul_add epsilon x y
      map_smul' r x := smul_comm epsilon r x }
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change epsilon • f.hom x = f.hom (epsilon • x)
    exact (f.hom.map_smul epsilon x).symm

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$.
Define $N:FP\to FP$ as the restriction of multiplication by $\varepsilon$ on $P$. -/
def epsilonRestricted : F.obj P ⟶ F.obj P := F.map (epsilonNatural.app P)

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. For
$x=(a,b)\in FP$, the restricted epsilon map satisfies $N(x)=(0,a)$. -/
lemma epsilonRestricted_apply (x : R) : epsilonRestricted.hom x = (0, x.fst) := by
  change epsilon * x = (0, x.fst)
  rw [epsilon_mul]
  apply TrivSqZeroExt.ext <;> simp [epsilon]

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$.
Define the integer-linear first-coordinate projection $p:FP\to FP$ by $p(a,b)=(a,0)$. -/
def firstProjection : F.obj P ⟶ F.obj P := ModuleCat.ofHom
  { toFun := fun x => (x.fst, 0)
    map_add' x y := by
      apply TrivSqZeroExt.ext <;> simp
    map_smul' n x := by
      apply TrivSqZeroExt.ext <;> simp }

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
coordinate maps satisfy $p; N=N$. -/
lemma firstProjection_comp_epsilonRestricted :
    firstProjection ≫ epsilonRestricted = epsilonRestricted := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change epsilonRestricted.hom (firstProjection.hom x) = epsilonRestricted.hom x
  rw [epsilonRestricted_apply, epsilonRestricted_apply]
  rfl

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
coordinate maps satisfy $N; p=0$. -/
lemma epsilonRestricted_comp_firstProjection :
    epsilonRestricted ≫ firstProjection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change firstProjection.hom (epsilonRestricted.hom x) = 0
  rw [epsilonRestricted_apply]
  rfl

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
restricted epsilon endomorphism $N$ is nonzero, since $N(1)=(0,1)$. -/
lemma epsilonRestricted_ne_zero : epsilonRestricted ≠ 0 := by
  intro h
  have hx := congrArg (fun f : F.obj P ⟶ F.obj P => (f.hom (1 : R)).snd) h
  change (epsilonRestricted.hom (1 : R)).snd = 0 at hx
  rw [epsilonRestricted_apply] at hx
  change (1 : ℤ) = 0 at hx
  omega

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$.
There is no $R$-linear endomorphism $a:P\to P$ with $Fa=p$. Every such endomorphism commutes
with epsilon, whereas $p; N=N\ne0$ and $N; p=0$. -/
lemma firstProjection_no_original_morphism_lift :
    ¬ ∃ a : P ⟶ P, F.map a = firstProjection := by
  rintro ⟨a, ha⟩
  have hm := congrArg F.map (epsilonNatural.naturality a)
  change F.map (a ≫ epsilonNatural.app P) = F.map (epsilonNatural.app P ≫ a) at hm
  simp only [F.map_comp, ha] at hm
  change firstProjection ≫ epsilonRestricted = epsilonRestricted ≫ firstProjection at hm
  rw [firstProjection_comp_epsilonRestricted, epsilonRestricted_comp_firstProjection] at hm
  exact epsilonRestricted_ne_zero hm

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
restriction functor $F:\operatorname{ModuleCat}(R)\to\operatorname{ModuleCat}(\mathbb Z)$ is
not full. -/
lemma integerRestriction_not_full : ¬ F.Full := by
  intro h
  letI := h
  exact firstProjection_no_original_morphism_lift
    ⟨F.preimage firstProjection, F.map_preimage firstProjection⟩

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. Let
$d:P\to P$ be doubling. There is no integer-linear $g:FP\to FP$ with $Fd; g=N$, because
evaluation at $1$ would give $2(g(1)).\mathrm{snd}=1$ in $\mathbb Z$. -/
lemma doubling_no_epsilonRestricted_lift :
    ¬ ∃ g : F.obj P ⟶ F.obj P, F.map doubling ≫ g = epsilonRestricted := by
  rintro ⟨g, hg⟩
  have h := congrArg (fun a : F.obj P ⟶ F.obj P => (a.hom (1 : R)).snd) hg
  change (g.hom ((2 : ℤ) • (1 : R))).snd = (epsilonRestricted.hom (1 : R)).snd at h
  rw [epsilonRestricted_apply] at h
  simp only [TrivSqZeroExt.snd_mk] at h
  rw [g.hom.map_smul] at h
  change (2 : ℤ) * (g.hom (1 : R)).snd = 1 at h
  omega

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. Let
$d:P\to P$ be doubling and $Q=\operatorname{coker}d$. Define $u=F_*[P\xrightarrow{d}P\to
Q]\in\operatorname{Ext}^1_{\mathbb Z}(FQ,FP)$. -/
def baseExtension : Ext.{0} (F.obj (cokernel doubling)) (F.obj P) 1 :=
  doubling_sequence_shortExact.extClass.mapExactFunctor F

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. For
the restricted doubling class $u$, the postcomposition $u; [N]$ is nonzero in
$\operatorname{Ext}^1_{\mathbb Z}(FQ,FP)$. -/
lemma baseExtension_comp_epsilonRestricted_ne_zero :
    baseExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1) ≠ 0 := by
  intro h
  let hS := doubling_sequence_shortExact.map_of_exact F
  have hc : hS.extClass.comp (Ext.mk₀ epsilonRestricted) (add_zero 1) = 0 := by
    simpa only [baseExtension, Ext.mapExactFunctor_extClass F] using h
  obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ hS (F.obj P)
    (Ext.mk₀ epsilonRestricted) (add_zero 1) hc
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective (F.obj P) (F.obj P)).2 b
  rw [← hg, Ext.mk₀_comp_mk₀] at hb
  have hf : F.map doubling ≫ g = epsilonRestricted :=
    (Ext.mk₀_bijective (F.obj P) (F.obj P)).1 hb
  exact doubling_no_epsilonRestricted_lift ⟨g, hf⟩

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. For
the restricted doubling class $u$, define the projected class $u;
[p]\in\operatorname{Ext}^1_{\mathbb Z}(FQ,FP)$. -/
def projectedExtension : Ext.{0} (F.obj (cokernel doubling)) (F.obj P) 1 :=
  baseExtension.comp (Ext.mk₀ firstProjection) (add_zero 1)

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
epsilon endpoint obstruction of the projected class $u; [p]$ is $-(u; [N])$. -/
lemma projectedExtension_naturalEndObstruction :
    Ext.coefficientNaturalEndObstruction F epsilonNatural (cokernel doubling) P 1
        projectedExtension =
      -(baseExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1)) := by
  have hu := Ext.coefficientNaturalEndObstruction_mapExactFunctor F epsilonNatural
    doubling_sequence_shortExact.extClass
  change (Ext.mk₀ (F.map (epsilonNatural.app (cokernel doubling)))).comp
      baseExtension (zero_add 1) -
    baseExtension.comp (Ext.mk₀ epsilonRestricted) (add_zero 1) = 0 at hu
  have hnat := sub_eq_zero.mp hu
  change (Ext.mk₀ (F.map (epsilonNatural.app (cokernel doubling)))).comp
      (baseExtension.comp (Ext.mk₀ firstProjection) (add_zero 1)) (zero_add 1) -
    (baseExtension.comp (Ext.mk₀ firstProjection) (add_zero 1)).comp
      (Ext.mk₀ epsilonRestricted) (add_zero 1) = _
  rw [← Ext.comp_assoc_of_third_deg_zero, hnat,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    epsilonRestricted_comp_firstProjection, Ext.mk₀_zero, Ext.comp_zero,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    firstProjection_comp_epsilonRestricted, zero_sub]

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$.
There is no $e\in\operatorname{Ext}^1_R(Q,P)$ with $F_*e=u; [p]$. -/
lemma projectedExtension_not_in_coefficient_image :
    ¬ ∃ e : Ext.{0} (cokernel doubling) P 1, e.mapExactFunctor F = projectedExtension := by
  apply Ext.not_exists_coefficient_image_of_naturalEndObstruction_ne_zero F
    epsilonNatural projectedExtension
  rw [projectedExtension_naturalEndObstruction]
  exact neg_ne_zero.mpr baseExtension_comp_epsilonRestricted_ne_zero

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
projected class $u; [p]\in\operatorname{Ext}^1_{\mathbb Z}(FQ,FP)$ is nonzero. -/
lemma projectedExtension_ne_zero : projectedExtension ≠ 0 := by
  intro h
  apply projectedExtension_not_in_coefficient_image
  exact ⟨0, by rw [Ext.mapExactFunctor_zero, h]⟩

/-- Let $R=\mathbb Z[\varepsilon]/(\varepsilon^2)$, $P=R$, $F$ restriction to integer modules,
and $G$ its coextension right adjoint. Write $\eta$ for the adjunction unit and
$\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$ for its retraction at $P$. The
split-unit image obstruction of $u; [p]$ through $\rho$ is nonzero. -/
lemma projectedExtension_splitTargetUnitObstruction_ne_zero :
    Ext.splitTargetUnitObstruction F G nativeAdjunction.unit nativeFreeUnitRetraction
      (cokernel doubling) 1 projectedExtension ≠ 0 := by
  apply Ext.splitTargetUnitObstruction_ne_zero_of_naturalEndObstruction F epsilonNatural G
    nativeAdjunction.unit nativeFreeUnitRetraction native_free_unit_retraction
    1 projectedExtension
  rw [projectedExtension_naturalEndObstruction]
  exact neg_ne_zero.mpr baseExtension_comp_epsilonRestricted_ne_zero

end MathlibExtTest.IntegralCoordinateExtImageObstruction
