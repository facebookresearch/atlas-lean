/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNonsplitNativeSequence
public import MathlibExt.CategoryTheory.Abelian.Ext.LocalTargetUnitReflection
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Lean.Elab.Tactic.Omega

/-!
# A noninjective integral target reflects a genuine nonzero extension class

The explicit native unit retraction at the regular integral dual-number module
reflects the nonzero cokernel extension of integer doubling. That same nonsplit
doubling shows the original regular target is not injective. The coefficient
image of the source cokernel is also proved nonprojective from the surviving
native positive-degree class.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralDualNumberNoninjectiveTargetReflection

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction

private instance : F.Additive := by infer_instance
private instance : PreservesFiniteLimits F := by infer_instance
private instance : PreservesFiniteColimits F := by infer_instance
private instance : Projective P := by infer_instance

/-- **The actual original doubling morphism is integer multiplication by two.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and regular original $P=R$.
The actual $R$-linear endomorphism $d:P\to P$ is $d(x)=2\cdot x$ for the native
integer action. Additivity and commutation with the original $R$-action supply
the linear laws; no scalar invertibility is used.

Source: derived here. -/
def doubling : P ⟶ P := ModuleCat.ofHom
  { toFun := fun x => (2 : ℤ) • x
    map_add' x y := smul_add (2 : ℤ) x y
    map_smul' r x := smul_comm (2 : ℤ) r x }

/-- **The actual original doubling is monic.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and $d(x)=2\cdot x$.
If $d(a,b)=d(c,e)$, the two original integer equations are $2a=2c$ and $2b=2e$,
which force equality of both coordinates. The native module-category criterion
therefore gives monicity of the actual original morphism.

Source: derived here. -/
lemma doubling_mono : Mono doubling := (ModuleCat.mono_iff_injective doubling).2 (by
  intro x y h
  have hf : (2 : ℤ) * x.fst = 2 * y.fst := by
    simpa only [TrivSqZeroExt.fst_smul, smul_eq_mul] using congrArg TrivSqZeroExt.fst h
  have hs : (2 : ℤ) * x.snd = 2 * y.snd := by
    simpa only [TrivSqZeroExt.snd_smul, smul_eq_mul] using congrArg TrivSqZeroExt.snd h
  apply TrivSqZeroExt.ext <;> omega)

attribute [local instance] doubling_mono

/-- **The actual original doubling admits no retraction.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and $d(x)=2\cdot x$.
There is no original $R$-linear $r:P\to P$ with $d;r=\mathrm{id}_P$.
Evaluating such an equation at one and using native integer additivity gives
$2(r(1)).\mathrm{fst}=1$ in Z, an impossible integral equation.

Source: derived here. -/
lemma doubling_no_retraction : ¬ ∃ r : P ⟶ P, doubling ≫ r = 𝟙 P := by
  rintro ⟨r, hr⟩
  have h := congrArg (fun f : P ⟶ P => f.hom (1 : R)) hr
  change r.hom ((2 : ℤ) • (1 : R)) = (1 : R) at h
  have hm := map_zsmul r.hom (1 : R) (2 : ℤ)
  rw [hm] at h
  have hf := congrArg TrivSqZeroExt.fst h
  change (2 : ℤ) • (r.hom (1 : R)).fst = (1 : ℤ) at hf
  simp only [smul_eq_mul] at hf
  omega

/-- **The actual original free target is not injective.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and regular original $P=R$.
Native injectivity of $P$ would factor the identity through the actual monic
$d(x)=2\cdot x$, giving a retraction of $d$. The proved integral obstruction
rules this out, so $P$ is not injective.

Source: derived here. -/
lemma original_free_target_not_injective : ¬ Injective P := by
  intro h
  obtain ⟨r, hr⟩ := h.factors (𝟙 P) doubling
  exact doubling_no_retraction ⟨r, hr⟩

/-- **The actual original doubling cokernel sequence is short exact.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and actual monic doubling $d$.
The original native sequence $T=(P\to^dP\to\operatorname{coker}(d))$ is short
exact: the native cokernel sequence earns exactness and an epic projection,
and the proved two-coordinate calculation supplies monicity.

Source: derived here. -/
lemma doubling_sequence_shortExact : (ShortComplex.cokernelSequence doubling).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact doubling)
    (by infer_instance) (by infer_instance)

/-- **The actual original doubling extension has nonzero native class.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, actual $d(x)=2\cdot x$ and
proved short exact $T=(P\to^dP\to\operatorname{coker}(d))$.
Its native class $[T]\in\operatorname{Ext}^{1,\{0\}}_R(\operatorname{coker}(d),P)$
is nonzero, because a zero class would retract $d$ by the existing original
retraction criterion, contradicting the actual integral doubling obstruction.

Source: derived here. -/
lemma doubling_extClass_ne_zero :
    (doubling_sequence_shortExact.extClass : Ext.{0} (cokernel doubling) P 1) ≠ 0 := by
  intro hz
  exact doubling_no_retraction
    ((ShortComplex.ShortExact.extClass_eq_zero_iff_exists_retraction
      doubling_sequence_shortExact).1 hz)

/-- **The noninjective original free target reflects a genuine nonzero coefficient class.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native restriction/coextension
$F\dashv G$, and the actual doubling extension $T$.
The explicit original map $\rho(x)=((x(\varepsilon)).\mathrm{snd},(x(1)).\mathrm{snd})$
retracts the native unit at $P$. The native coefficient class
$F_*[T]\in\operatorname{Ext}^{1,\{0\}}_{\mathbb Z}(F\operatorname{coker}(d),FP)$ is nonzero.
Fixed-target lift reflection applies to the original projective middle $P$ and
would otherwise kill $[T]$. Injectivity of $P$ or projectivity of the mapped source
is not an assumption; the original target was proved noninjective.

Source: derived here. -/
lemma doubling_extClass_coefficient_ne_zero :
    (doubling_sequence_shortExact.extClass.mapExactFunctor F :
      Ext.{0} (F.obj (cokernel doubling)) (F.obj P) 1) ≠ 0 := by
  intro hz
  apply doubling_extClass_ne_zero
  exact (ShortComplex.ShortExact.projective_model_coefficient_zero_iff_of_target_unit_retract
    F G nativeAdjunction.unit nativeFreeUnitRetraction native_free_unit_retraction
    doubling_sequence_shortExact doubling_sequence_shortExact.extClass).1 hz

/-- **The actual coefficient source cokernel is not projective.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, native integer restriction $F$ and actual
doubling $d:P\to P$ of regular $P=R$.
The actual $F\operatorname{coker}(d)$ is not projective in the native integer
module category: projectivity would kill the proved nonzero positive-degree
class $F_*[T]$ by native Ext vanishing.
This property is earned from the actual original extension and coefficient map.

Source: derived here. -/
lemma coefficient_doubling_cokernel_not_projective : ¬ Projective (F.obj (cokernel doubling)) := by
  intro h
  letI := h
  exact doubling_extClass_coefficient_ne_zero (Ext.eq_zero_of_projective _)

end MathlibExtTest.IntegralDualNumberNoninjectiveTargetReflection
