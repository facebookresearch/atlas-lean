/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNonsplitNativeSequence
public import MathlibExt.CategoryTheory.Abelian.Ext.LocalTargetUnitReflection

/-!
# Every positive integral dual-number class survives originally and is lost under restriction

The actual original self-extension and native projective-middle exactness give
nonzero classes in every positive degree. Integer restriction kills them because
the actual restricted quotient is the native free integer module. The original
unit at that quotient therefore has no retraction, in contrast with the explicit
unit retraction at the regular ring module.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.IntegralDualNumberAllPositiveLoss

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNonsplitNativeSequence

private instance : F.Additive := by infer_instance
private instance : PreservesFiniteLimits F := by infer_instance
private instance : PreservesFiniteColimits F := by infer_instance
private instance : Projective P := by infer_instance

/-- **The actual original integral self-extension recursively defines every positive class.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, regular $P=R$, and the
proved short exact $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
For $n\in\mathbb N$, define $e_0=[S]\in\operatorname{Ext}^{1,\{0\}}_R(M,M)$ and
$e_{n+1}=[S];e_n\in\operatorname{Ext}^{n+2,\{0\}}_R(M,M)$ by native Yoneda
composition. The original objects, inclusion and projection remain fixed.

Source: derived here. -/
def positiveClass : (n : ℕ) → Ext.{0} M M (n + 1)
  | 0 => originalSequence_shortExact.extClass
  | n + 1 => originalSequence_shortExact.extClass.comp (positiveClass n)
      (Nat.add_comm 1 (n + 1))

/-- **Every actual original positive integral dual-number class is nonzero.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$ and original
$S=(M\to^{(0,-)}P=R\to^{\mathrm{fst}}M)$, with $e_0=[S]$ and $e_{n+1}=[S];e_n$.
For every $n\in\mathbb N$, $e_n\ne0$ in native
$\operatorname{Ext}^{n+1,\{0\}}_R(M,M)$.
The base class is the proved nonsplit original extension. Native contravariant
exactness would lift any zero next class to $\operatorname{Ext}^{n+1}_R(P,M)$;
original projectivity kills that lift and would kill the preceding class.

Source: derived here. -/
lemma positiveClass_ne_zero (n : ℕ) : positiveClass n ≠ 0 := by
  induction n with
  | zero => exact original_extClass_ne_zero
  | succ n ih =>
      intro hz
      change originalSequence_shortExact.extClass.comp (positiveClass n)
        (Nat.add_comm 1 (n + 1)) = 0 at hz
      obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ originalSequence_shortExact M
        (positiveClass n) (Nat.add_comm 1 (n + 1)) hz
      have hzero : b = 0 := Ext.eq_zero_of_projective b
      rw [hzero, Ext.comp_zero] at hb
      exact ih hb.symm

/-- **The native integer coefficient map kills every actual positive class.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, native restriction
$F$ and original classes $e_0=[S]$, $e_{n+1}=[S];e_n$.
For every $n\in\mathbb N$, $F_*e_n=0$ in
$\operatorname{Ext}^{n+1,\{0\}}_{\mathbb Z}(FM,FM)$.
The actual $FM$ is the regular integer module, whose native projectivity earns
positive-degree vanishing. The original classes remain nonzero; no expected
Ext group or coefficient-vanishing premise is supplied.

Source: derived here. -/
lemma positiveClass_integerRestriction_zero (n : ℕ) :
    ((positiveClass n).mapExactFunctor F : Ext.{0} (F.obj M) (F.obj M) (n + 1)) = 0 := by
  letI : Projective (F.obj M) := inferInstanceAs (Projective (ModuleCat.of ℤ ℤ))
  exact Ext.eq_zero_of_projective _

/-- **The actual native unit at the quotient target has no original retraction.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, quotient $M=\mathbb Z$, native integer
restriction/coextension $F\dashv G$ and the actual original self-extension $S$.
There is no original $r:GFM\to M$ with $\eta_M;r=\mathrm{id}_M$.
The genuine nonzero degree-one class $[S]$ has zero coefficient image; the proved
fixed-target unit lift criterion would otherwise force its original class to
vanish. Exactness of $G$, fullness and unit nonsplitting are not hypotheses.

Source: derived here. -/
lemma native_quotient_unit_no_retraction :
    ¬ ∃ r : G.obj (F.obj M) ⟶ M, nativeAdjunction.unit.app M ≫ r = 𝟙 M :=
  ShortComplex.ShortExact.target_unit_no_retraction_of_nonzero_lost_projective_model_class
    F G nativeAdjunction.unit originalSequence_shortExact
    originalSequence_shortExact.extClass original_extClass_ne_zero
    original_extClass_integerRestriction_zero

end MathlibExtTest.IntegralDualNumberAllPositiveLoss
