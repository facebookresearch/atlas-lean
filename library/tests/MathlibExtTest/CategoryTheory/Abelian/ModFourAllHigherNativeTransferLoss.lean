/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.ModEightNativeSquareTransferLoss
public import Lean.Elab.Tactic.Omega

/-!
# Nonzero native counit classes are lost by every transfer degree at least two

The actual modulo-four self-extension has projective regular middle. Native
contravariant exactness makes left composition by its original class injective
in every positive degree, so all its native powers are nonzero. The integer
restriction of its square is zero by the modulo-eight comparison, and therefore
all subsequent powers restrict to zero. The actual coefficient counit section
gives nonzero prelift classes whose source-unit transfers vanish in every
degree at least two.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace MathlibExtTest.ModFourAllHigherNativeTransferLoss

open MathlibExtTest.NonexactScalarExtensionNativeExtTransfer
open MathlibExtTest.ModFourNativeSquareCounitPrelift
open MathlibExtTest.ModEightNativeSquareTransferLoss

private instance : G.Additive := by infer_instance
private instance : PreservesFiniteLimits G := by infer_instance
private instance : PreservesFiniteColimits G := by infer_instance
private instance : Projective P := by infer_instance

/-- **The actual native self-extension class has ordered original powers in every degree.**
Fix the original modulo-four self-extension class $e$ on $M=\mathbb Z/2$.
The degree-zero power is $[\mathrm{id}_M]$, and the next power is the native
Yoneda product of $e$ with the previous power.
The original degree equation $1+n=n+1$ fixes the native product target degree.

Source: derived here. -/
def nativePower : (n : ℕ) → Ext.{0} M M n
  | 0 => Ext.mk₀ (𝟙 M)
  | n + 1 => selfSequence_shortExact.extClass.comp (nativePower n)
      (show 1 + n = n + 1 by omega)

/-- **Left composition by the actual self-extension reflects zero in every positive degree.**
Fix the original modulo-four self-extension class $e$, regular projective
middle $P$ and actual $a\in\operatorname{Ext}^{n+1}_R(M,M)$.
If $e;a=0$, then $a=0$. Native contravariant Ext exactness lifts $a$ from
$\operatorname{Ext}^{n+1}_R(P,M)$, and native projective-source vanishing
kills that actual lifted class.

Source: derived here. -/
lemma native_left_class_positive_zero_iff (n : ℕ) (a : Ext.{0} M M (n + 1)) :
    selfSequence_shortExact.extClass.comp a (show 1 + (n + 1) = n + 2 by omega) = 0 ↔
      a = 0 := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁ selfSequence_shortExact M a
      (show 1 + (n + 1) = n + 2 by omega) h
    have hz : b = 0 := Ext.eq_zero_of_projective b
    rw [hz, Ext.comp_zero] at hb
    exact hb.symm
  · intro h
    rw [h, Ext.comp_zero]

/-- **Every actual positive native self-extension power is nonzero.**
Fix the original modulo-four class $e$ of $M\to P\to M$.
For every $n\in\mathbb N$, its actual power in degree $n+1$ is nonzero.
The first power is the proved nonzero original class; native left-class
zero reflection through the projective middle proves the induction step.

Source: derived here. -/
lemma nativePower_positive_ne_zero (n : ℕ) : nativePower (n + 1) ≠ 0 := by
  induction n with
  | zero =>
    simpa only [nativePower, Ext.comp_mk₀_id] using self_extClass_ne_zero
  | succ n ih =>
    intro h
    apply ih
    exact (native_left_class_positive_zero_iff n (nativePower (n + 1))).1 h

/-- **Every actual native power in degree at least two has zero integer restriction.**
Fix the original modulo-four self-extension class $e$ and exact integer
restriction $G$. For every $n\in\mathbb N$, $G_*(e^{n+2})=0$.
The actual degree-two value is the proved modulo-eight comparison vanishing.
Native exact-functor Ext composition and the preceding zero value give each
successive degree.

Source: derived here. -/
lemma nativePower_restriction_zero (n : ℕ) :
    (nativePower (n + 2)).mapExactFunctor G = 0 := by
  induction n with
  | zero =>
    simpa only [nativePower, Ext.comp_mk₀_id] using restricted_self_extClass_square_zero
  | succ n ih =>
    change (selfSequence_shortExact.extClass.comp (nativePower (n + 2))
      (show 1 + (n + 2) = (n + 1) + 2 by omega)).mapExactFunctor G = 0
    rw [Ext.mapExactFunctor_comp G, ih, Ext.comp_zero]

/-- **The actual native positive power has a coefficient counit prelift in each degree.**
Fix native scalar extension/restriction from integers to modulo four.
For every $n\in\mathbb N$, the actual degree-$n$ coefficient class is
$[\varepsilon_M];e^n\in\operatorname{Ext}^n_R(FGM,M)$.
The original coefficient counit and native power supply the class directly.

Source: derived here. -/
def nativePowerCounitPrelift (n : ℕ) : Ext.{0} (F.obj (G.obj M)) M n :=
  (Ext.mk₀ (nativeAdjunction.counit.app M)).comp (nativePower n) (zero_add n)

/-- **Every actual positive counit power prelift is nonzero.**
Fix native scalar extension/restriction from integers to modulo four.
For every $n\in\mathbb N$, the actual degree-$n+1$ counit prelift is nonzero.
Precomposition by the proved native coefficient counit section recovers the
nonzero original power, so zero coefficient value is impossible.

Source: derived here. -/
lemma nativePowerCounitPrelift_positive_ne_zero (n : ℕ) :
    nativePowerCounitPrelift (n + 1) ≠ 0 := by
  intro h
  have hs : (Ext.mk₀ (nativeCounitSection M)).comp
      (nativePowerCounitPrelift (n + 1)) (zero_add (n + 1)) = nativePower (n + 1) := by
    rw [nativePowerCounitPrelift, Ext.mk₀_comp_mk₀_assoc, nativeCounitSection_comp,
      Ext.mk₀_id_comp]
  rw [h, Ext.comp_zero] at hs
  exact nativePower_positive_ne_zero n hs.symm

/-- **Every actual counit power prelift in degree at least two has zero original transfer.**
Fix native scalar extension/restriction from integers to modulo four.
For every $n\in\mathbb N$, the actual coefficient counit prelift in degree
$n+2$ has zero source-unit transfer to the original integer Ext group.
The native right triangle identifies its transfer with the proved zero
integer restriction of the actual original power.

Source: derived here. -/
lemma nativePowerCounitPrelift_transfer_zero (n : ℕ) :
    Ext.unitSourceExtTransfer F G nativeAdjunction.unit (𝟙 (G.obj M))
      (n + 2) (nativePowerCounitPrelift (n + 2)) = 0 := by
  rw [nativePowerCounitPrelift, Ext.unitSourceExtTransfer_counit F G nativeAdjunction]
  exact nativePower_restriction_zero n

/-- **The actual source-unit transfer is noninjective in every degree at least two.**
Fix native integer-to-modulo-four scalar extension/restriction $F\dashv G$.
For every $n\in\mathbb N$, the native transfer from
$\operatorname{Ext}^{n+2}_R(FGM,M)$ to
$\operatorname{Ext}^{n+2}_{\mathbb Z}(GM,GM)$ is not injective.
The actual counit power prelift is nonzero and transfers to zero; no Ext-group
identification, left-functor exactness or image-projectivity premise is assumed.

Source: derived here. -/
lemma native_all_higher_transfer_not_injective (n : ℕ) :
    ¬ Function.Injective (Ext.unitSourceExtTransfer F G nativeAdjunction.unit
      (𝟙 (G.obj M)) (n + 2) :
      Ext.{0} (F.obj (G.obj M)) M (n + 2) →+ Ext.{0} (G.obj M) (G.obj M) (n + 2)) := by
  intro h
  have hz : nativePowerCounitPrelift (n + 2) = 0 :=
    h (by rw [nativePowerCounitPrelift_transfer_zero, map_zero])
  exact nativePowerCounitPrelift_positive_ne_zero (n + 1) hz

end MathlibExtTest.ModFourAllHigherNativeTransferLoss
