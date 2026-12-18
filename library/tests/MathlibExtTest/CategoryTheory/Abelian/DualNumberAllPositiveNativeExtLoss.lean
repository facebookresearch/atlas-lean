/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.DualNumberFaithfulNativeExtClassLoss
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Genuine positive-degree classes lost by native exact faithful scalar restriction

The original dual-number self-extension has a native projective middle object.
Repeated native Yoneda composition gives a nonzero class in every positive degree.
Restriction to the base field kills all of them, since the actual restricted
source is a vector space with its earned native basis and hence is projective.
No mapped projectivity is an input premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberAllPositiveNativeExtLoss

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberFaithfulNativeExtClassLoss

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Projective P := by infer_instance
private instance : scalarRestriction.Additive := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance
private instance : Projective (scalarRestriction.obj M) :=
  ModuleCat.projective_of_free (Module.Basis.ofVectorSpace k (scalarRestriction.obj M))

/-- **The actual dual-number self-extension gives native classes in every positive degree.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, free $P=R$,
and actual short exact $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
For $n\in\mathbb N$, define $e_0=[S]\in\operatorname{Ext}^1_R(M,M)$ and
$e_{n+1}=[S];e_n\in\operatorname{Ext}^{n+2}_R(M,M)$ by native Yoneda composition.
These are the actual original sequence's classes, without an expected higher Ext
isomorphism or assumed nonzero result.

Source: derived here. -/
def positiveClass : (n : ℕ) → Abelian.Ext.{0} M M (n + 1)
  | 0 => originalSequence_shortExact.extClass
  | n + 1 => originalSequence_shortExact.extClass.comp (positiveClass n) (by omega)

/-- **Every actual positive-degree dual-number class is nonzero.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, free $P=R$,
and actual $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$.
For every $n\in\mathbb N$, the native recursion $e_0=[S]$, $e_{n+1}=[S];e_n$
has $e_n\ne0$. The degree-one class is nonzero by the actual nonsplit projection.
If a later composition vanished, the native contravariant Ext sequence would
express $e_n$ through positive Ext from the original free middle $P$; native
projectivity makes that input zero and contradicts the preceding nonzero class.

Source: derived here. -/
lemma positiveClass_ne_zero (n : ℕ) : positiveClass n ≠ 0 := by
  induction n with
  | zero => exact original_extClass_ne_zero
  | succ n ih =>
    intro hz
    have hc : originalSequence_shortExact.extClass.comp (positiveClass n)
        (show 1 + (n + 1) = (n + 1) + 1 by omega) = 0 := hz
    obtain ⟨a, ha⟩ := Abelian.Ext.contravariant_sequence_exact₁
      originalSequence_shortExact M (positiveClass n) (by omega) hc
    have ha0 := Abelian.Ext.eq_zero_of_projective a
    rw [ha0, Abelian.Ext.comp_zero] at ha
    exact ih ha.symm

/-- **Native exact faithful scalar restriction kills every actual positive class.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, actual
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$,
$e_0=[S]$, $e_{n+1}=[S];e_n$, and native
$F=\operatorname{restrictScalars}(k\to R)$, one has
$\operatorname{Ext}(F)(e_n)=0\in\operatorname{Ext}^{n+1}_k(FM,FM)$ for all
$n\in\mathbb N$. The actual restricted source is a vector space over $k$;
its native basis proves projectivity, and the native positive Ext vanishing
theorem supplies the result. Projectivity of $FM$ is earned, not assumed.

Source: derived here. -/
lemma scalarRestriction_positiveClass_zero (n : ℕ) :
    ((positiveClass n).mapExactFunctor scalarRestriction :
      Abelian.Ext.{0} (scalarRestriction.obj M) (scalarRestriction.obj M) (n + 1)) = 0 :=
  Abelian.Ext.eq_zero_of_projective _

/-- **The native Ext map of the actual exact faithful nonfull restriction fails injectivity in
every positive degree.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, actual
$S=(M\to^{(0,-)}R\to^{\mathrm{fst}}M)$ and native exact faithful nonfull
$F=\operatorname{restrictScalars}(k\to R)$.
For every $n\in\mathbb N$, its canonical additive map
$\operatorname{Ext}^{n+1}_R(M,M)\to\operatorname{Ext}^{n+1}_k(FM,FM)$ is not injective.
The explicit classes $e_0=[S]$, $e_{n+1}=[S];e_n$ are nonzero and map to zero;
this is a concrete failure of
higher-class reflection and uses no global Ext comparison factory.

Source: derived here. -/
lemma scalarRestriction_mapExtAddHom_positive_not_injective (n : ℕ) :
    ¬ Function.Injective ((scalarRestriction.mapExtAddHom M M (n + 1)) :
      Abelian.Ext.{0} M M (n + 1) →+
        Abelian.Ext.{0} (scalarRestriction.obj M) (scalarRestriction.obj M) (n + 1)) := by
  intro h
  apply positiveClass_ne_zero n
  apply h
  simpa only [Functor.mapExtAddHom_apply, Abelian.Ext.mapExactFunctor_zero] using
    scalarRestriction_positiveClass_zero n

end MathlibExtTest.DualNumberAllPositiveNativeExtLoss
