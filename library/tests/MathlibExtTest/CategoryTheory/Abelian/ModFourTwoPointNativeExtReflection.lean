/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.FunctorRetractSectionReflection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTwoPointPostFunctorReadouts
public import MathlibExtTest.CategoryTheory.Abelian.ModFourAllPositiveExtTests
public import Mathlib.CategoryTheory.Products.Basic

/-!
# A genuine nonfull coefficient functor with native return maps reflects extension classes

The actual two-point constant functor has a native return by evaluation at
either point. The existing const-comp-evaluation isomorphism supplies its
natural retraction maps. Thus its native Ext map reflects original extension
classes despite nonfullness. The native standard Ext universes are fixed
explicitly; no equality between different universe presentations is claimed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ModFourTwoPointNativeExtReflection

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTwoPointPostFunctorReadouts

private instance : HasExt.{1} C := HasExt.standard
private instance : HasExt.{1} (Discrete Bool ⥤ C) := HasExt.standard
private instance : twoPointPostFunctor.Additive := by infer_instance
private instance : PreservesFiniteLimits twoPointPostFunctor :=
  twoPointPostFunctor_exact_faithful_nonfull.1
private instance : PreservesFiniteColimits twoPointPostFunctor :=
  twoPointPostFunctor_exact_faithful_nonfull.2.1

/-- **The actual nonfull two-point coefficient reflects native extension classes through either
native return.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}(R)$, actual
$F=\operatorname{const}_{\mathrm{Discrete}(\mathrm{Bool})}$, and the native standard
$\mathrm{HasExt}^{1}$ presentations of $C$ and the two-point functor category.
For any original short exact $S$ with witness $h_S$ and either $b:\mathrm{Bool}$,
$\operatorname{Ext}(F)([S])=0\iff[S]=0$.
The native const-comp-evaluation isomorphism at $b$ provides actual maps
$\eta:\mathrm{Id}\to F\operatorname{ev}_b$ and $\rho:F\operatorname{ev}_b\to\mathrm{Id}$
with $\eta;\rho=\mathrm{id}$. The proved functor-retraction criterion applies;
no fullness or expected Ext comparison is assumed.

Source: derived here. -/
lemma twoPoint_extClass_zero_iff (S : ShortComplex C) (hS : S.ShortExact) (b : Bool) :
    (hS.extClass.mapExactFunctor twoPointPostFunctor :
      Abelian.Ext.{1} (twoPointPostFunctor.obj S.X₃) (twoPointPostFunctor.obj S.X₁) 1) = 0 ↔
        hS.extClass = (0 : Abelian.Ext.{1} S.X₃ S.X₁ 1) := by
  let e : twoPointPostFunctor ⋙ ((evaluation (Discrete Bool) C).obj (Discrete.mk b)) ≅ 𝟭 C :=
    Functor.constCompEvaluationObj C (Discrete.mk b)
  exact ShortComplex.ShortExact.extClass_map_zero_iff_of_functor_retract twoPointPostFunctor
    ((evaluation (Discrete Bool) C).obj (Discrete.mk b)) e.inv e.hom e.inv_hom_id hS

/-- **The actual original Mod Four class is nonzero in the explicitly chosen native standard
universe.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$ and original
$S=(M\to^iP\to^pM)$ with $i(1)=2$, reduction $p$ and its actual short exact witness.
Its native class in $\operatorname{Ext}^{1,\{1\}}_R(M,M)$ is nonzero.
A zero class in that presentation would give an actual section of $p$; the
same native criterion would make the retained small-universe class zero,
contradicting its published nonvanishing. This uses the actual section property,
not an assumed equality of the two Ext universe presentations.

Source: derived here. -/
lemma original_standard_extClass_ne_zero :
    (hS.extClass : Abelian.Ext.{1} M M 1) ≠ 0 := by
  intro hz
  have hsection : ∃ s : M ⟶ P, s ≫ p = 𝟙 M :=
    (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section hS).1 hz
  have hz0 : hS.extClass = (0 : Abelian.Ext.{0} M M 1) :=
    (ShortComplex.ShortExact.extClass_eq_zero_iff_exists_section hS).2 hsection
  exact MathlibExtTest.ModFourAllPositiveExt.extClass_ne_zero hz0

/-- **The actual nonfull two-point coefficient preserves the genuine original nonzero class.**
For $R=\mathbb Z/4$, $M=\mathbb Z/2$, original nonsplit
$S=(M\to^{2}R\to^{\mathrm{reduction}}M)$, actual exact faithful nonfull
two-point constant coefficient $F$, and native $\mathrm{HasExt}^{1}$ for the
original and two-point functor categories,
$\operatorname{Ext}(F)([S])\ne0$.
Its actual native return reflects vanishing, and the original standard class is
nonzero. Nonfullness alone causes no loss here; no mapped-projectivity input occurs.

Source: derived here. -/
lemma twoPoint_original_extClass_ne_zero :
    (hS.extClass.mapExactFunctor twoPointPostFunctor :
      Abelian.Ext.{1} (twoPointPostFunctor.obj M) (twoPointPostFunctor.obj M) 1) ≠ 0 := by
  intro hz
  exact original_standard_extClass_ne_zero
    ((twoPoint_extClass_zero_iff MathlibExtTest.ModFourAllPositiveExt.S hS false).1 hz)

end MathlibExtTest.ModFourTwoPointNativeExtReflection
