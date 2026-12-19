/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RelativeCoefficientKernelRepresentatives

/-!
# Actual target-lift descent and projective-model class reflection under functor retractions

A natural retraction from the original category through an exact coefficient
functor and an arbitrary return functor descends actual target lifts. The earned
original projective boundary representative then proves reflection for every
native degree-one class from that presentation, rather than only the original
short-exact extension class. Fullness and mapped projectivity are not required.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) (G : D ⥤ C)
  (η : 𝟭 C ⟶ F ⋙ G) (ρ : F ⋙ G ⟶ 𝟭 C) (w : η ≫ ρ = 𝟙 (𝟭 C))

include w in
/-- **An actual natural functor retraction descends a target lift of an original coefficient map.**
Fix abelian $C,D$ with four independent category worlds, arbitrary functors
$F:C\to D$, $G:D\to C$, and actual natural maps
$\eta:\mathrm{Id}_C\to FG$, $\rho:FG\to\mathrm{Id}_C$ with $\eta;\rho=\mathrm{id}$.
For original $i:K\to P$, $f:K\to Y$ and actual $u:F(P)\to F(Y)$ with
$F(i);u=F(f)$, the original map $u_0=\eta_P;G(u);\rho_Y$ satisfies $i;u_0=f$.
The equation follows from the original naturality squares, functor composition
and the actual retraction equation. No functor exactness, fullness, desired lift
or expected image comparison is assumed.

Source: derived here. -/
lemma target_lift_descend_of_functor_retract {K P Y : C} (i : K ⟶ P) (f : K ⟶ Y)
    (u : F.obj P ⟶ F.obj Y) (hu : F.map i ≫ u = F.map f) :
    i ≫ (η.app P ≫ G.map u ≫ ρ.app Y) = f := by
  have hη : i ≫ η.app P = η.app K ≫ G.map (F.map i) := η.naturality i
  have hρ : G.map (F.map f) ≫ ρ.app Y = ρ.app K ≫ f := ρ.naturality f
  have hw : η.app K ≫ ρ.app K = 𝟙 K := by
    have h := congrArg (fun t : 𝟭 C ⟶ 𝟭 C => t.app K) w
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  calc
    i ≫ (η.app P ≫ G.map u ≫ ρ.app Y) =
        (i ≫ η.app P) ≫ G.map u ≫ ρ.app Y := by simp only [Category.assoc]
    _ = (η.app K ≫ G.map (F.map i)) ≫ G.map u ≫ ρ.app Y := by rw [hη]
    _ = η.app K ≫ G.map (F.map i ≫ u) ≫ ρ.app Y := by
      simp only [Functor.map_comp, Category.assoc]
    _ = η.app K ≫ G.map (F.map f) ≫ ρ.app Y := by rw [hu]
    _ = η.app K ≫ (ρ.app K ≫ f) := by simp only [Category.assoc, hρ]
    _ = f := by rw [← Category.assoc, hw, Category.id_comp]

variable [HasExt.{wC} C] [HasExt.{wD} D] [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

include w in
/-- **An exact coefficient with an actual functor retraction reflects every projective-model
class.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, arbitrary $G:D\to C$, and actual
$\eta:\mathrm{Id}_C\to FG$, $\rho:FG\to\mathrm{Id}_C$ with $\eta;\rho=\mathrm{id}$.
For original short exact $S=(K\to^iP\to X)$ with native projective $P$,
arbitrary original $Y$ and $e\in\operatorname{Ext}^1(X,Y)$,
$\operatorname{Ext}(F)(e)=0$ if and only if $e=0$.
The original projective model earns $f:K\to Y$ with $[S];\operatorname{mk}_0(f)=e$.
A vanishing coefficient image earns an actual target lift, which the proved
retraction formula descends to $u_0:P\to Y$ with $i;u_0=f$; native class
composition then kills the original class. No $F$-fullness, projectivity of
$F(P)$, exactness of $G$ or expected Ext isomorphism is assumed.

Source: derived here. -/
lemma projective_model_coefficient_zero_iff_of_functor_retract
    {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]
    {Y : C} (e : Ext.{wC} S.X₃ Y 1) :
    (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 ↔ e = 0 := by
  constructor
  · intro he
    obtain ⟨f, hf, u, hu⟩ :=
      (coefficient_kernel_iff_projective_model_target_lift hS F e).1 he
    let u₀ := η.app S.X₂ ≫ G.map u ≫ ρ.app Y
    have hu₀ : S.f ≫ u₀ = f := target_lift_descend_of_functor_retract F G η ρ w S.f f u hu
    have hlift : (Ext.mk₀ S.f).comp (Ext.mk₀ u₀) (zero_add 0) = Ext.mk₀ f := by
      rw [Ext.mk₀_comp_mk₀, hu₀]
    have hz := hS.extClass_comp_assoc (Ext.mk₀ u₀)
      (h := (show 1 + 0 = 1 by decide))
    rw [hlift] at hz
    exact hf.symm.trans hz
  · intro he
    rw [he, Ext.mapExactFunctor_zero]

end CategoryTheory.ShortComplex.ShortExact
