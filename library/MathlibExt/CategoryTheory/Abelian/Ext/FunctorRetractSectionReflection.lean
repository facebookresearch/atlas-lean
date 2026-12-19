/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ShortExactSectionCriterion
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Actual functor retractions descend sections and reflect native extension classes

Natural maps from the identity to a coefficient functor followed by a return
functor, and back, give an actual retraction. Applying the return functor to a
mapped section and composing those maps produces an original section.
An exact additive coefficient therefore reflects vanishing of original
short-exact extension classes under this structural retraction. Neither fullness
nor exactness of the return functor is required.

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
/-- **An actual natural functor retraction descends a mapped section.**
Fix abelian $C:\mathrm{Type}\,u_C$ and $D:\mathrm{Type}\,u_D$ with
independent hom worlds $v_C,v_D$, functors $F:C\to D$, $G:D\to C$,
actual natural maps $\eta:\mathrm{Id}_C\to FG$ and $\rho:FG\to\mathrm{Id}_C$
with $\eta;\rho=\mathrm{id}$. For an original $p:X\to Y$ and actual
$s:F(Y)\to F(X)$ satisfying $s;F(p)=\mathrm{id}_{F(Y)}$, the displayed
$\eta_Y;G(s);\rho_X:Y\to X$ satisfies
$(\eta_Y;G(s);\rho_X);p=\mathrm{id}_Y$.
Naturality of $\rho$, functoriality and the actual retraction equation earn the
primitive; no fullness, expected lift or preservation by $G$ is assumed.

Source: derived here. -/
lemma section_descend_of_functor_retract {X Y : C} (p : X ⟶ Y)
    (s : F.obj Y ⟶ F.obj X) (hs : s ≫ F.map p = 𝟙 (F.obj Y)) :
    (η.app Y ≫ G.map s ≫ ρ.app X) ≫ p = 𝟙 Y := by
  have hρ : G.map (F.map p) ≫ ρ.app Y = ρ.app X ≫ p := ρ.naturality p
  have hw : η.app Y ≫ ρ.app Y = 𝟙 Y := by
    have h := congrArg (fun t : 𝟭 C ⟶ 𝟭 C => t.app Y) w
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  calc
    (η.app Y ≫ G.map s ≫ ρ.app X) ≫ p =
        η.app Y ≫ G.map s ≫ (ρ.app X ≫ p) := by simp only [Category.assoc]
    _ = η.app Y ≫ G.map s ≫ (G.map (F.map p) ≫ ρ.app Y) := by rw [← hρ]
    _ = η.app Y ≫ G.map (s ≫ F.map p) ≫ ρ.app Y := by
      rw [← Category.assoc (G.map s), ← Functor.map_comp]
    _ = 𝟙 Y := by rw [hs, Functor.map_id, Category.id_comp, hw]

include w in
/-- **An actual natural functor retraction reflects existence of original sections.**
Fix abelian $C,D$ with four independent category worlds, functors $F:C\to D$,
$G:D\to C$, and actual $\eta:\mathrm{Id}_C\to FG$, $\rho:FG\to\mathrm{Id}_C$
with $\eta;\rho=\mathrm{id}$. For any original $p:X\to Y$,
$\exists s:Y\to X,\ s;p=\mathrm{id}_Y$ if and only if
$\exists t:F(Y)\to F(X),\ t;F(p)=\mathrm{id}_{F(Y)}$.
The forward section is $F(s)$; the reverse section is the explicitly proved
$\eta_Y;G(t);\rho_X$. No functor fullness or output isomorphism is an input.

Source: derived here. -/
lemma exists_section_iff_map_of_functor_retract {X Y : C} (p : X ⟶ Y) :
    (∃ s : Y ⟶ X, s ≫ p = 𝟙 Y) ↔
      ∃ t : F.obj Y ⟶ F.obj X, t ≫ F.map p = 𝟙 (F.obj Y) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨F.map s, ?_⟩
    rw [← Functor.map_comp, hs, Functor.map_id]
  · rintro ⟨t, ht⟩
    exact ⟨η.app Y ≫ G.map t ≫ ρ.app X,
      section_descend_of_functor_retract F G η ρ w p t ht⟩

variable [HasExt.{wC} C] [HasExt.{wD} D] [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

include w in
/-- **An exact coefficient with an actual natural functor retraction reflects its native
extension class.**
Fix abelian $C,D$ with independent category worlds and native
$\mathrm{HasExt}^{w_C}(C)$, $\mathrm{HasExt}^{w_D}(D)$, an exact additive
$F:C\to D$, arbitrary $G:D\to C$, and actual natural retraction maps
$\eta:\mathrm{Id}_C\to FG$, $\rho:FG\to\mathrm{Id}_C$ with $\eta;\rho=\mathrm{id}$.
For an original short exact $S=(X_1\to X_2\to X_3)$ with actual witness $h_S$,
$\operatorname{Ext}(F)([S])=0\iff[S]=0$.
The native mapped-class characteristic and section criterion give a mapped section;
the proved actual retraction descends it. Neither $F$-fullness, mapped projectivity,
exactness of $G$ nor an expected Ext comparison is assumed.

Source: derived here. -/
lemma extClass_map_zero_iff_of_functor_retract {S : ShortComplex C} (hS : S.ShortExact) :
    (hS.extClass.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj S.X₁) 1) = 0 ↔
      hS.extClass = (0 : Ext.{wC} S.X₃ S.X₁ 1) := by
  rw [Ext.mapExactFunctor_extClass]
  rw [extClass_eq_zero_iff_exists_section (hS.map_of_exact F),
    extClass_eq_zero_iff_exists_section hS]
  exact (exists_section_iff_map_of_functor_retract F G η ρ w S.g).symm

end CategoryTheory.ShortComplex.ShortExact
