/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCoefficientKernelSubgroup

/-!
# Actual coefficient-functor retractions transport target lifts and kernel classes

A natural retraction from one coefficient functor through another descends
actual target lifts using its object components. The original projective model
then gives a genuine inclusion of native coefficient Ext kernels. No arbitrary
coefficient transformation is incorrectly treated as preserving kernel classes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G) (s : G ⟶ F) (w : s ≫ τ = 𝟙 G)

include w in
/-- **An actual natural coefficient retraction descends an original target lift.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive
$F,G:C\to D$, actual $\tau:F\to G$, $s:G\to F$ with $s;\tau=\mathrm{id}_G$,
and original $i:K\to P$, $f:K\to Y$.
For actual $u:F(P)\to F(Y)$ satisfying $F(i);u=F(f)$, the explicit
$u_G=s_P;u;\tau_Y:G(P)\to G(Y)$ satisfies $G(i);u_G=G(f)$.
Both original naturality squares and the actual retraction equation prove the
formula. No inverse for $\tau$, fullness, expected target lift or mapped model
property is assumed.

Source: derived here. -/
lemma target_lift_descend_of_coefficient_retract {K P Y : C}
    (i : K ⟶ P) (f : K ⟶ Y) (u : F.obj P ⟶ F.obj Y)
    (hu : F.map i ≫ u = F.map f) :
    G.map i ≫ (s.app P ≫ u ≫ τ.app Y) = G.map f := by
  have hs : G.map i ≫ s.app P = s.app K ≫ F.map i := s.naturality i
  have ht : F.map f ≫ τ.app Y = τ.app K ≫ G.map f := τ.naturality f
  have hw : s.app K ≫ τ.app K = 𝟙 (G.obj K) := by
    have h := congrArg (fun a : G ⟶ G => a.app K) w
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  calc
    G.map i ≫ (s.app P ≫ u ≫ τ.app Y) =
        (G.map i ≫ s.app P) ≫ u ≫ τ.app Y := by simp only [Category.assoc]
    _ = s.app K ≫ (F.map i ≫ u) ≫ τ.app Y := by simp only [hs, Category.assoc]
    _ = s.app K ≫ F.map f ≫ τ.app Y := by rw [hu]
    _ = (s.app K ≫ τ.app K) ≫ G.map f := by simp only [ht, Category.assoc]
    _ = G.map f := by rw [hw, Category.id_comp]

include w in
/-- **An actual coefficient retraction preserves the original lift subgroup.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive
$F,G:C\to D$, actual $\tau:F\to G$, $s:G\to F$ with $s;\tau=\mathrm{id}_G$,
original short exact $S=(K\to P\to X)$ and original $Y$.
For $B(f)=[S];\operatorname{mk}_0(f)$,
$L_F=\ker(E_F\circ B)$ is a subgroup of $L_G=\ker(E_G\circ B)$.
An actual $F$-target lift is sent to $s_P;u;\tau_Y$, whose inclusion equation
was proved from the original naturality squares. No desired subgroup inclusion,
invertibility of $\tau$, fullness or mapped projectivity is a premise.

Source: derived here. -/
lemma coefficientBoundaryLiftSubgroup_le_of_natural_retract
    {S : ShortComplex C} (hS : S.ShortExact) (Y : C) :
    coefficientBoundaryLiftSubgroup hS Y F ≤ coefficientBoundaryLiftSubgroup hS Y G := by
  intro f hf
  obtain ⟨u, hu⟩ := (mem_coefficientBoundaryLiftSubgroup_iff hS Y F f).1 hf
  exact (mem_coefficientBoundaryLiftSubgroup_iff hS Y G f).2
    ⟨s.app S.X₂ ≫ u ≫ τ.app Y,
      target_lift_descend_of_coefficient_retract F G τ s w S.f f u hu⟩

include w in
/-- **An actual coefficient retraction earns inclusion of native projective-model Ext kernels.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F,G:C\to D$, actual natural $\tau:F\to G$, $s:G\to F$ with $s;\tau=\mathrm{id}_G$,
original short exact $S=(K\to P\to X)$ with native projective original $P$, and
original $Y:C$.
For $e\in\operatorname{Ext}^1(X,Y)$, $E_F(e)=0$ implies $E_G(e)=0$.
The original projective model earns $f:K\to Y$ with $B(f)=e$ and an actual
$F$-target lift. Its proved retraction formula gives a $G$-target lift, and the
native target-lift criterion kills $E_G(e)$. No mapped projectivity, fullness,
expected Ext-kernel inclusion or inverse for $\tau$ is assumed.

Source: derived here. -/
lemma projective_model_coefficient_kernel_le_of_natural_retract
    {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂] (Y : C) :
    (F.mapExtAddHom S.X₃ Y 1).ker ≤ (G.mapExtAddHom S.X₃ Y 1).ker := by
  intro e he
  obtain ⟨f, hf, u, hu⟩ := (coefficient_kernel_iff_projective_model_target_lift hS F e).1 he
  have hG : ((hS.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor G :
      Ext.{wD} (G.obj S.X₃) (G.obj Y) 1) = 0 :=
    (extClass_coefficient_map_zero_iff_target_lift hS f G).2
      ⟨s.app S.X₂ ≫ u ≫ τ.app Y,
        target_lift_descend_of_coefficient_retract F G τ s w S.f f u hu⟩
  change (e.mapExactFunctor G : Ext.{wD} (G.obj S.X₃) (G.obj Y) 1) = 0
  rw [← hf]
  exact hG

end CategoryTheory.ShortComplex.ShortExact
