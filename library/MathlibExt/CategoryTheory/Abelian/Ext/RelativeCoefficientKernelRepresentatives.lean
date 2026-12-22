/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NativeBoundaryModelRepresentatives
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientTargetLiftCriterion

/-!
# Actual representatives of the kernel of a native coefficient Ext map

An original projective presentation represents every class in the kernel of
an exact coefficient Ext map by an actual original coefficient map and an
actual target lift. An original injective copresentation supplies a second
representative and a second actual target lift. Mapped projectivity and
injectivity are not needed for these native degree-zero exactness steps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {S : ShortComplex C} (hS : S.ShortExact)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An original projective model represents every actual coefficient-kernel class with a
target lift.**
Fix abelian $C,D$ with independent category and native Ext worlds, actual
short exact $S=(K\to^iP\to^pX)$ with original native projective $P$, arbitrary
original $Y$, and exact additive $F:C\to D$.
For $e\in\operatorname{Ext}^1(X,Y)$,
$\operatorname{Ext}(F)(e)=0$ if and only if there is an actual $f:K\to Y$
with $[S];\operatorname{mk}_0(f)=e$ and an actual target map
$u:F(P)\to F(Y)$ satisfying $F(i);u=F(f)$.
Native vanishing from the original projective middle and Ext exactness earn
the representative; the native target-lift criterion earns $u$. No expected
representative, coefficient fullness or mapped projectivity is assumed.

Source: derived here. -/
lemma coefficient_kernel_iff_projective_model_target_lift [Projective S.X₂]
    {Y : C} (e : Ext.{wC} S.X₃ Y 1) :
    (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 ↔
      ∃ f : S.X₁ ⟶ Y, hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = e ∧
        ∃ u : F.obj S.X₂ ⟶ F.obj Y, F.map S.f ≫ u = F.map f := by
  constructor
  · intro he
    have hp : (Ext.mk₀ S.g).comp e (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS Y e hp (add_zero 1)
    obtain ⟨f, hf⟩ := (Ext.mk₀_bijective S.X₁ Y).2 a
    rw [← hf] at ha
    have hb : ((hS.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor F :
        Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 := by rw [ha]; exact he
    exact ⟨f, ha, (extClass_coefficient_map_zero_iff_target_lift hS f F).1 hb⟩
  · rintro ⟨f, hf, u, hu⟩
    rw [← hf]
    exact (extClass_coefficient_map_zero_iff_target_lift hS f F).2 ⟨u, hu⟩

/-- **A coefficient-kernel class has earned projective and injective representatives and both
target lifts.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive
$F:C\to D$, original short exact $S=(K\to^iP\to X)$ with native projective
$P$, and original short exact $T=(Y\to I\to^qQ)$ with native injective $I$.
For actual $e\in\operatorname{Ext}^1(X,Y)$ with $\operatorname{Ext}(F)(e)=0$,
there exist actual $f:K\to Y$, $g:X\to Q$, $u:F(P)\to F(Y)$ and
$v:F(X)\to F(I)$ such that
$[S];\operatorname{mk}_0(f)=e=\operatorname{mk}_0(g);[T]$,
$F(i);u=F(f)$ and $v;F(q)=F(g)$.
Original native projective/injective vanishing earns the representatives;
native mapped short-exact Ext exactness earns the target lifts. Neither
projectivity of $F(P)$, injectivity of $F(I)$ nor expected model agreement is assumed.

Source: derived here. -/
lemma exists_coefficient_kernel_two_model_representatives [Projective S.X₂]
    {T : ShortComplex C} (hT : T.ShortExact) [Injective T.X₂]
    (e : Ext.{wC} S.X₃ T.X₁ 1)
    (he : (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) 1) = 0) :
    ∃ f : S.X₁ ⟶ T.X₁, ∃ g : S.X₃ ⟶ T.X₃,
      hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = e ∧
      (Ext.mk₀ g).comp hT.extClass (zero_add 1) = e ∧
      (∃ u : F.obj S.X₂ ⟶ F.obj T.X₁, F.map S.f ≫ u = F.map f) ∧
      (∃ v : F.obj S.X₃ ⟶ F.obj T.X₂, v ≫ F.map T.g = F.map g) := by
  obtain ⟨f, g, hf, hg, _, hmap⟩ :=
    exists_native_boundary_model_representatives_with_coefficient hS hT F e
  have hbf : ((hS.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor F :
      Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) 1) = 0 := by rw [hf]; exact he
  obtain ⟨u, hu⟩ := (extClass_coefficient_map_zero_iff_target_lift hS f F).1 hbf
  have hbg : (Ext.mk₀ (F.map g)).comp (hT.map_of_exact F).extClass (zero_add 1) = 0 :=
    hmap.symm.trans he
  obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₃ (F.obj S.X₃) (hT.map_of_exact F)
    (Ext.mk₀ (F.map g)) (zero_add 1) hbg
  obtain ⟨v, hv⟩ := (Ext.mk₀_bijective (F.obj S.X₃) (F.obj T.X₂)).2 a
  rw [← hv, Ext.mk₀_comp_mk₀] at ha
  exact ⟨f, g, hf, hg, ⟨u, hu⟩,
    ⟨v, (Ext.mk₀_bijective (F.obj S.X₃) (F.obj T.X₃)).1 ha⟩⟩

end CategoryTheory.ShortComplex.ShortExact
