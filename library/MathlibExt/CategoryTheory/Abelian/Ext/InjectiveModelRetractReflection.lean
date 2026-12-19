/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NativeBoundaryModelRepresentatives

/-!
# Actual target-prelift descent and injective-model class reflection under functor retractions

An original injective copresentation earns a degree-zero representative of every
native degree-one class. A vanishing exact coefficient image earns a target
prelift. An actual natural functor retraction descends that prelift, and the
native original boundary class then vanishes. No mapped injectivity is assumed.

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
/-- **An actual natural functor retraction descends a target prelift of an original map.**
Fix abelian $C,D$ with four independent category worlds, arbitrary functors
$F:C\to D$, $G:D\to C$, and actual natural maps
$\eta:\mathrm{Id}_C\to FG$, $\rho:FG\to\mathrm{Id}_C$ with $\eta;\rho=\mathrm{id}$.
For original $p:I\to Q$, $g:X\to Q$ and actual $v:F(X)\to F(I)$ with
$v;F(p)=F(g)$, the original map $v_0=\eta_X;G(v);\rho_I$ satisfies $v_0;p=g$.
Original naturality, functor composition and the actual retraction equation
prove the formula. No exactness, fullness, desired prelift or mapped injectivity
is assumed.

Source: derived here. -/
lemma target_prelift_descend_of_functor_retract {X I Q : C} (p : I ⟶ Q) (g : X ⟶ Q)
    (v : F.obj X ⟶ F.obj I) (hv : v ≫ F.map p = F.map g) :
    (η.app X ≫ G.map v ≫ ρ.app I) ≫ p = g := by
  have hρ : G.map (F.map p) ≫ ρ.app Q = ρ.app I ≫ p := ρ.naturality p
  have hη : g ≫ η.app Q = η.app X ≫ G.map (F.map g) := η.naturality g
  have hw : η.app Q ≫ ρ.app Q = 𝟙 Q := by
    have h := congrArg (fun t : 𝟭 C ⟶ 𝟭 C => t.app Q) w
    simpa only [NatTrans.comp_app, NatTrans.id_app] using h
  calc
    (η.app X ≫ G.map v ≫ ρ.app I) ≫ p =
        η.app X ≫ G.map v ≫ (ρ.app I ≫ p) := by simp only [Category.assoc]
    _ = η.app X ≫ G.map v ≫ (G.map (F.map p) ≫ ρ.app Q) := by rw [← hρ]
    _ = η.app X ≫ G.map (v ≫ F.map p) ≫ ρ.app Q := by
      simp only [Functor.map_comp, Category.assoc]
    _ = η.app X ≫ G.map (F.map g) ≫ ρ.app Q := by rw [hv]
    _ = (g ≫ η.app Q) ≫ ρ.app Q := by simp only [Category.assoc, hη]
    _ = g := by rw [Category.assoc, hw, Category.comp_id]

variable [HasExt.{wC} C] [HasExt.{wD} D] [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

include w in
/-- **An exact coefficient with an actual functor retraction reflects every injective-model class.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, arbitrary $G:D\to C$, and actual
$\eta:\mathrm{Id}_C\to FG$, $\rho:FG\to\mathrm{Id}_C$ with $\eta;\rho=\mathrm{id}$.
For original short exact $T=(Y\to I\to^pQ)$ with native injective $I$,
arbitrary original $X$ and $e\in\operatorname{Ext}^1(X,Y)$,
$\operatorname{Ext}(F)(e)=0$ if and only if $e=0$.
Original native injective vanishing earns $g:X\to Q$ with
$\operatorname{mk}_0(g);[T]=e$. Native mapped Ext exactness earns
$v:F(X)\to F(I)$ with $v;F(p)=F(g)$, which the actual retraction descends.
The original target projection kills its Yoneda contribution. No $F$-fullness,
injectivity of $F(I)$, exactness of $G$ or expected comparison isomorphism is assumed.

Source: derived here. -/
lemma injective_model_coefficient_zero_iff_of_functor_retract
    {T : ShortComplex C} (hT : T.ShortExact) [Injective T.X₂]
    {X : C} (e : Ext.{wC} X T.X₁ 1) :
    (e.mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj T.X₁) 1) = 0 ↔ e = 0 := by
  constructor
  · intro he
    have hi : e.comp (Ext.mk₀ T.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
    obtain ⟨a, ha⟩ := Ext.covariant_sequence_exact₁ X hT e hi (zero_add 1)
    obtain ⟨g, hg⟩ := (Ext.mk₀_bijective X T.X₃).2 a
    rw [← hg] at ha
    have hb : (Ext.mk₀ (F.map g)).comp (hT.map_of_exact F).extClass (zero_add 1) = 0 := by
      have hmap := congrArg (fun b : Ext.{wC} X T.X₁ 1 => b.mapExactFunctor F) ha
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
        Ext.mapExactFunctor_extClass] at hmap
      exact hmap.trans he
    obtain ⟨b, hpre⟩ := Ext.covariant_sequence_exact₃ (F.obj X) (hT.map_of_exact F)
      (Ext.mk₀ (F.map g)) (zero_add 1) hb
    obtain ⟨v, hv⟩ := (Ext.mk₀_bijective (F.obj X) (F.obj T.X₂)).2 b
    rw [← hv, Ext.mk₀_comp_mk₀] at hpre
    have hvg : v ≫ F.map T.g = F.map g :=
      (Ext.mk₀_bijective (F.obj X) (F.obj T.X₃)).1 hpre
    let v₀ := η.app X ≫ G.map v ≫ ρ.app T.X₂
    have hv₀ : v₀ ≫ T.g = g := target_prelift_descend_of_functor_retract F G η ρ w T.g g v hvg
    have hz := congrArg (fun b : Ext T.X₂ T.X₁ 1 =>
      (Ext.mk₀ v₀).comp b (zero_add 1)) hT.comp_extClass
    have hz' : (Ext.mk₀ g).comp hT.extClass (zero_add 1) = 0 := by
      simpa only [Ext.mk₀_comp_mk₀_assoc, hv₀, Ext.comp_zero] using hz
    exact ha.symm.trans hz'
  · intro he
    rw [he, Ext.mapExactFunctor_zero]

end CategoryTheory.ShortComplex.ShortExact
