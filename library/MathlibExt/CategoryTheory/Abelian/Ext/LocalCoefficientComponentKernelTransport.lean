/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCoefficientKernelSubgroup

/-!
# A retraction of one coefficient component transports actual kernel primitives

An actual coefficient transformation needs a retraction only at the fixed target
object to transport original target lifts. This local formula gives inclusion of
the intrinsic Hom lift subgroups without projectivity. An original projective
presentation then gives inclusion of the two native degree-one Ext kernels.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

/-- **The actual identity coefficient and identity target return retain the original lift.**
Fix independent categories $C,D$, arbitrary $F:C\to D$, original $P,Y$ and
actual $u:FP\to FY$. The identity coefficient formula satisfies
$\mathrm{id}_{FP};u;\mathrm{id}_{FY}=u$.
Native identity composition gives the original equality with no splitting or
exactness hypothesis.

Source: derived here. -/
lemma local_coefficient_lift_identity
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (F : C ⥤ D) {P Y : C} (u : F.obj P ⟶ F.obj Y) :
    (𝟙 F).app P ≫ u ≫ 𝟙 (F.obj Y) = u := by
  change 𝟙 (F.obj P) ≫ u ≫ 𝟙 (F.obj Y) = u
  simp only [Category.id_comp, Category.comp_id]

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
  (F G : C ⥤ D) (τ : G ⟶ F)

/-- **A retraction at the fixed coefficient target transports an actual original target lift.**
Fix independent categories $C,D$ of worlds $u_C,v_C,u_D,v_D$, arbitrary
$F,G:C\to D$ and actual natural $\tau:G\to F$.
For original $Y:C$, let actual $r:FY\to GY$ satisfy
$\tau_Y;r=\mathrm{id}_{GY}$. If original $i:K\to P$, $f:K\to Y$ and actual
$u:FP\to FY$ satisfy $F(i);u=F(f)$, then
$G(i);(\tau_P;u;r)=G(f)$.
The two original naturality squares and the single target retraction equation
prove the formula. A global natural retraction or exactness is unnecessary.

Source: derived here. -/
lemma coefficient_target_lift_of_split_target_component {K P Y : C}
    (r : F.obj Y ⟶ G.obj Y) (hr : τ.app Y ≫ r = 𝟙 (G.obj Y))
    (i : K ⟶ P) (f : K ⟶ Y) (u : F.obj P ⟶ F.obj Y)
    (hu : F.map i ≫ u = F.map f) :
    G.map i ≫ (τ.app P ≫ u ≫ r) = G.map f := by
  have hi : G.map i ≫ τ.app P = τ.app K ≫ F.map i := τ.naturality i
  have hf : G.map f ≫ τ.app Y = τ.app K ≫ F.map f := τ.naturality f
  calc
    G.map i ≫ (τ.app P ≫ u ≫ r) = (G.map i ≫ τ.app P) ≫ u ≫ r := by
      simp only [Category.assoc]
    _ = τ.app K ≫ (F.map i ≫ u) ≫ r := by simp only [hi, Category.assoc]
    _ = τ.app K ≫ F.map f ≫ r := by rw [hu]
    _ = (G.map f ≫ τ.app Y) ≫ r := by simp only [hf, Category.assoc]
    _ = G.map f := by rw [Category.assoc, hr, Category.comp_id]

/-- **The explicit local coefficient lift commutes with an actual compatible target map.**
Fix independent categories $C,D$ of worlds $u_C,v_C,u_D,v_D$, arbitrary
$F,G:C\to D$ and actual $\tau:G\to F$.
For original $a:Y\to Z$, let actual $r_Y:FY\to GY$ and $r_Z:FZ\to GZ$ satisfy
$F(a);r_Z=r_Y;G(a)$. For every actual $u:FP\to FY$, the two explicit original
coefficient lifts satisfy
$\tau_P;u;r_Y;G(a)=\tau_P;(u;F(a));r_Z$.
The actual compatibility square and associativity prove the formula; neither a
global natural family nor retraction or exactness hypotheses are needed here.

Source: derived here. -/
lemma local_coefficient_lift_postcomp_compatible {P Y Z : C}
    (a : Y ⟶ Z) (rY : F.obj Y ⟶ G.obj Y) (rZ : F.obj Z ⟶ G.obj Z)
    (hr : F.map a ≫ rZ = rY ≫ G.map a) (u : F.obj P ⟶ F.obj Y) :
    (τ.app P ≫ u ≫ rY) ≫ G.map a = τ.app P ≫ (u ≫ F.map a) ≫ rZ := by
  calc
    (τ.app P ≫ u ≫ rY) ≫ G.map a = τ.app P ≫ u ≫ (rY ≫ G.map a) := by
      simp only [Category.assoc]
    _ = τ.app P ≫ u ≫ (F.map a ≫ rZ) := by rw [← hr]
    _ = τ.app P ≫ (u ≫ F.map a) ≫ rZ := by simp only [Category.assoc]

/-- **Two actual coefficient-component returns compose in the original lift formula.**
Fix independent categories $C,D$ of worlds $u_C,v_C,u_D,v_D$, arbitrary
$F,G,H:C\to D$ and actual natural maps $\tau:G\to F$, $\sigma:H\to G$.
For fixed original $Y$ and actual $r:FY\to GY$, $s:GY\to HY$, the composite
component of $\sigma;\tau$ followed by $r;s$ is the identity whenever both
individual component-return equations hold.
For every actual $u:FP\to FY$, the resulting two-step lift satisfies
$\sigma_P;(\tau_P;u;r);s=(\sigma;\tau)_P;u;(r;s)$.
Associativity proves both formulas; no global return transformations are required.

Source: derived here. -/
lemma local_coefficient_component_return_comp (H : C ⥤ D) (σ : H ⟶ G) {Y : C}
    (r : F.obj Y ⟶ G.obj Y) (hr : τ.app Y ≫ r = 𝟙 (G.obj Y))
    (s : G.obj Y ⟶ H.obj Y) (hs : σ.app Y ≫ s = 𝟙 (H.obj Y)) :
    (σ ≫ τ).app Y ≫ (r ≫ s) = 𝟙 (H.obj Y) := by
  change (σ.app Y ≫ τ.app Y) ≫ (r ≫ s) = _
  simp only [Category.assoc, hr, Category.comp_id, hs]

/-- **A local coefficient-component return transports along an actual original target retract.**
Fix independent $C,D$, arbitrary $F,G:C\to D$, actual $\tau:G\to F$, original
$a:Y\to Z$, $b:Z\to Y$ with $a;b=\mathrm{id}_Y$, and actual $r_Z:FZ\to GZ$
with $\tau_Z;r_Z=\mathrm{id}_{GZ}$.
The explicit map $r_Y=F(a);r_Z;G(b)$ retracts the original component $\tau_Y$.
Native naturality at $a$, the actual target return equation and the native
functor composition/id laws prove the formula; no global return is required.

Source: derived here. -/
lemma local_coefficient_return_descend_along_target_retract {Y Z : C}
    (a : Y ⟶ Z) (b : Z ⟶ Y) (hab : a ≫ b = 𝟙 Y)
    (rZ : F.obj Z ⟶ G.obj Z) (hr : τ.app Z ≫ rZ = 𝟙 (G.obj Z)) :
    τ.app Y ≫ (F.map a ≫ rZ ≫ G.map b) = 𝟙 (G.obj Y) := by
  calc
    τ.app Y ≫ (F.map a ≫ rZ ≫ G.map b) =
        (τ.app Y ≫ F.map a) ≫ rZ ≫ G.map b := by simp only [Category.assoc]
    _ = (G.map a ≫ τ.app Z) ≫ rZ ≫ G.map b := by rw [← τ.naturality a]
    _ = G.map a ≫ G.map b := by simp only [Category.assoc, hr, Category.comp_id]
    _ = 𝟙 (G.obj Y) := by rw [← G.map_comp, hab, G.map_id]

/-- **The explicit original coefficient lift has the same ordered two-step composition.**
Fix independent $C,D$, arbitrary $F,G,H:C\to D$, actual $\tau:G\to F$,
$\sigma:H\to G$, original $P,Y$, and actual $u:FP\to FY$, $r:FY\to GY$,
$s:GY\to HY$.
The original map satisfies
$\sigma_P;(\tau_P;u;r);s=(\sigma;\tau)_P;u;(r;s)$.
This is the typed ordered lift formula, without any retraction, exactness or
invertibility hypothesis.

Source: derived here. -/
lemma local_coefficient_lift_comp (H : C ⥤ D) (σ : H ⟶ G) {P Y : C}
    (u : F.obj P ⟶ F.obj Y) (r : F.obj Y ⟶ G.obj Y) (s : G.obj Y ⟶ H.obj Y) :
    (σ.app P ≫ (τ.app P ≫ u ≫ r)) ≫ s = (σ ≫ τ).app P ≫ u ≫ (r ≫ s) := by
  change (σ.app P ≫ (τ.app P ≫ u ≫ r)) ≫ s =
    (σ.app P ≫ τ.app P) ≫ u ≫ (r ≫ s)
  simp only [Category.assoc]

/-- **The explicit local coefficient lift commutes with an original source morphism.**
Fix independent categories $C,D$ of worlds $u_C,v_C,u_D,v_D$, arbitrary
$F,G:C\to D$ and actual $\tau:G\to F$.
For original $b:Q\to P$, fixed target $Y$, actual $u:FP\to FY$ and
$r:FY\to GY$, the original maps satisfy
$G(b);(\tau_P;u;r)=\tau_Q;(F(b);u);r$.
The actual naturality square of $\tau$ at $b$ and associativity give the formula,
without any retraction, fullness or exactness assumption.

Source: derived here. -/
lemma local_coefficient_lift_precomp {P Q Y : C} (b : Q ⟶ P)
    (u : F.obj P ⟶ F.obj Y) (r : F.obj Y ⟶ G.obj Y) :
    G.map b ≫ (τ.app P ≫ u ≫ r) = τ.app Q ≫ (F.map b ≫ u) ≫ r := by
  calc
    G.map b ≫ (τ.app P ≫ u ≫ r) = (G.map b ≫ τ.app P) ≫ u ≫ r := by
      simp only [Category.assoc]
    _ = (τ.app Q ≫ F.map b) ≫ u ≫ r := by rw [τ.naturality b]
    _ = τ.app Q ≫ (F.map b ≫ u) ≫ r := by simp only [Category.assoc]

/-- **Original source and compatible target maps give the actual local coefficient rectangle.**
Fix independent $C,D$, arbitrary $F,G:C\to D$, actual $\tau:G\to F$, original
$b:Q\to P$, $a:Y\to Z$, and actual $u:FP\to FY$.
Let actual $r_Y:FY\to GY$, $r_Z:FZ\to GZ$ satisfy
$F(a);r_Z=r_Y;G(a)$. The original rectangle satisfies
$G(b);(\tau_P;u;r_Y);G(a)=\tau_Q;(F(b);u;F(a));r_Z$.
The two proved original naturality equations and associativity give this same
map in both orders. No desired rectangle is an input premise.

Source: derived here. -/
lemma local_coefficient_lift_source_target_rectangle {P Q Y Z : C}
    (b : Q ⟶ P) (a : Y ⟶ Z) (u : F.obj P ⟶ F.obj Y)
    (rY : F.obj Y ⟶ G.obj Y) (rZ : F.obj Z ⟶ G.obj Z)
    (hr : F.map a ≫ rZ = rY ≫ G.map a) :
    (G.map b ≫ (τ.app P ≫ u ≫ rY)) ≫ G.map a =
      τ.app Q ≫ (F.map b ≫ u ≫ F.map a) ≫ rZ := by
  rw [local_coefficient_lift_precomp]
  exact local_coefficient_lift_postcomp_compatible F G τ a rY rZ hr (F.map b ≫ u)

variable [Abelian C] [HasExt.{wC} C] [Abelian D] [HasExt.{wD} D]
  [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **The explicit local coefficient lift preserves addition of actual target maps.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F,G:C\to D$, actual $\tau:G\to F$, original $P,Y$ and actual $r:FY\to GY$.
For actual $u,v:FP\to FY$ the original formula satisfies
$\tau_P;(u+v);r=(\tau_P;u;r)+(\tau_P;v;r)$.
Native preadditive composition gives the equality; no return, lift or
invertibility hypothesis is needed for this additive law.

Source: derived here. -/
lemma local_coefficient_lift_add {P Y : C}
    (r : F.obj Y ⟶ G.obj Y) (u v : F.obj P ⟶ F.obj Y) :
    τ.app P ≫ (u + v) ≫ r = (τ.app P ≫ u ≫ r) + (τ.app P ≫ v ≫ r) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]

/-- **The explicit local coefficient lift sends the actual zero target map to zero.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F,G:C\to D$, actual $\tau:G\to F$, original $P,Y$ and actual $r:FY\to GY$.
The original formula satisfies $\tau_P;0;r=0$ as a map $GP\to GY$.
Native zero-composition laws prove the equation without any splitting hypothesis.

Source: derived here. -/
lemma local_coefficient_lift_zero {P Y : C} (r : F.obj Y ⟶ G.obj Y) :
    τ.app P ≫ (0 : F.obj P ⟶ F.obj Y) ≫ r = 0 := by
  rw [zero_comp, comp_zero]

/-- **The explicit local coefficient lift preserves every original integer scalar.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F,G:C\to D$, actual $\tau:G\to F$, original $P,Y$ and actual $r:FY\to GY$.
For every $n\in\mathbb Z$ and actual $u:FP\to FY$,
$\tau_P;(n\cdot u);r=n\cdot(\tau_P;u;r)$.
Native integer linearity of both Hom compositions gives the original equality;
no additional ring-linear coefficient structure or retraction premise is used.

Source: derived here. -/
lemma local_coefficient_lift_zsmul {P Y : C}
    (r : F.obj Y ⟶ G.obj Y) (u : F.obj P ⟶ F.obj Y) (n : ℤ) :
    τ.app P ≫ (n • u) ≫ r = n • (τ.app P ≫ u ≫ r) := by
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]

/-- **A split coefficient component gives inclusion of the original Hom lift subgroups.**
Fix abelian $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with categories of
worlds $v_C,v_D$ and native $\mathrm{HasExt}^{w_C},\mathrm{HasExt}^{w_D}$.
Let $F,G:C\to D$ be exact additive, $\tau:G\to F$ actual, and
$S=(K\to^iP\to X)$ original short exact with witness $h_S$.
For fixed original $Y$ and actual $r:FY\to GY$ with
$\tau_Y;r=\mathrm{id}_{GY}$, the intrinsic subgroups satisfy $L_F\le L_G$,
where $L_H=\{f:K\to Y\mid\exists u:HP\to HY,\ H(i);u=H(f)\}$.
An actual $F$-lift transports by $\tau_P;u;r$. No original or mapped
projectivity, fullness or global natural retraction is assumed.

Source: derived here. -/
lemma coefficientBoundaryLiftSubgroup_le_of_split_target_component
    {S : ShortComplex C} (hS : S.ShortExact) {Y : C}
    (r : F.obj Y ⟶ G.obj Y) (hr : τ.app Y ≫ r = 𝟙 (G.obj Y)) :
    coefficientBoundaryLiftSubgroup hS Y F ≤ coefficientBoundaryLiftSubgroup hS Y G := by
  intro f hf
  obtain ⟨u, hu⟩ := (mem_coefficientBoundaryLiftSubgroup_iff hS Y F f).1 hf
  exact (mem_coefficientBoundaryLiftSubgroup_iff hS Y G f).2
    ⟨τ.app S.X₂ ≫ u ≫ r,
      coefficient_target_lift_of_split_target_component F G τ r hr S.f f u hu⟩

/-- **A split coefficient component gives inclusion of the native projective-model Ext kernels.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F,G:C\to D$, actual $\tau:G\to F$, and an original short exact
$S=(K\to P\to X)$ with native projective original $P$.
For fixed original $Y$ and actual $r:FY\to GY$ satisfying
$\tau_Y;r=\mathrm{id}_{GY}$, one has
$\ker(\operatorname{Ext}^{1}(F)_{X,Y})\le
\ker(\operatorname{Ext}^{1}(G)_{X,Y})$ in $\operatorname{Ext}^{1}_C(X,Y)$.
The original projective model earns an actual representative and an $F$-lift;
the local component formula supplies its $G$-lift. The native kernel criterion
then gives the claimed inclusion without mapped projectivity or fullness.

Source: derived here. -/
lemma coefficientExtKernel_le_of_split_target_component
    {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂] {Y : C}
    (r : F.obj Y ⟶ G.obj Y) (hr : τ.app Y ≫ r = 𝟙 (G.obj Y)) :
    (F.mapExtAddHom S.X₃ Y 1 :
      Ext.{wC} S.X₃ Y 1 →+ Ext.{wD} (F.obj S.X₃) (F.obj Y) 1).ker ≤
        (G.mapExtAddHom S.X₃ Y 1 :
          Ext.{wC} S.X₃ Y 1 →+ Ext.{wD} (G.obj S.X₃) (G.obj Y) 1).ker := by
  intro e he
  change (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 at he
  obtain ⟨f, hf, u, hu⟩ :=
    (coefficient_kernel_iff_projective_model_target_lift hS F e).1 he
  change (e.mapExactFunctor G : Ext.{wD} (G.obj S.X₃) (G.obj Y) 1) = 0
  exact (coefficient_kernel_iff_projective_model_target_lift hS G e).2
    ⟨f, hf, τ.app S.X₂ ≫ u ≫ r,
      coefficient_target_lift_of_split_target_component F G τ r hr S.f f u hu⟩

/-- **An actual class lost by one coefficient but retained by the other obstructs every local
return.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F,G:C\to D$, actual $\tau:G\to F$, original short exact $S=(K\to P\to X)$
with native projective original $P$, fixed original $Y$, and actual
$e\in\operatorname{Ext}^{1}_C(X,Y)$.
If $F_*e=0$ and $G_*e\ne0$, no $r:FY\to GY$ satisfies
$\tau_Y;r=\mathrm{id}_{GY}$. Such a return would apply the proved original
kernel inclusion and kill $G_*e$.
The two coefficient images are actual data; no expected component nonsplitting
or global return obstruction is assumed.

Source: derived here. -/
lemma coefficient_component_no_return_of_distinct_class_images
    {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂] {Y : C}
    (e : Ext.{wC} S.X₃ Y 1)
    (hF : (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0)
    (hG : (e.mapExactFunctor G : Ext.{wD} (G.obj S.X₃) (G.obj Y) 1) ≠ 0) :
    ¬ ∃ r : F.obj Y ⟶ G.obj Y, τ.app Y ≫ r = 𝟙 (G.obj Y) := by
  rintro ⟨r, hr⟩
  apply hG
  have hmem : e ∈ (F.mapExtAddHom S.X₃ Y 1 :
      Ext.{wC} S.X₃ Y 1 →+ Ext.{wD} (F.obj S.X₃) (F.obj Y) 1).ker := hF
  exact coefficientExtKernel_le_of_split_target_component F G τ hS r hr hmem

end CategoryTheory.ShortComplex.ShortExact
