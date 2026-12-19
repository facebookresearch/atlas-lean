/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCoefficientKernelSubgroup

/-!
# Original-target naturality of actual projective coefficient-kernel subgroups

Postcomposition by an actual original coefficient-object morphism preserves the
original target-lift subgroup and the native coefficient Ext kernel. The two
restricted additive maps commute with the earned original Hom boundary. The
native Hom and Ext postcomposition maps are reused, and actual membership
preservation is proved from the original coefficient equations.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {S : ShortComplex C} (hS : S.ShortExact)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An original target map preserves the actual coefficient-lift subgroup.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, actual short exact $S=(K\to^iP\to X)$, and actual original $a:Y\to Z$.
For $L_Y=\ker(E_F\circ B_Y)$ with $B_Y(f)=[S];\operatorname{mk}_0(f)$,
an actual $f\in L_Y$ gives $f;a\in L_Z$.
Its target lift $u:F(P)\to F(Y)$ yields the actual lift $u;F(a)$, since
$F(i);u;F(a)=F(f);F(a)=F(f;a)$.
No original or mapped projectivity, fullness or supplied target lift is required.

Source: derived here. -/
lemma coefficientBoundaryLiftSubgroup_postcomp_mem {Y Z : C} (a : Y ⟶ Z)
    (f : coefficientBoundaryLiftSubgroup hS Y F) :
    (f : S.X₁ ⟶ Y) ≫ a ∈ coefficientBoundaryLiftSubgroup hS Z F := by
  obtain ⟨u, hu⟩ := (mem_coefficientBoundaryLiftSubgroup_iff hS Y F f).1 f.property
  apply (mem_coefficientBoundaryLiftSubgroup_iff hS Z F ((f : S.X₁ ⟶ Y) ≫ a)).2
  refine ⟨u ≫ F.map a, ?_⟩
  rw [← Category.assoc, hu, F.map_comp]

/-- **Native Hom postcomposition restricts to an additive map of actual coefficient-lift
subgroups.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S=(K\to P\to X)$ and actual original $a:Y\to Z$.
For $B_Y(f)=[S];\operatorname{mk}_0(f)$ and $L_Y=\ker(E_F\circ B_Y)$,
the actual additive map $L_Y\to L_Z$ sends $f$ to $f;a$.
It is the restriction of native Hom postcomposition; the proved actual target-lift
membership equation makes the restriction well-defined. No expected subgroup map
or fullness premise is supplied.

Source: derived here. -/
def coefficientLiftSubgroupPostcomp {Y Z : C} (a : Y ⟶ Z) :
    coefficientBoundaryLiftSubgroup hS Y F →+ coefficientBoundaryLiftSubgroup hS Z F where
  toFun f := ⟨(f : S.X₁ ⟶ Y) ≫ a, coefficientBoundaryLiftSubgroup_postcomp_mem hS F a f⟩
  map_zero' := by apply Subtype.ext; exact zero_comp a
  map_add' f g := by
    apply Subtype.ext
    exact Preadditive.add_comp S.X₁ Y Z (f : S.X₁ ⟶ Y) (g : S.X₁ ⟶ Y) a

/-- **Native Ext postcomposition restricts to the actual coefficient Ext kernels.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, actual short exact $S=(K\to P\to X)$ and original $a:Y\to Z$.
For $K_Y=\ker(E_F:\operatorname{Ext}^1(X,Y)\to\operatorname{Ext}^1(FX,FY))$,
the actual additive map $K_Y\to K_Z$ sends $e$ to $e;\operatorname{mk}_0(a)$.
Native exact coefficient composition maps this value to
$E_F(e);\operatorname{mk}_0(Fa)=0$; native Ext postcomposition is additive.
No reflected Ext property, injectivity of $F(Y)$ or expected kernel map is assumed.

Source: derived here. -/
def coefficientExtKernelPostcomp {Y Z : C} (a : Y ⟶ Z) :
    (F.mapExtAddHom S.X₃ Y 1).ker →+ (F.mapExtAddHom S.X₃ Z 1).ker where
  toFun e := ⟨(e : Ext.{wC} S.X₃ Y 1).comp (Ext.mk₀ a) (add_zero 1), by
    change (((e : Ext.{wC} S.X₃ Y 1).comp (Ext.mk₀ a) (add_zero 1)).mapExactFunctor F :
      Ext.{wD} (F.obj S.X₃) (F.obj Z) 1) = 0
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    have he : (e : Ext.{wC} S.X₃ Y 1).mapExactFunctor F = 0 := e.property
    rw [he, Ext.zero_comp]⟩
  map_zero' := by
    apply Subtype.ext
    exact Ext.zero_comp S.X₃ 1 (Ext.mk₀ a) 1 (add_zero 1)
  map_add' e g := by apply Subtype.ext; exact Ext.add_comp _ _ _ _

/-- **The actual restricted Hom boundary commutes with original-target postcomposition.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, actual short exact $S=(K\to P\to X)$ and original $a:Y\to Z$.
Let $B_Y(f)=[S];\operatorname{mk}_0(f)$, $L_Y=\ker(E_F\circ B_Y)$,
$K_Y=\ker E_F$ and $\bar B_Y:L_Y\to K_Y$ be the actual restricted boundary.
Then $\bar B_Y;\operatorname{postcomp}(a)=
\operatorname{postcomp}(a);\bar B_Z$ as additive maps $L_Y\to K_Z$.
The equation is the original native Yoneda associativity and Hom composition
characteristic, with actual subgroup membership already proved.
No expected naturality square, mapped projectivity or fullness is a premise.

Source: derived here. -/
lemma coefficientKernelBoundaryAddHom_postcomp {Y Z : C} (a : Y ⟶ Z) :
    (coefficientExtKernelPostcomp (S := S) F a).comp (coefficientKernelBoundaryAddHom hS Y F) =
      (coefficientKernelBoundaryAddHom hS Z F).comp (coefficientLiftSubgroupPostcomp hS F a) := by
  apply AddMonoidHom.ext
  intro f
  apply Subtype.ext
  change (hS.extClass.comp (Ext.mk₀ (f : S.X₁ ⟶ Y)) (add_zero 1)).comp (Ext.mk₀ a)
      (add_zero 1) = hS.extClass.comp (Ext.mk₀ ((f : S.X₁ ⟶ Y) ≫ a)) (add_zero 1)
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

end CategoryTheory.ShortComplex.ShortExact
