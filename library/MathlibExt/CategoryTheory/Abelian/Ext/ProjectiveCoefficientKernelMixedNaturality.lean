/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCoefficientKernelTargetNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCoefficientKernelSourceNaturality

/-!
# Mixed original source and target naturality of coefficient-kernel subgroups

The actual Hom-lift subgroup maps commute when an original short-exact sequence
map and an independent original coefficient-object map are applied in either
order. Native Ext pre- and postcomposition give the corresponding kernel square.
The earned original boundary maps respect this mixed square by the two existing
characteristics, without an assumed rectangle or model comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The actual Hom-lift subgroup source and target maps commute.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S,T$, actual $\phi:S\to T$ and independent original $a:Y\to Z$.
For $B_T(f)=[T];\operatorname{mk}_0(f)$ and $L_{T,Y}=\ker(E_F\circ B_T)$,
precomposition with $\phi_1$ followed by postcomposition with $a$ equals the
opposite order as additive maps $L_{T,Y}\to L_{S,Z}$.
Both values are the actual original $(\phi_1;f);a=\phi_1;(f;a)$.
Membership of each intermediate subgroup is already earned from the original
middle square and target lift. No expected rectangle or mapped projectivity is assumed.

Source: derived here. -/
lemma coefficientLiftSubgroup_precomp_postcomp {Y Z : C} (φ : S ⟶ T) (a : Y ⟶ Z) :
    (coefficientLiftSubgroupPostcomp hS F a).comp (coefficientLiftSubgroupPrecomp hS hT Y F φ) =
      (coefficientLiftSubgroupPrecomp hS hT Z F φ).comp (coefficientLiftSubgroupPostcomp hT F a) := by
  apply AddMonoidHom.ext
  intro f
  apply Subtype.ext
  exact Category.assoc φ.τ₁ (f : T.X₁ ⟶ Y) a

/-- **Native coefficient Ext kernel source and target maps commute.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S,T$, actual $\phi:S\to T$ and original $a:Y\to Z$.
For $K_{T,Y}=\ker(E_F:\operatorname{Ext}^1(T_3,Y)\to\operatorname{Ext}^1(FT_3,FY))$,
native precomposition with $\operatorname{mk}_0(\phi_3)$ and postcomposition with
$\operatorname{mk}_0(a)$ commute as additive maps $K_{T,Y}\to K_{S,Z}$.
The equality is the actual native Yoneda associativity equation with degrees
$0,1,0$; kernel membership is earned by native coefficient composition.
No desired Ext rectangle, invertibility or mapped projectivity is assumed.

Source: derived here. -/
lemma coefficientExtKernel_precomp_postcomp {Y Z : C} (φ : S ⟶ T) (a : Y ⟶ Z) :
    (coefficientExtKernelPostcomp (S := S) F a).comp (coefficientExtKernelPrecomp Y F φ) =
      (coefficientExtKernelPrecomp Z F φ).comp (coefficientExtKernelPostcomp (S := T) F a) := by
  apply AddMonoidHom.ext
  intro e
  apply Subtype.ext
  exact Ext.comp_assoc (Ext.mk₀ φ.τ₃) (e : Ext.{wC} T.X₃ Y 1) (Ext.mk₀ a)
    (zero_add 1) (add_zero 1) (by decide)

/-- **The actual original boundary has a mixed source-target coefficient-kernel rectangle.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S,T$, actual $\phi:S\to T$ and independent original $a:Y\to Z$.
Let $L_{T,Y}$ be the actual original Hom-lift subgroup, $K_{S,Z}$ the native
coefficient Ext kernel, and $\bar B_{T,Y}$ the earned original boundary map.
Applying $\bar B_{T,Y}$ then native Ext precomposition by $\phi_3$ and
postcomposition by $a$ agrees with original Hom postcomposition by $a$,
precomposition by $\phi_1$, then $\bar B_{S,Z}$.
The two earned boundary characteristics and the actual Hom mixed square prove
this rectangle; no expected naturality equation or model isomorphism is a premise.

Source: derived here. -/
lemma coefficientKernelBoundaryAddHom_mixed_rectangle {Y Z : C} (φ : S ⟶ T) (a : Y ⟶ Z) :
    ((coefficientExtKernelPostcomp (S := S) F a).comp (coefficientExtKernelPrecomp Y F φ)).comp
        (coefficientKernelBoundaryAddHom hT Y F) =
      (coefficientKernelBoundaryAddHom hS Z F).comp
        ((coefficientLiftSubgroupPrecomp hS hT Z F φ).comp (coefficientLiftSubgroupPostcomp hT F a)) := by
  rw [AddMonoidHom.comp_assoc, coefficientKernelBoundaryAddHom_precomp,
    ← AddMonoidHom.comp_assoc, coefficientKernelBoundaryAddHom_postcomp,
    AddMonoidHom.comp_assoc, coefficientLiftSubgroup_precomp_postcomp]

end CategoryTheory.ShortComplex.ShortExact
