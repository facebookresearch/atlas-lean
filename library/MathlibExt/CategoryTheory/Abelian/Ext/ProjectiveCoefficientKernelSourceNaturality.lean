/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCoefficientKernelSubgroup

/-!
# Original-sequence naturality of actual projective coefficient-kernel subgroups

An actual map of original short exact sequences transports target coefficient
lifts along its middle component. Its first component therefore maps the
original lift subgroups, while its third component maps the native coefficient
Ext kernels. Native original extension-class naturality makes their restricted
Hom boundary maps commute; no expected square is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (Y : C)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An original sequence map transports actual coefficient lifts and subgroup membership.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, actual short exact $S=(K\to^iP\to X)$, $T=(K'\to^{i'}P'\to X')$,
original $Y:C$ and an actual short-complex map $\phi:S\to T$.
For $B_T(f)=[T];\operatorname{mk}_0(f)$ and $L_T=\ker(E_F\circ B_T)$,
an actual $f\in L_T$ gives $\phi_1;f\in L_S$.
A target lift $u:F(P')\to F(Y)$ yields $F(\phi_2);u$, whose inclusion equation
follows from the actual original $i;\phi_2=\phi_1;i'$ square.
No projectivity, fullness or expected transport map is a premise.

Source: derived here. -/
lemma coefficientBoundaryLiftSubgroup_precomp_mem (φ : S ⟶ T)
    (f : coefficientBoundaryLiftSubgroup hT Y F) :
    φ.τ₁ ≫ (f : T.X₁ ⟶ Y) ∈ coefficientBoundaryLiftSubgroup hS Y F := by
  obtain ⟨u, hu⟩ := (mem_coefficientBoundaryLiftSubgroup_iff hT Y F f).1 f.property
  apply (mem_coefficientBoundaryLiftSubgroup_iff hS Y F (φ.τ₁ ≫ (f : T.X₁ ⟶ Y))).2
  refine ⟨F.map φ.τ₂ ≫ u, ?_⟩
  rw [← Category.assoc, ← F.map_comp, ← φ.comm₁₂, F.map_comp, Category.assoc, hu,
    F.map_comp]

/-- **Native Hom precomposition restricts to the actual coefficient-lift subgroups.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S,T$, original $Y$ and actual $\phi:S\to T$.
With $L_S=\ker(E_F\circ B_S)$, $L_T=\ker(E_F\circ B_T)$ and
$B_S(f)=[S];\operatorname{mk}_0(f)$, the actual additive map $L_T\to L_S$
sends $f$ to $\phi_1;f$. Original target lifts transport by $F(\phi_2)$,
which proves actual membership; native Hom composition supplies additivity.
No expected subgroup comparison or mapped projectivity is required.

Source: derived here. -/
def coefficientLiftSubgroupPrecomp (φ : S ⟶ T) :
    coefficientBoundaryLiftSubgroup hT Y F →+ coefficientBoundaryLiftSubgroup hS Y F where
  toFun f := ⟨φ.τ₁ ≫ (f : T.X₁ ⟶ Y),
    coefficientBoundaryLiftSubgroup_precomp_mem hS hT Y F φ f⟩
  map_zero' := by apply Subtype.ext; exact comp_zero φ.τ₁
  map_add' f g := by
    apply Subtype.ext
    exact Preadditive.comp_add S.X₁ T.X₁ Y φ.τ₁ (f : T.X₁ ⟶ Y) (g : T.X₁ ⟶ Y)

/-- **Native Ext precomposition restricts to the actual coefficient kernels along a sequence map.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, actual short exact $S,T$, original $Y$ and actual $\phi:S\to T$.
For $K_T=\ker(E_F:\operatorname{Ext}^1(T_3,Y)\to\operatorname{Ext}^1(FT_3,FY))$,
precomposition with $\operatorname{mk}_0(\phi_3)$ sends $K_T$ to $K_S$.
Native exact coefficient composition maps its image to
$\operatorname{mk}_0(F\phi_3);E_F(e)=0$. Native Ext precomposition is additive.
No expected kernel map, mapped projectivity or Ext comparison is supplied.

Source: derived here. -/
def coefficientExtKernelPrecomp (φ : S ⟶ T) :
    (F.mapExtAddHom T.X₃ Y 1).ker →+ (F.mapExtAddHom S.X₃ Y 1).ker where
  toFun e := ⟨(Ext.mk₀ φ.τ₃).comp (e : Ext.{wC} T.X₃ Y 1) (zero_add 1), by
    change (((Ext.mk₀ φ.τ₃).comp (e : Ext.{wC} T.X₃ Y 1) (zero_add 1)).mapExactFunctor F :
      Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    have he : (e : Ext.{wC} T.X₃ Y 1).mapExactFunctor F = 0 := e.property
    rw [he, Ext.comp_zero]⟩
  map_zero' := by apply Subtype.ext; exact Ext.comp_zero _ _ _ _ _
  map_add' e g := by apply Subtype.ext; exact Ext.comp_add _ _ _ _

/-- **The actual restricted Hom boundary commutes with an original short-exact sequence map.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, actual short exact $S,T$, original $Y$ and actual $\phi:S\to T$.
Write $B_S(f)=[S];\operatorname{mk}_0(f)$, $L_S=\ker(E_F\circ B_S)$,
$K_S=\ker E_F$ and $\bar B_S:L_S\to K_S$, and similarly for $T$.
Then $\bar B_T;\operatorname{precomp}(\phi_3)=
\operatorname{precomp}(\phi_1);\bar B_S$ as actual additive maps $L_T\to K_S$.
Native original extension-class naturality and Yoneda associativity prove the
square; target-lift subgroup membership was earned from the actual middle square.
No desired naturality equation or mapped projectivity is a premise.

Source: derived here. -/
lemma coefficientKernelBoundaryAddHom_precomp (φ : S ⟶ T) :
    (coefficientExtKernelPrecomp Y F φ).comp (coefficientKernelBoundaryAddHom hT Y F) =
      (coefficientKernelBoundaryAddHom hS Y F).comp (coefficientLiftSubgroupPrecomp hS hT Y F φ) := by
  apply AddMonoidHom.ext
  intro f
  apply Subtype.ext
  change (Ext.mk₀ φ.τ₃).comp
      (hT.extClass.comp (Ext.mk₀ (f : T.X₁ ⟶ Y)) (add_zero 1)) (zero_add 1) =
    hS.extClass.comp (Ext.mk₀ (φ.τ₁ ≫ (f : T.X₁ ⟶ Y))) (add_zero 1)
  have hc := ShortExact.extClass_naturality hS hT φ
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by decide), ← hc,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

end CategoryTheory.ShortComplex.ShortExact
