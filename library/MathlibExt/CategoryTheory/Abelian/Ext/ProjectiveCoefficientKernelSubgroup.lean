/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RelativeCoefficientKernelRepresentatives
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The actual projective-presentation subgroup of coefficient-kernel classes

The original Hom boundary map is restricted to the subgroup of actual maps whose
coefficient boundary vanishes. Its value lies in the actual kernel of the native
Ext coefficient map. Original projectivity earns surjectivity onto this kernel,
and native Ext0 exactness identifies its own kernel with original middle-object
lifts. This is a model-specific subgroup map, not a global Ext isomorphism factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {S : ShortComplex C} (hS : S.ShortExact) (Y : C)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The actual original Hom boundary is an additive map.**
Fix abelian $C$ with category worlds $u_C,v_C$ and native $\mathrm{HasExt}^{w_C}$,
actual short exact $S=(K\to P\to X)$ and original $Y:C$.
The additive map $B:\operatorname{Hom}(K,Y)\to\operatorname{Ext}^1(X,Y)$
sends actual $f$ to $[S];\operatorname{mk}_0(f)$.
Native Hom/Ext0 additivity and native Yoneda composition prove additivity.
No projectivity, coefficient preservation or comparison isomorphism is required.

Source: derived here. -/
def originalHomBoundaryAddHom : (S.X₁ ⟶ Y) →+ Ext.{wC} S.X₃ Y 1 where
  toFun f := hS.extClass.comp (Ext.mk₀ f) (add_zero 1)
  map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
  map_add' f g := by rw [Ext.mk₀_add, Ext.comp_add]

/-- **Actual maps with a target coefficient lift form the original coefficient-boundary kernel
subgroup.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, actual short exact $S=(K\to^iP\to X)$ and original $Y:C$.
Let $B(f)=[S];\operatorname{mk}_0(f)$ and $E_F$ be the native additive Ext map.
The subgroup $L=\ker(E_F\circ B)\subseteq\operatorname{Hom}(K,Y)$ consists
exactly of actual original maps with a target lift $u:F(P)\to F(Y)$ satisfying
$F(i);u=F(f)$. The subgroup is defined by the existing native additive maps;
its target-lift membership criterion follows from native mapped Ext0 exactness.

Source: derived here. -/
def coefficientBoundaryLiftSubgroup : AddSubgroup (S.X₁ ⟶ Y) :=
  ((F.mapExtAddHom S.X₃ Y 1).comp (originalHomBoundaryAddHom hS Y)).ker

/-- **Membership in the actual original lift subgroup is equivalent to a target lift.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S=(K\to^iP\to X)$, original $Y$ and actual $f:K\to Y$.
For $L=\ker(E_F\circ B)$ with $B(f)=[S];\operatorname{mk}_0(f)$,
$f\in L$ if and only if some actual $u:F(P)\to F(Y)$ has $F(i);u=F(f)$.
The equivalence is the native coefficient boundary target-lift criterion,
with no supplied lift, fullness or mapped projectivity.

Source: derived here. -/
lemma mem_coefficientBoundaryLiftSubgroup_iff (f : S.X₁ ⟶ Y) :
    f ∈ coefficientBoundaryLiftSubgroup hS Y F ↔
      ∃ u : F.obj S.X₂ ⟶ F.obj Y, F.map S.f ≫ u = F.map f := by
  change ((hS.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor F :
    Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0 ↔ _
  exact extClass_coefficient_map_zero_iff_target_lift hS f F

/-- **The actual original Hom boundary restricts to the native coefficient Ext kernel.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S=(K\to P\to X)$ and original $Y$.
For $B(f)=[S];\operatorname{mk}_0(f)$, $L=\ker(E_F\circ B)$ and
$K_F=\ker(E_F:\operatorname{Ext}^1(X,Y)\to\operatorname{Ext}^1(FX,FY))$,
the actual additive map $\bar B:L\to K_F$ sends $f$ to $B(f)$.
Its well-definedness is the actual defining kernel equation; additivity is
inherited from $B$. No output isomorphism or expected kernel identity is assumed.

Source: derived here. -/
def coefficientKernelBoundaryAddHom : coefficientBoundaryLiftSubgroup hS Y F →+
    (F.mapExtAddHom S.X₃ Y 1).ker where
  toFun f := ⟨originalHomBoundaryAddHom hS Y f, f.property⟩
  map_zero' := by apply Subtype.ext; exact (originalHomBoundaryAddHom hS Y).map_zero
  map_add' f g := by apply Subtype.ext; exact (originalHomBoundaryAddHom hS Y).map_add f g

/-- **Original projectivity makes the actual restricted boundary surjective onto the coefficient
kernel.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive $F$,
actual short exact $S=(K\to P\to X)$ with native projective original $P$,
and original $Y$.
For $B(f)=[S];\operatorname{mk}_0(f)$, $L=\ker(E_F\circ B)$,
$K_F=\ker E_F$ and its restricted $\bar B:L\to K_F$, every actual $e\in K_F$
is $\bar B(f)$ for some $f\in L$. The original projective model earns $f$ with $B(f)=e$, and its
coefficient-kernel equation earns membership. No projectivity of $F(P)$,
fullness, expected kernel isomorphism or target lift is supplied as a premise.

Source: derived here. -/
lemma coefficientKernelBoundaryAddHom_surjective [Projective S.X₂] :
    Function.Surjective (coefficientKernelBoundaryAddHom hS Y F) := by
  rintro ⟨e, he⟩
  obtain ⟨f, hf, _, _⟩ :=
    (coefficient_kernel_iff_projective_model_target_lift hS F e).1 he
  have hm : f ∈ coefficientBoundaryLiftSubgroup hS Y F := by
    change ((hS.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor F :
      Ext.{wD} (F.obj S.X₃) (F.obj Y) 1) = 0
    rw [hf]
    exact he
  refine ⟨⟨f, hm⟩, ?_⟩
  apply Subtype.ext
  exact hf

/-- **The actual restricted boundary kernel is exactly the original middle-object lift relation.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, original short exact $S=(K\to^iP\to X)$ and original $Y$.
For $B(f)=[S];\operatorname{mk}_0(f)$, $L=\ker(E_F\circ B)$ and
$\bar B:L\to\ker E_F$, an actual $f\in L$ lies in $\ker\bar B$ if and only if
there is an original $u_0:P\to Y$ with $i;u_0=f$.
Native original Ext0 exactness constructs the lift from a zero boundary; native
Yoneda composition kills the boundary of any original lift. This identifies
actual relations without assuming projectivity of $P$ or $F(P)$, fullness,
an expected subquotient isomorphism or a supplied original lift.

Source: derived here. -/
lemma coefficientKernelBoundaryAddHom_zero_iff_original_lift
    (f : coefficientBoundaryLiftSubgroup hS Y F) :
    coefficientKernelBoundaryAddHom hS Y F f = 0 ↔
      ∃ u₀ : S.X₂ ⟶ Y, S.f ≫ u₀ = (f : S.X₁ ⟶ Y) := by
  constructor
  · intro hz
    have hb : hS.extClass.comp (Ext.mk₀ (f : S.X₁ ⟶ Y)) (add_zero 1) = 0 := by
      exact congrArg (fun e : (F.mapExtAddHom S.X₃ Y 1).ker => (e : Ext.{wC} S.X₃ Y 1)) hz
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ (f : S.X₁ ⟶ Y))
      (add_zero 1) hb
    obtain ⟨u₀, hu₀⟩ := (Ext.mk₀_bijective S.X₂ Y).2 a
    rw [← hu₀, Ext.mk₀_comp_mk₀] at ha
    exact ⟨u₀, (Ext.mk₀_bijective S.X₁ Y).1 ha⟩
  · rintro ⟨u₀, hu₀⟩
    have hf : (Ext.mk₀ S.f).comp (Ext.mk₀ u₀) (zero_add 0) =
        Ext.mk₀ (f : S.X₁ ⟶ Y) := by rw [Ext.mk₀_comp_mk₀, hu₀]
    have hb := hS.extClass_comp_assoc (Ext.mk₀ u₀) (h := (show 1 + 0 = 1 by decide))
    rw [hf] at hb
    apply Subtype.ext
    exact hb

end CategoryTheory.ShortComplex.ShortExact
