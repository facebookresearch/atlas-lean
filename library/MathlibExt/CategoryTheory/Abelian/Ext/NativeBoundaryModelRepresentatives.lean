/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Actual projective and injective short-exact boundary representatives

An original projective presentation and an original injective copresentation
give two actual degree-zero representatives of the same native Ext class.
Native Ext exactness constructs both representatives. Exact coefficients map
their native boundary formulas without preserving projective or injective objects.
No model-comparison isomorphism is assumed or constructed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex.ShortExact

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)

/-- **Original projective and injective short-exact models earn two representatives of one
native class.**
Fix abelian $C:\mathrm{Type}\,u_C$ with hom world $v_C$ and native
$\mathrm{HasExt}^{w_C}$, actual short exact sequences
$S=(K\to^iP\to^pX)$ and $T=(Y\to^jI\to^qQ)$ with witnesses $h_S,h_T$,
native projective original $P$ and native injective original $I$.
Every $e\in\operatorname{Ext}^1(X,Y)$ has actual maps $f:K\to Y$ and $g:X\to Q$
with $[S];\operatorname{mk}_0(f)=e=\operatorname{mk}_0(g);[T]$.
Native vanishing of positive Ext from $P$ and into $I$ supplies the two
exactness inputs; native degree-zero Hom bijections yield the maps.
No expected representative or comparison isomorphism is a premise.

Source: derived here. -/
lemma exists_native_boundary_model_representatives [Projective S.X₂] [Injective T.X₂]
    (e : Ext.{wC} S.X₃ T.X₁ 1) :
    ∃ f : S.X₁ ⟶ T.X₁, ∃ g : S.X₃ ⟶ T.X₃,
      hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = e ∧
        (Ext.mk₀ g).comp hT.extClass (zero_add 1) = e := by
  have hp : (Ext.mk₀ S.g).comp e (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hS T.X₁ e hp (add_zero 1)
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective S.X₁ T.X₁).2 a
  rw [← hf] at ha
  have hi : e.comp (Ext.mk₀ T.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₁ S.X₃ hT e hi (zero_add 1)
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective S.X₃ T.X₃).2 b
  rw [← hg] at hb
  exact ⟨f, g, ha, hb⟩

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact coefficients preserve the actual two-model boundary readout of one native class.**
Fix abelian $C,D$ with independent category and native Ext worlds, actual
$S=(K\to P\to X)$ with original projective $P$, actual $T=(Y\to I\to Q)$
with original injective $I$, and exact additive $F:C\to D$.
Every native $e\in\operatorname{Ext}^1(X,Y)$ has actual $f:K\to Y$, $g:X\to Q$
with $[S];\operatorname{mk}_0(f)=e=\operatorname{mk}_0(g);[T]$ and
$\operatorname{Ext}(F)(e)=[F(S)];\operatorname{mk}_0(Ff)
=\operatorname{mk}_0(Fg);[F(T)]$.
Native exactness earns the original representatives; the native coefficient
class/composition laws earn both mapped readouts. Projectivity of $F(P)$,
injectivity of $F(I)$, fullness and expected model isomorphisms are not assumed.

Source: derived here. -/
lemma exists_native_boundary_model_representatives_with_coefficient
    [Projective S.X₂] [Injective T.X₂] (e : Ext.{wC} S.X₃ T.X₁ 1) :
    ∃ f : S.X₁ ⟶ T.X₁, ∃ g : S.X₃ ⟶ T.X₃,
      hS.extClass.comp (Ext.mk₀ f) (add_zero 1) = e ∧
      (Ext.mk₀ g).comp hT.extClass (zero_add 1) = e ∧
      (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) 1) =
        (hS.map_of_exact F).extClass.comp (Ext.mk₀ (F.map f)) (add_zero 1) ∧
      (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) 1) =
        (Ext.mk₀ (F.map g)).comp (hT.map_of_exact F).extClass (zero_add 1) := by
  obtain ⟨f, g, hf, hg⟩ := exists_native_boundary_model_representatives hS hT e
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · rw [← hf, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_mk₀]
  · rw [← hg, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_mk₀]

end CategoryTheory.ShortComplex.ShortExact
