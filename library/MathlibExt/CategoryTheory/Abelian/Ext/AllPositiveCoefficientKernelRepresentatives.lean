/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.AllPositiveBoundaryModelRepresentatives

/-!
# All-positive-degree coefficient-kernel classes in actual projective and injective models

An original projective presentation and injective copresentation earn the two
boundary representatives. Vanishing of the coefficient image then earns actual
target Ext-degree lifts by native exactness of the mapped short-exact sequences.
The target classes need not be images of original classes, and no mapped
projectivity, injectivity or expected-lift hypothesis is imposed.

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

/-- **Every actual coefficient-kernel class has two original model representatives and
target lifts.**
Fix abelian $C,D$ with independent category and native Ext worlds, exact additive
$F:C\to D$, original short exact $S=(K\to^iP\to X)$ with native projective $P$,
and $T=(Y\to I\to^qQ)$ with native injective $I$.
For $n\in\mathbb N$, an actual $e\in\operatorname{Ext}^{n+1}(X,Y)$ with
$\operatorname{Ext}(F)(e)=0$ has original
$\alpha\in\operatorname{Ext}^n(K,Y)$, $\beta\in\operatorname{Ext}^n(X,Q)$
and actual target $u\in\operatorname{Ext}^n(FP,FY)$,
$v\in\operatorname{Ext}^n(FX,FI)$ such that
$[S];\alpha=e=\beta;[T]$,
$\operatorname{mk}_0(Fi);u=\operatorname{Ext}(F)(\alpha)$ and
$v;\operatorname{mk}_0(Fq)=\operatorname{Ext}(F)(\beta)$.
Original native model vanishing earns $\alpha,\beta$; native exactness of the
actual mapped sequences earns $u,v$. No target lift, mapped model property,
fullness or expected comparison is supplied as a premise.

Source: derived here. -/
lemma exists_all_positive_coefficient_kernel_two_model_lifts
    [Projective S.X₂] [Injective T.X₂] (n : ℕ) (e : Ext.{wC} S.X₃ T.X₁ (n + 1))
    (he : (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) (n + 1)) = 0) :
    ∃ α : Ext.{wC} S.X₁ T.X₁ n, ∃ β : Ext.{wC} S.X₃ T.X₃ n,
      hS.extClass.comp α (Nat.add_comm 1 n) = e ∧ β.comp hT.extClass rfl = e ∧
      (∃ u : Ext.{wD} (F.obj S.X₂) (F.obj T.X₁) n,
        (Ext.mk₀ (F.map S.f)).comp u (zero_add n) = α.mapExactFunctor F) ∧
      (∃ v : Ext.{wD} (F.obj S.X₃) (F.obj T.X₂) n,
        v.comp (Ext.mk₀ (F.map T.g)) (add_zero n) = β.mapExactFunctor F) := by
  obtain ⟨α, β, hα, hβ, hFα, hFβ⟩ :=
    exists_all_positive_boundary_model_representatives_with_coefficient hS hT F n e
  have hzeroα : (hS.map_of_exact F).extClass.comp (α.mapExactFunctor F)
      (Nat.add_comm 1 n) = 0 := hFα.symm.trans he
  obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) (F.obj T.X₁)
    (α.mapExactFunctor F) (Nat.add_comm 1 n) hzeroα
  have hzeroβ : (β.mapExactFunctor F).comp (hT.map_of_exact F).extClass rfl = 0 :=
    hFβ.symm.trans he
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ (F.obj S.X₃) (hT.map_of_exact F)
    (β.mapExactFunctor F) rfl hzeroβ
  exact ⟨α, β, hα, hβ, ⟨u, hu⟩, ⟨v, hv⟩⟩

/-- **Both actual target Ext lifts characterize vanishing of the original coefficient image.**
Fix abelian $C,D$ with independent category and Ext worlds, exact additive
$F:C\to D$, actual short exact $S=(K\to^iP\to X)$ and $T=(Y\to I\to^qQ)$,
$n\in\mathbb N$, $e\in\operatorname{Ext}^{n+1}(X,Y)$, and actual original
$\alpha\in\operatorname{Ext}^n(K,Y)$, $\beta\in\operatorname{Ext}^n(X,Q)$ with
$[S];\alpha=e=\beta;[T]$.
Then $\operatorname{Ext}(F)(e)=0$ if and only if both actual target lifts
$\operatorname{mk}_0(Fi);u=\operatorname{Ext}(F)(\alpha)$ and
$v;\operatorname{mk}_0(Fq)=\operatorname{Ext}(F)(\beta)$ exist in degree $n$.
Native exactness of the actual mapped sequences proves the forward direction;
original short-exact boundary composition kills either lifted readout in the
reverse direction. This criterion requires no projectivity or injectivity of
any middle object, since its original representatives are actual supplied data.

Source: derived here. -/
lemma all_positive_coefficient_zero_iff_both_model_lifts (n : ℕ)
    (e : Ext.{wC} S.X₃ T.X₁ (n + 1))
    (α : Ext.{wC} S.X₁ T.X₁ n) (β : Ext.{wC} S.X₃ T.X₃ n)
    (hα : hS.extClass.comp α (Nat.add_comm 1 n) = e)
    (hβ : β.comp hT.extClass rfl = e) :
    (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) (n + 1)) = 0 ↔
      (∃ u : Ext.{wD} (F.obj S.X₂) (F.obj T.X₁) n,
        (Ext.mk₀ (F.map S.f)).comp u (zero_add n) = α.mapExactFunctor F) ∧
      (∃ v : Ext.{wD} (F.obj S.X₃) (F.obj T.X₂) n,
        v.comp (Ext.mk₀ (F.map T.g)) (add_zero n) = β.mapExactFunctor F) := by
  have hmapα : (hS.map_of_exact F).extClass.comp (α.mapExactFunctor F)
      (Nat.add_comm 1 n) = (e.mapExactFunctor F :
        Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) (n + 1)) := by
    rw [← hα, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  have hmapβ : (β.mapExactFunctor F).comp (hT.map_of_exact F).extClass rfl =
      (e.mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj T.X₁) (n + 1)) := by
    rw [← hβ, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  constructor
  · intro he
    exact ⟨Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) (F.obj T.X₁)
      (α.mapExactFunctor F) (Nat.add_comm 1 n) (hmapα.trans he),
      Ext.covariant_sequence_exact₃ (F.obj S.X₃) (hT.map_of_exact F)
        (β.mapExactFunctor F) rfl (hmapβ.trans he)⟩
  · rintro ⟨⟨u, hu⟩, _⟩
    have hz := (hS.map_of_exact F).extClass_comp_assoc u (h := Nat.add_comm 1 n)
    rw [hu] at hz
    exact hmapα.symm.trans hz

end CategoryTheory.ShortComplex.ShortExact
