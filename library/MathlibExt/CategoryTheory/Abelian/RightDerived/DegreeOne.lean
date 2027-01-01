/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.RightDerived

import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The first right derived functor of a short exact sequence

Let `F` be an additive functor from an abelian category with enough injectives, and let
`X₁ ⟶ X₂ ⟶ X₃` be a short exact sequence. This file gives the part of the long exact sequence of
the right derived functors of `F` around the first connecting morphism, and the description of
`R¹F(X₁)` as a cokernel when `F` is left exact with values in modules and `R¹F(X₂)` vanishes.

## Main results

* `CategoryTheory.Functor.exists_connecting_rightDerived`: a morphism `R⁰F(X₃) ⟶ R¹F(X₁)` for which
  `R⁰F(X₂) ⟶ R⁰F(X₃) ⟶ R¹F(X₁) ⟶ R¹F(X₂)` is exact.
* `CategoryTheory.Functor.nonempty_rightDerived_one_equiv_of_isZero`: if `R¹F(X₂) = 0`, then
  `R¹F(X₁)` is the cokernel of `F(X₂) ⟶ F(X₃)`.
-/

@[expose] public section

open CategoryTheory Limits

universe v u w

namespace CategoryTheory.Functor

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
  {D : Type*} [Category* D] [Abelian D] (F : A ⥤ D) [F.Additive]

/-- For a short exact sequence `X₁ ⟶ X₂ ⟶ X₃` in an abelian category with enough injectives and an
additive functor `F` to an abelian category, there is a morphism `R⁰F(X₃) ⟶ R¹F(X₁)` for which the
sequence `R⁰F(X₂) ⟶ R⁰F(X₃) ⟶ R¹F(X₁) ⟶ R¹F(X₂)` is exact at its two middle terms. -/
theorem exists_connecting_rightDerived (S : ShortComplex A) (hS : S.ShortExact) :
    ∃ (d : (F.rightDerived 0).obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁)
      (w₁ : (F.rightDerived 0).map S.g ≫ d = 0) (w₂ : d ≫ (F.rightDerived 1).map S.f = 0),
      (ShortComplex.mk _ _ w₁).Exact ∧ (ShortComplex.mk _ _ w₂).Exact := by
  obtain ⟨w₂, h₂⟩ := LeftDerivedDelta.LDexact_C F.op 0 S.op hS.op
  obtain ⟨w₁, h₁⟩ := LeftDerivedDelta.LDexact_A F.op 0 S.op hS.op
  let δ := LeftDerivedDelta.LDdelta F.op 0 S.op hS.op
  let e₀ := F.rightDerivedOpIso 0
  let e₁ := F.rightDerivedOpIso 1
  let d : (F.rightDerived 0).obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁ :=
    e₀.hom.app S.X₃ ≫ δ.unop ≫ e₁.inv.app S.X₁
  have c₁ : (F.rightDerived 0).map S.g ≫ e₀.hom.app S.X₃ =
      e₀.hom.app S.X₂ ≫ ((F.op.leftDerived 0).map S.g.op).unop := e₀.hom.naturality S.g
  have c₂ : (F.rightDerived 1).map S.f ≫ e₁.hom.app S.X₂ =
      e₁.hom.app S.X₁ ≫ ((F.op.leftDerived 1).map S.f.op).unop := e₁.hom.naturality S.f
  have z₁ : ((F.op.leftDerived 0).map S.g.op).unop ≫ δ.unop = 0 := congrArg Quiver.Hom.unop w₁
  have z₂ : δ.unop ≫ ((F.op.leftDerived 1).map S.f.op).unop = 0 := congrArg Quiver.Hom.unop w₂
  have t₁ : (F.rightDerived 0).map S.g ≫ d = 0 := by
    change _ ≫ e₀.hom.app S.X₃ ≫ δ.unop ≫ e₁.inv.app S.X₁ = 0
    rw [reassoc_of% c₁, reassoc_of% z₁, zero_comp, comp_zero]
  have t₂ : d ≫ (F.rightDerived 1).map S.f = 0 := by
    rw [← cancel_mono (e₁.hom.app S.X₂)]
    simp only [d, Category.assoc, c₂, Iso.inv_hom_id_app_assoc, z₂, comp_zero, zero_comp]
  refine ⟨d, t₁, t₂, ?_, ?_⟩
  · refine ShortComplex.exact_of_iso (ShortComplex.isoMk (e₀.app S.X₂).symm (e₀.app S.X₃).symm
      (e₁.app S.X₁).symm ?_ ?_) h₁.unop
    · change e₀.inv.app S.X₂ ≫ (F.rightDerived 0).map S.g =
        ((F.op.leftDerived 0).map S.g.op).unop ≫ e₀.inv.app S.X₃
      rw [← cancel_mono (e₀.hom.app S.X₃), Category.assoc, c₁, Category.assoc,
        Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id _).symm
    · change e₀.inv.app S.X₃ ≫ e₀.hom.app S.X₃ ≫ δ.unop ≫ e₁.inv.app S.X₁ =
        δ.unop ≫ e₁.inv.app S.X₁
      rw [Iso.inv_hom_id_app_assoc]
  · refine ShortComplex.exact_of_iso (ShortComplex.isoMk (e₀.app S.X₃).symm (e₁.app S.X₁).symm
      (e₁.app S.X₂).symm ?_ ?_) h₂.unop
    · change e₀.inv.app S.X₃ ≫ e₀.hom.app S.X₃ ≫ δ.unop ≫ e₁.inv.app S.X₁ =
        δ.unop ≫ e₁.inv.app S.X₁
      rw [Iso.inv_hom_id_app_assoc]
    · change e₁.inv.app S.X₁ ≫ (F.rightDerived 1).map S.f =
        ((F.op.leftDerived 1).map S.f.op).unop ≫ e₁.inv.app S.X₂
      rw [← cancel_mono (e₁.hom.app S.X₂), Category.assoc, c₂, Category.assoc,
        Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id _).symm

section Module

variable {k : Type*} [Ring k] (G : A ⥤ ModuleCat k) [G.Additive] [PreservesFiniteLimits G]

/-- Let `G` be an additive functor from an abelian category with enough injectives to modules over a
ring `k` that preserves finite limits, and let `X₁ ⟶ X₂ ⟶ X₃` be a short exact sequence with
`R¹G(X₂) = 0`. Then `R¹G(X₁)` is `k`-linearly isomorphic to the cokernel of `G(X₂) ⟶ G(X₃)`. -/
theorem nonempty_rightDerived_one_equiv_of_isZero (S : ShortComplex A) (hS : S.ShortExact)
    (h : IsZero ((G.rightDerived 1).obj S.X₂)) :
    Nonempty ((G.rightDerived 1).obj S.X₁ ≃ₗ[k]
      (G.obj S.X₃ ⧸ LinearMap.range (G.map S.g).hom)) := by
  obtain ⟨d, w₁, w₂, h₁, h₂⟩ := G.exists_connecting_rightDerived S hS
  have hd : Epi d := h₂.epi_f (h.eq_zero_of_tgt _)
  let e := G.rightDerivedZeroIsoSelf
  let d' : G.obj S.X₃ ⟶ (G.rightDerived 1).obj S.X₁ := e.inv.app S.X₃ ≫ d
  have w : G.map S.g ≫ d' = 0 := by
    change G.map S.g ≫ e.inv.app S.X₃ ≫ d = 0
    rw [e.inv.naturality_assoc, w₁, comp_zero]
  have hex : (ShortComplex.mk _ _ w).Exact := by
    refine ShortComplex.exact_of_iso (S₁ := ShortComplex.mk _ _ w₁)
      (ShortComplex.isoMk (e.app S.X₂) (e.app S.X₃) (Iso.refl _) ?_ ?_) h₁
    · exact (e.hom.naturality S.g).symm
    · change e.hom.app S.X₃ ≫ e.inv.app S.X₃ ≫ d = d ≫ 𝟙 _
      rw [Iso.hom_inv_id_app_assoc, Category.comp_id]
  have hd' : Epi d' := epi_comp _ _
  have hker : LinearMap.range (G.map S.g).hom = LinearMap.ker d'.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hex
  exact ⟨((Submodule.quotEquivOfEq _ _ hker).trans
    (d'.hom.quotKerEquivOfSurjective ((ModuleCat.epi_iff_surjective d').mp hd'))).symm⟩

end Module

end CategoryTheory.Functor
