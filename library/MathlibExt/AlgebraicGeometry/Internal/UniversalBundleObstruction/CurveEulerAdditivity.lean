/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Additive
public import MathlibExt.CategoryTheory.Abelian.RightDerived.DegreeOne

import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# Additivity of the Euler characteristic in degrees zero and one

For a short exact sequence of sheaves of modules on a scheme over a field whose first two terms have
finite-dimensional `H⁰` and `H¹` and whose last term has finite-dimensional `H⁰`, the number
`h⁰ - h¹` is additive if the last map is surjective on `H¹`.
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Functor.Internal

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
  {D : Type*} [Category* D] [Abelian D] (F : A ⥤ D) [F.Additive]

-- Let `F` be an additive functor between abelian categories whose source has enough injectives.
-- Each right derived functor of `F` sends a short exact sequence to a sequence exact at the middle
-- term.
theorem exact_rightDerived_map (S : ShortComplex A) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact := by
  obtain ⟨w, h⟩ := LeftDerivedDelta.LDexact_B F.op n S.op hS.op
  let e := F.rightDerivedOpIso n
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk (e.app S.X₁).symm (e.app S.X₂).symm
    (e.app S.X₃).symm ?_ ?_) h.unop
  · change e.inv.app S.X₁ ≫ (F.rightDerived n).map S.f =
      ((F.op.leftDerived n).map S.f.op).unop ≫ e.inv.app S.X₂
    rw [← cancel_mono (e.hom.app S.X₂), Category.assoc, Category.assoc, Iso.inv_hom_id_app,
      e.hom.naturality S.f, Iso.inv_hom_id_app_assoc]
    exact (Category.comp_id _).symm
  · change e.inv.app S.X₂ ≫ (F.rightDerived n).map S.g =
      ((F.op.leftDerived n).map S.g.op).unop ≫ e.inv.app S.X₃
    rw [← cancel_mono (e.hom.app S.X₃), Category.assoc, Category.assoc, Iso.inv_hom_id_app,
      e.hom.naturality S.g, Iso.inv_hom_id_app_assoc]
    exact (Category.comp_id _).symm

end CategoryTheory.Functor.Internal

namespace MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal

open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

-- The alternating sum of dimensions in a six-term exact sequence vanishes.
private theorem finrank_six_term {k : Type*} [Field k] {V₁ V₂ V₃ V₄ V₅ V₆ : Type*}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    [AddCommGroup V₄] [Module k V₄] [AddCommGroup V₅] [Module k V₅] [AddCommGroup V₆] [Module k V₆]
    [FiniteDimensional k V₂] [FiniteDimensional k V₃]
    [FiniteDimensional k V₄] [FiniteDimensional k V₅]
    (f₁ : V₁ →ₗ[k] V₂) (f₂ : V₂ →ₗ[k] V₃) (f₃ : V₃ →ₗ[k] V₄) (f₄ : V₄ →ₗ[k] V₅) (f₅ : V₅ →ₗ[k] V₆)
    (h₁ : Function.Injective f₁) (h₂ : LinearMap.range f₁ = LinearMap.ker f₂)
    (h₃ : LinearMap.range f₂ = LinearMap.ker f₃) (h₄ : LinearMap.range f₃ = LinearMap.ker f₄)
    (h₅ : LinearMap.range f₄ = LinearMap.ker f₅) (h₆ : Function.Surjective f₅) :
    (Module.finrank k V₂ : ℤ) - Module.finrank k V₅ =
      (Module.finrank k V₁ - Module.finrank k V₄) +
        (Module.finrank k V₃ - Module.finrank k V₆) := by
  have e₁ := LinearMap.finrank_range_of_inj h₁
  have e₂ := f₂.finrank_range_add_finrank_ker
  have e₃ := f₃.finrank_range_add_finrank_ker
  have e₄ := f₄.finrank_range_add_finrank_ker
  have e₅ := f₅.finrank_range_add_finrank_ker
  rw [← h₂] at e₂
  rw [← h₃] at e₃
  rw [← h₄] at e₄
  rw [← h₅, LinearMap.range_eq_top.mpr h₆, finrank_top] at e₅
  omega

-- Let `0 → F₁ → F₂ → F₃ → 0` be a short exact sequence of sheaves of modules on a scheme over a
-- field. If `H⁰` and `H¹` of `F₁` and `F₂` and `H⁰` of `F₃` are finite-dimensional and
-- `H¹(F₂) → H¹(F₃)` is surjective, then `h⁰ - h¹` of `F₂` is the sum of those of `F₁` and `F₃`.
theorem finrankEuler01_shortExact {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : ∀ i ≤ 1, FiniteDimensional k (cohomology f S.X₁ i))
    (h₂ : ∀ i ≤ 1, FiniteDimensional k (cohomology f S.X₂ i))
    (h₃ : FiniteDimensional k (cohomology f S.X₃ 0))
    (hg : Function.Surjective (((sectionsFunctor f).rightDerived 1).map S.g)) :
    finrankEuler01 f S.X₂ = finrankEuler01 f S.X₁ + finrankEuler01 f S.X₃ := by
  let G := sectionsFunctor f
  obtain ⟨δ, w₁, w₂, e₁, e₂⟩ := G.exists_connecting_rightDerived S hS
  have := h₁ 1 le_rfl
  have := h₂ 0 zero_le_one
  have := h₂ 1 le_rfl
  have := hS.mono_f
  have hm : Mono ((G.rightDerived 0).map S.f) := by
    have h : (G.rightDerived 0).map S.f = G.rightDerivedZeroIsoSelf.hom.app S.X₁ ≫ G.map S.f ≫
        G.rightDerivedZeroIsoSelf.inv.app S.X₂ := by simp
    rw [h]
    infer_instance
  exact finrank_six_term ((G.rightDerived 0).map S.f).hom ((G.rightDerived 0).map S.g).hom δ.hom
    ((G.rightDerived 1).map S.f).hom ((G.rightDerived 1).map S.g).hom
    ((ModuleCat.mono_iff_injective _).mp hm)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (Functor.Internal.exact_rightDerived_map G S hS 0))
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp e₁)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp e₂)
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (Functor.Internal.exact_rightDerived_map G S hS 1)) hg

end MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus.Internal
