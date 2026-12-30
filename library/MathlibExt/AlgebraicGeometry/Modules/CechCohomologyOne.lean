/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.Modules.CechOne

import MathlibExt.CategoryTheory.Abelian.RightDerived.DegreeOne
import Mathlib.Tactic

/-!
# First cohomology and the lifting of global sections

Let `X` be a scheme over a field and `M` a sheaf of modules on `X`. If `H¹(X, M) = 0`, then global
sections lift along the epimorphisms with kernel `M`, and every Čech 1-cocycle of `M` for a finite
open cover of `X` is a coboundary. For a morphism of schemes `f : X ⟶ S` and an embedding of `M` in
an injective sheaf of modules, `R¹f_* M = 0` if the sections of the quotient over the inverse images
of arbitrarily small open neighbourhoods of every point of `S` lift to the injective sheaf.

## Main results

* `AlgebraicGeometry.Scheme.Modules.surjective_app_top_of_isZero_cohomology_one`
* `AlgebraicGeometry.Scheme.Modules.isZero_cohomology_one_of_shortExact`: in a short exact sequence,
  if the first cohomology of the outer terms vanishes, so does that of the middle term.
* `AlgebraicGeometry.Scheme.Modules.cechVanishes_of_isZero_cohomology_one`
* `AlgebraicGeometry.Scheme.Modules.isZero_rightDerived_one_pushforward`
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.SectionExt (injSC injSC_shortExact Van)

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- For a scheme over a field, if `H¹(X, M) = 0` then global sections lift along the epimorphisms
with kernel `M`. -/
theorem surjective_app_top_of_isZero_cohomology_one {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h : IsZero (cohomology f S.X₁ 1)) : Function.Surjective (S.g.app ⊤) := by
  let G := sectionsFunctor f
  obtain ⟨d, w₁, -, h₁, -⟩ := G.exists_connecting_rightDerived S hS
  have h2 : Epi ((G.rightDerived 0).map S.g) := h₁.epi_f (h.eq_zero_of_tgt _)
  have h3 : Epi (G.map S.g) := by
    have h4 : G.map S.g = G.rightDerivedZeroIsoSelf.inv.app S.X₂ ≫ (G.rightDerived 0).map S.g ≫
        G.rightDerivedZeroIsoSelf.hom.app S.X₃ := by simp
    rw [h4]
    infer_instance
  exact (ModuleCat.epi_iff_surjective (G.map S.g)).mp h3

private theorem isZero_cohomology_one_iff (M : X.Modules) :
    IsZero (cohomology f M 1) ↔ Van 1 ⊤ M := by
  constructor
  · exact fun h ↦ MathlibExt.AlgebraicGeometry.SectionExt.van_one (injSC_shortExact M)
      (MathlibExt.AlgebraicGeometry.SectionExt.van_injective 0 ⊤ (injSC M).X₂)
      (surjective_app_top_of_isZero_cohomology_one f (injSC_shortExact M) h)
  · intro h
    have h1 := MathlibExt.AlgebraicGeometry.SectionExt.surjective_of_van (injSC_shortExact M) h
    let G := sectionsFunctor f
    obtain ⟨e⟩ := G.nonempty_rightDerived_one_equiv_of_isZero (injSC M) (injSC_shortExact M)
      (G.isZero_rightDerived_obj_injective_succ 0 (injSC M).X₂)
    have h2 : LinearMap.range (G.map (injSC M).g).hom = ⊤ := LinearMap.range_eq_top.mpr h1
    have h3 : Subsingleton (G.obj (injSC M).X₃ ⧸ LinearMap.range (G.map (injSC M).g).hom) :=
      Submodule.Quotient.subsingleton_iff.mpr h2
    have : Subsingleton ((G.rightDerived 1).obj M) := e.toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

/-- For a scheme over a field, in a short exact sequence of sheaves of modules, if the first
cohomology of the outer terms vanishes, so does the first cohomology of the middle term. -/
theorem isZero_cohomology_one_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : IsZero (cohomology f S.X₁ 1)) (h₃ : IsZero (cohomology f S.X₃ 1)) :
    IsZero (cohomology f S.X₂ 1) := by
  rw [isZero_cohomology_one_iff] at h₁ h₃ ⊢
  intro x
  obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hS x (h₃ _)
  rw [h₁ y, Abelian.Ext.zero_comp]

/-- For a scheme over a field, if `H¹(X, M) = 0` then every Čech 1-cocycle of `M` for a finite open
cover is a coboundary. -/
theorem cechVanishes_of_isZero_cohomology_one {M : X.Modules} (h : IsZero (cohomology f M 1))
    {ι : Type u} [Finite ι] {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) : M.CechVanishes U :=
  cechVanishes_of_surjective_app (injSC_shortExact M) hU
    (MathlibExt.AlgebraicGeometry.FlasqueModules.flq_of_injective _)
    (surjective_app_top_of_isZero_cohomology_one f (injSC_shortExact M) h)

end Field

/-- Let `g : Y ⟶ X` be a morphism of schemes, `M` a sheaf of modules on `Y` and `U` a family of open
subsets of `X`. Every Čech 1-cocycle of the direct image of `M` for `U` is a coboundary if and only
if every Čech 1-cocycle of `M` for the family of inverse images `g⁻¹(U i)` is a coboundary. -/
theorem cechVanishes_pushforward_iff {X Y : Scheme.{u}} (g : Y ⟶ X) (M : Y.Modules) {ι : Type*}
    (U : ι → X.Opens) :
    ((pushforward g).obj M).CechVanishes U ↔ M.CechVanishes fun i ↦ g ⁻¹ᵁ U i := Iff.rfl

/-- Let `f : X ⟶ S` be a morphism of schemes and `M ⟶ I ⟶ R` a short exact sequence of sheaves of
modules on `X` with `I` injective. If every point of `S` has arbitrarily small open neighbourhoods
`V` such that the sections of `R` over `f⁻¹(V)` lift to `I`, then `R¹f_* M = 0`. -/
theorem isZero_rightDerived_one_pushforward {X S : Scheme.{u}} (f : X ⟶ S)
    {E : ShortComplex X.Modules} (hE : E.ShortExact) [Injective E.X₂]
    (h : ∀ (V₀ : S.Opens), ∀ t ∈ V₀, ∃ V ≤ V₀, t ∈ V ∧
      Function.Surjective (E.g.app (f ⁻¹ᵁ V))) :
    IsZero (((pushforward f).rightDerived 1).obj E.X₁) := by
  let G := pushforward f
  obtain ⟨d, w₁, w₂, -, h₂⟩ := G.exists_connecting_rightDerived E hE
  have hd : Epi d := h₂.epi_f ((G.isZero_rightDerived_obj_injective_succ 0 E.X₂).eq_zero_of_tgt _)
  have hg : Epi (G.map E.g) := by
    refine (Scheme.Modules.Hom.epi_iff_locallySurjective _).2 fun V₀ s t ht ↦ ?_
    obtain ⟨V, hV, htV, hsurj⟩ := h V₀ t ht
    obtain ⟨x, hx⟩ := hsurj (E.X₃.restr (f.preimage_mono hV) s)
    exact ⟨V, hV, htV, x, hx⟩
  have hg' : Epi ((G.rightDerived 0).map E.g) := by
    have h1 : (G.rightDerived 0).map E.g = G.rightDerivedZeroIsoSelf.hom.app E.X₂ ≫ G.map E.g ≫
        G.rightDerivedZeroIsoSelf.inv.app E.X₃ := by simp
    rw [h1]
    infer_instance
  exact IsZero.of_epi_eq_zero d (by
    rw [← cancel_epi ((G.rightDerived 0).map E.g), w₁, comp_zero])

end AlgebraicGeometry.Scheme.Modules
