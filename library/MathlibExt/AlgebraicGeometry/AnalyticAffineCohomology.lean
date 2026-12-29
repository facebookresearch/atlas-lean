/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticComplementDivisor
public import MathlibExt.AlgebraicGeometry.AnalyticLinearity
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.LinearAlgebra.Dimension.Basic

import MathlibExt.AlgebraicGeometry.AffineModuleExactness
import MathlibExt.AlgebraicGeometry.AnalyticCohomologicalDimension
import MathlibExt.AlgebraicGeometry.ComplexPointProperness
import MathlibExt.CategoryTheory.CountableExt
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Analytic cohomology of modules extended from an affine open subset

On a proper complex scheme whose analytic pullback is exact, the analytic cohomology of a finitely
generated module over the ring of functions on an affine open subset, extended to the scheme, has at
most countable dimension.
-/

public section

namespace MathlibExt.AlgebraicGeometry.AnalyticAffineCohomology

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open TopologicalSpace Opposite Cardinal
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticExtension
open MathlibExt.AlgebraicGeometry.AnalyticLinearity
open MathlibExt.Algebra.Category.ModuleCat.FlasqueModules
open MathlibExt.Algebra.Category.ModuleCat.OpenCohomology
open MathlibExt.CategoryTheory.CountableExt

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d] [RegularFunctions X d]
  [HasExt.{0} (AnalyticModules X d)]

/-- The action of a complex constant on cohomology. -/
theorem smul_coh_eq (M : AnalyticModules X d) (U : Opens (space X)) (q : ℕ) (r : ℂ)
    (ξ : Coh U M q) :
    letI := linear X d
    r • ξ = mapCoh (scalM M r) ξ := by
  let _ := linear X d
  rw [Abelian.Ext.smul_eq_comp_mk₀, smul_id_eq, mapCoh_def]

variable [IsProper X.hom] [PreservesFiniteLimits (pullback X d)] {W : X.left.Opens}
  (hW : IsAffineOpen W)

/-- The analytic cohomology of the ring of functions on an affine open subset, extended to the
scheme, has at most countable dimension. -/
private theorem rank_coh_functions (q : ℕ) :
    letI := linear X d
    Module.rank ℂ (Coh ⊤ ((pullback X d).obj ((tilde.functor _ ⋙
      Scheme.Modules.pushforward hW.fromSpec).obj
        (ModuleCat.of Γ(X.left, W) Γ(X.left, W)))) q) ≤ ℵ₀ := by
  let _ := linear X d
  have hf : IsAffineOpen hW.fromSpec.opensRange := by rwa [hW.opensRange_fromSpec]
  obtain ⟨ι, hι, e, he⟩ := exists_countable_span_extFun (d := d) hf q
  let j := (pullback X d).mapIso (extFunIso (X := X) hW)
  have hspan : Submodule.span ℂ (Set.range fun i ↦ mapCoh j.inv (e i)) = ⊤ := by
    refine eq_top_iff.2 fun ξ _ ↦ ?_
    obtain ⟨s, r, hr⟩ := he (mapCoh j.hom ξ)
    have h₁ : ξ = mapCoh j.inv (mapCoh j.hom ξ) := by
      rw [mapCoh_mapCoh, Iso.hom_inv_id, mapCoh_id]
    have h₂ : ξ = ∑ i ∈ s, r i • mapCoh j.inv (e i) := by
      refine h₁.trans ?_
      rw [hr]
      refine (map_sum (AddMonoidHom.mk' (mapCoh j.inv) (mapCoh_add j.inv)) _ _).trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      change mapCoh j.inv (mapCoh (constMul d hW.fromSpec (r i)) (e i)) = _
      have h₃ : constMul d hW.fromSpec (r i) = scalM _ (r i) :=
        pullback_map_eq_scalM _ (r i) (mulExt_constHom_app hW.fromSpec (r i))
      rw [h₃, mapCoh_mapCoh, scalM_comp, smul_coh_eq, mapCoh_mapCoh]
    rw [h₂]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← rank_top ℂ, ← hspan]
  exact (rank_span_le _).trans (Set.countable_range _).le_aleph0

/-- The analytic cohomology of a finitely generated module over the ring of functions on an affine
open subset, extended to the scheme, has at most countable dimension. -/
theorem rank_coh_le_aleph0 (M : ModuleCat.{0} Γ(X.left, W)) [Module.Finite Γ(X.left, W) M]
    (q : ℕ) :
    letI := linear X d
    Module.rank ℂ (Coh ⊤ ((pullback X d).obj ((tilde.functor _ ⋙
      Scheme.Modules.pushforward hW.fromSpec).obj M)) q) ≤ ℵ₀ := by
  let _ := linear X d
  have hsep : X.left.IsSeparated := AffineIntersection.isSeparated_of_isSeparated X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherianRing Γ(X.left, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : T2Space (space X) := ComplexPointProperness.t2Space_complexPoints (y := X.hom)
  have : CompactSpace (space X) :=
    ComplexPointProperness.compactSpace_complexPoints (y := X.hom)
  let T : ModuleCat.{0} Γ(X.left, W) ⥤ AnalyticModules X d :=
    (tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec) ⋙ pullback X d
  have hadd : (pullback X d).Additive :=
    preservesFiniteLimits_le_additiveFunctor _ _ _
      ((ObjectProperty.preservesFiniteLimits_iff _).2 inferInstance)
  have hT : T.Additive := inferInstance
  refine rank_ext_le_aleph0 (k := ℂ) (freeOpen (holomorphicRingSheaf X d) ⊤) T (fun S hS ↦ ?_)
    (fun n ↦ rank_coh_functions (d := d) hW n) (d * 2 + 2) (fun M n hn ↦ ?_) M q
  · exact (AffineModuleExactness.shortExact_map_tilde_pushforward hW S hS).map_of_exact
      (pullback X d)
  · obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by lia⟩
    exact ⟨fun ξ η ↦ (AnalyticCohomologicalDimension.coh_eq_zero _ n (by lia) ξ).trans
      (AnalyticCohomologicalDimension.coh_eq_zero _ n (by lia) η).symm⟩

end MathlibExt.AlgebraicGeometry.AnalyticAffineCohomology
