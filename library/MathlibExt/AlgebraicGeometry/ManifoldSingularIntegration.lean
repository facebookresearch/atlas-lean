/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
import MathlibExt.AlgebraicGeometry.SmoothSimplexStokes

/-!
# Smooth singular integration

On a smooth real manifold with `ExteriorTheory`,
there is a cochain map from the real de Rham complex to the smooth singular
cochains. In each degree its value on a smooth simplex is the parameter
integral of the given global smooth form. Stokes' formula on each generator
gives the cochain equation for the differential dual to the alternating face map.

For the classical integration map, see John M. Lee, *Introduction to Smooth Manifolds*,
2nd ed., Springer, 2013, Chapter 18 (not read; unverified).
-/

public noncomputable section

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.ManifoldSingularCohomologyModels
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

open CategoryTheory.Limits MeasureTheory
open scoped Simplicial

private def simplexIntegral [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [SmoothSingularSource (n := n) (M := M)] {p : ℕ}
    (σ : (smoothSingularSet (n := n) (M := M)) _⦋p⦌) :
    GlobalForms ℝ (Coordinates n) M p →ₗ[ℝ] ℝ where
  toFun α := integrateSmoothSimplex (n := n) p α σ
  map_add' α β := by
    simp only [integrateSmoothSimplex_eq]
    let s := Classical.choice σ.property
    let v : Fin p → SimplexCoordinates p := fun i => EuclideanSpace.single i 1
    exact integral_add (s.integrableOn_parameterForm α v) (s.integrableOn_parameterForm β v)
  map_smul' c α := by
    simp only [integrateSmoothSimplex_eq]
    exact integral_smul c (fun x => (Classical.choice σ.property).parameterForm α x
      (fun i => EuclideanSpace.single i 1))

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [SmoothSingularSource (n := n) (M := M)]

/-- Native parameter integration defines the fixed all-degree singular cochain map. -/
def native_smooth_singular_integration : SingularIntegrationSource (n := n) (M := M) := by
  letI := native_smooth_singular_source (n := n) (M := M)
  let X := smoothSingularSet (n := n) (M := M)
  let R := ModuleCat.of ℝ ℝ
  let integrate (p : ℕ) : GlobalForms ℝ (Coordinates n) M p →ₗ[ℝ]
      ((X.chainComplex R).X p ⟶ R) :=
    { toFun α := Sigma.desc fun σ : X _⦋p⦌ =>
        simplexIntegral (n := n) (M := M) σ α • 𝟙 R
      map_add' α β := by
        apply SSet.chainComplex_hom_ext
        intro σ
        simp only [SSet.ιChainComplex, Preadditive.comp_add, Sigma.ι_comp_desc, map_add, add_smul]
      map_smul' c α := by
        apply SSet.chainComplex_hom_ext
        intro σ
        simp only [SSet.ιChainComplex, Linear.comp_smul, Sigma.ι_comp_desc, map_smul,
          RingHom.id_apply, smul_smul, smul_eq_mul] }
  have eval (p : ℕ) (α : GlobalForms ℝ (Coordinates n) M p) (σ : X _⦋p⦌) :
      (X.ιChainComplex σ ≫ integrate p α).hom 1 = integrateSmoothSimplex (n := n) p α σ := by
    change (Sigma.ι (fun _ : X _⦋p⦌ => R) σ ≫ Sigma.desc _).hom 1 = _
    rw [Sigma.ι_comp_desc]
    exact mul_one _
  refine ⟨CochainComplex.ofHom (fun p => ModuleCat.ofHom (integrate p)) ?_, eval⟩
  intro p
  refine ModuleCat.hom_ext (LinearMap.ext fun α => ?_)
  change GlobalForms ℝ (Coordinates n) M p at α
  change (X.chainComplex R).d (p + 1) p ≫ integrate p α =
    integrate (p + 1) (((realDeRhamComplex (n := n) (M := M)).d p (p + 1)).hom α)
  simp only [realDeRhamComplex, CochainComplex.of_d]
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (X.ιChainComplex σ ≫ (X.chainComplex R).d (p + 1) p ≫ integrate p α).hom 1 =
    (X.ιChainComplex σ ≫ integrate (p + 1) (d ℝ (Coordinates n) M p α)).hom 1
  rw [eval, integrateSmoothSimplex_d, SSet.ιChainComplex_d_assoc]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, eval]
  rfl
