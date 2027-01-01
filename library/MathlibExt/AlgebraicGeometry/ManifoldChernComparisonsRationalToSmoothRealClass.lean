/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsContinuousSmoothCochains
import MathlibExt.AlgebraicTopology.LinearChains

/-!
# Rational classes are determined by their real restrictions to smooth simplices

Let `M` be a smooth manifold, Hausdorff and second countable. Restrict a rational singular
cohomology class of `M` to smooth simplices and include its coefficients into `ℝ`. This is an
injective map (`native_rational_to_smooth_real_class_injective`).

Restricting to smooth simplices is a quasi-isomorphism, so only the change of coefficients is
left. The inclusion of `ℚ` into `ℝ` has a rational-linear left inverse `ρ`. Composing a real
cochain with the inclusion of the rational chains into the real chains and with `ρ` gives a
rational cochain. This is a map of cochain complexes and a left inverse of the change of
coefficients (`isSplitMono_coefficientMap`), which is therefore injective on cohomology.
-/

public noncomputable section

open CategoryTheory
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open scoped Manifold ContDiff Simplicial

/-- Real vector spaces viewed as rational vector spaces. -/
private abbrev res : ModuleCat.{0} ℝ ⥤ ModuleCat.{0} ℚ := ModuleCat.restrictScalars rationalRealMap

/-- The inclusion of `ℚ` into `ℝ`, as a rational-linear map. -/
private def rationalInclusion : ModuleCat.of ℚ ℚ ⟶ res.obj (ModuleCat.of ℝ ℝ) :=
  ModuleCat.ofHom (Y := res.obj (ModuleCat.of ℝ ℝ)) (Algebra.linearMap ℚ ℝ)

/-- The inclusion of the rational chains of a simplicial set into its real chains, as a map of
complexes of rational vector spaces. -/
private def chainsInclusion (X : SSet.{0}) : X.chainComplex (ModuleCat.of ℚ ℚ) ⟶
    (res.mapHomologicalComplex (.down ℕ)).obj (X.chainComplex (ModuleCat.of ℝ ℝ)) :=
  ((SSet.chainComplexFunctor _).map rationalInclusion).app X ≫
    (SSet.chainComplexFunctorObjCompMapIso res (ModuleCat.of ℝ ℝ)).inv.app X

/-- On the summand of a simplex, the inclusion of chains is the inclusion of the coefficients. -/
private lemma ι_chainsInclusion_f (X : SSet.{0}) {p : ℕ} (σ : X _⦋p⦌) :
    X.ιChainComplex σ ≫ (chainsInclusion X).f p =
      rationalInclusion ≫ res.map (X.ιChainComplex σ) := by
  rw [chainsInclusion, HomologicalComplex.comp_f, SSet.ιChainComplex_coefficientMap_f_assoc,
    ← X.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f res σ, Category.assoc,
    ← HomologicalComplex.comp_f, Iso.hom_inv_id_app]
  exact congrArg (rationalInclusion ≫ ·) (Category.comp_id _)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- The change of coefficients on cochains has a left inverse, which applies a rational-linear
retraction of `ℝ` onto `ℚ` to the value on each simplex. -/
private theorem isSplitMono_coefficientMap [SmoothSingularSource (n := n) (M := M)]
    (S : RationalCoefficientSource (n := n) (M := M)) : IsSplitMono S.map := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  let X := smoothSingularSet (n := n) (M := M)
  let ρ' : res.obj (ModuleCat.of ℝ ℝ) ⟶ ModuleCat.of ℚ ℚ :=
    ModuleCat.ofHom (X := res.obj (ModuleCat.of ℝ ℝ)) ρ
  let r (p : ℕ) : ((X.chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶ ModuleCat.of ℝ ℝ) →+
      ((X.chainComplex (ModuleCat.of ℚ ℚ)).X p ⟶ ModuleCat.of ℚ ℚ) :=
    .mk' (fun α ↦ (chainsInclusion X).f p ≫ res.map α ≫ ρ') fun α β ↦ by
      rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  have hd (p : ℕ) (α : (X.chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶ ModuleCat.of ℝ ℝ) :
      (X.chainComplex (ModuleCat.of ℚ ℚ)).d (p + 1) p ≫ r p α =
        r (p + 1) ((X.chainComplex (ModuleCat.of ℝ ℝ)).d (p + 1) p ≫ α) := by
    simp only [r, AddMonoidHom.mk'_apply, Functor.map_comp, Category.assoc]
    exact ((chainsInclusion X).comm_assoc (p + 1) p _).symm
  have hS (p : ℕ) (α : (X.chainComplex (ModuleCat.of ℚ ℚ)).X p ⟶ ModuleCat.of ℚ ℚ) :
      r p ((S.map.f p).hom α) = α := by
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    simp only [r, AddMonoidHom.mk'_apply, reassoc_of% ι_chainsInclusion_f]
    ext
    change ρ ((X.ιChainComplex σ ≫ (S.map.f p).hom α).hom (algebraMap ℚ ℝ 1)) = _
    rw [map_one]
    exact (congrArg ρ (S.normalized p α σ)).trans (LinearMap.congr_fun hρ _)
  exact ⟨⟨CochainComplex.ofHom (fun p ↦ ModuleCat.ofHom
    (X := (restrictedRealCochains (n := n) (M := M)).X p) (r p).toRatLinearMap)
      fun p ↦ ModuleCat.hom_ext (LinearMap.ext (hd p)),
    HomologicalComplex.hom_ext _ _ fun p ↦ ModuleCat.hom_ext (LinearMap.ext (hS p))⟩⟩

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [SmoothSingularSource (n := n) (M := M)]

/-- This actual coefficient/smooth-restriction cohomology map is injective. -/
theorem native_rational_to_smooth_real_class_injective [T2Space M] [SecondCountableTopology M]
    (S : RationalCoefficientSource (n := n) (M := M)) (p : ℕ) :
  Function.Injective (rationalToSmoothRealClass S p).hom := by
  have := native_continuous_smooth_cochains_quasiIso (n := n) (M := M) ℚ
  have := isSplitMono_coefficientMap S
  have : Mono (HomologicalComplex.homologyMap S.map p) :=
    inferInstanceAs (Mono ((HomologicalComplex.homologyFunctor _ _ p).map S.map))
  have : Mono (smoothRationalClassMap S p) := mono_comp _ _
  exact (ModuleCat.mono_iff_injective _).1
    (mono_comp (HomologicalComplex.homologyMap (continuousToSmoothCochains ℚ) p) _)

end
