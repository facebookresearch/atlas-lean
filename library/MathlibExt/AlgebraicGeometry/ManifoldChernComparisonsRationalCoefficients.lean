/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels

/-!
# Rational to real coefficients on smooth singular cochains

A chain group is a coproduct with one summand per simplex. Extend a rational cochain by
casting its value at `1` on each summand and extending linearly over `ℝ`. This commutes
with the coboundary because the alternating sum of faces has integer coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open scoped Simplicial

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)]

/-- The actual coefficient inclusion acts on every native simplex generator. -/
def native_rational_singular_coefficient_source : RationalCoefficientSource (n := n) (M := M) := by
  let X := smoothSingularSet (n := n) (M := M)
  let extendSummand : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) →ₛₗ[rationalRealMap]
      (ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ) :=
    { toFun f := rationalRealMap (f.hom 1) • 𝟙 _
      map_add' f g := by simp only [ModuleCat.hom_add, LinearMap.add_apply, map_add, add_smul]
      map_smul' r f := by
        change rationalRealMap (r * f.hom 1) • 𝟙 _ =
          rationalRealMap r • (rationalRealMap (f.hom 1) • 𝟙 _)
        rw [map_mul, mul_smul] }
  let extendCochain (p : ℕ) :
      ((X.chainComplex (ModuleCat.of ℚ ℚ)).X p ⟶ ModuleCat.of ℚ ℚ) →ₛₗ[rationalRealMap]
        ((X.chainComplex (ModuleCat.of ℝ ℝ)).X p ⟶ ModuleCat.of ℝ ℝ) :=
    { toFun α := Sigma.desc fun σ : X _⦋p⦌ ↦ extendSummand (X.ιChainComplex σ ≫ α)
      map_add' α β := by
        apply SSet.chainComplex_hom_ext
        intro σ
        simp only [SSet.ιChainComplex, Preadditive.comp_add, Sigma.ι_comp_desc, map_add]
      map_smul' r α := by
        apply SSet.chainComplex_hom_ext
        intro σ
        simp only [SSet.ιChainComplex, Linear.comp_smul, Sigma.ι_comp_desc, map_smulₛₗ] }
  have onSummand (p : ℕ) (α : (X.chainComplex (ModuleCat.of ℚ ℚ)).X p ⟶ ModuleCat.of ℚ ℚ)
      (σ : X _⦋p⦌) : X.ιChainComplex σ ≫ extendCochain p α =
        extendSummand (X.ιChainComplex σ ≫ α) := Sigma.ι_comp_desc _ _
  refine ⟨CochainComplex.ofHom (fun p ↦
    ModuleCat.semilinearMapAddEquiv rationalRealMap _ _ (extendCochain p)) ?_, ?_⟩
  · intro p
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ?_)
    change (X.chainComplex (ModuleCat.of ℚ ℚ)).X p ⟶ ModuleCat.of ℚ ℚ at α
    symm
    change (X.chainComplex (ModuleCat.of ℝ ℝ)).d (p + 1) p ≫ extendCochain p α =
      extendCochain (p + 1) ((X.chainComplex (ModuleCat.of ℚ ℚ)).d (p + 1) p ≫ α)
    apply SSet.chainComplex_hom_ext
    intro σ
    simp only [onSummand, SSet.ιChainComplex_d_assoc, Preadditive.sum_comp,
      Preadditive.zsmul_comp, map_sum, map_zsmul]
  · intro p α σ
    change (X.ιChainComplex σ ≫ extendCochain p α).hom 1 = _
    rw [onSummand p α σ]
    change rationalRealMap (smoothCochainValue (n := n) ℚ p α σ) * 1 = _
    exact mul_one _
