/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.ResolventTransform

/-! # Voiculescu's analytic R-transform -/

@[expose] public section

open MeasureTheory
open scoped Asymptotics

namespace WantedExt.Probability.FreeProbability

/-- **Voiculescu's analytic R-transform.** Let `μ` be a compactly supported probability measure on
`ℝ`. Off the real support embedded in `ℂ`, the Cauchy transform `G(z)` is the integral of
`(z - x)⁻¹`, i.e. the negative of the Stieltjes transform in the convention
`MeasureTheory.resolventTransform`. Its normalization is `G(z) = z⁻¹ + O(‖z‖⁻²)` at infinity.

An open set `U` off the support contains all sufficiently large `z`. On `U`, `G` is holomorphic
and has a holomorphic two-sided inverse `K` on a punctured disk about zero. The R-transform is
`K(w) - w⁻¹` there and extends analytically across zero. The result is a representative of that
analytic germ, with no value specified away from the disk. `_hcompact` specifies the domain of
this definition; its proof is not needed in the type of the inverse relation.

Source: Voiculescu (1986) and Voiculescu–Bercovici (1992), as presented by R. Speicher,
*Free Probability Theory* (lecture notes), arXiv:1908.08125v2, Theorem 4.12(1) and
Definition 4.13. G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random
Matrices*, authors' manuscript, Eq. (5.3.24), uses the same Cauchy sign; Definition 5.3.22
and Lemma 5.3.24 give the identity for formal series, not the analytic extension.
<https://doi.org/10.1017/CBO9780511801334> -/
public def_wanted analyticRTransform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (_hcompact : IsCompact μ.support) :
    { R : ℂ → ℂ //
      let G : ℂ → ℂ := fun z => -resolventTransform μ z
      ((fun z => G z - z⁻¹) =O[Bornology.cobounded ℂ] (fun z => ‖z‖⁻¹ ^ 2)) ∧
      ∃ (ρ δ : ℝ) (U : Set ℂ) (K : ℂ → ℂ),
        let D := Metric.ball (0 : ℂ) δ
        let D₀ := D \ {0}
        0 < ρ ∧ 0 < δ ∧ IsOpen U ∧ {z | ρ < ‖z‖} ⊆ U ∧
          U ⊆ (Complex.ofReal '' μ.support)ᶜ ∧ DifferentiableOn ℂ G U ∧
          Set.MapsTo G U D₀ ∧ Set.MapsTo K D₀ U ∧ Set.InvOn K G U D₀ ∧
          DifferentiableOn ℂ K D₀ ∧ AnalyticOnNhd ℂ R D ∧
          Set.EqOn R (fun w => K w - w⁻¹) D₀ }

end WantedExt.Probability.FreeProbability
