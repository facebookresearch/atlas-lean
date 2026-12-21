/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.FittedResidualIndependence
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residual variation intolerance score

Studentized OLS residuals and their orthogonality to total coding-variant burden.

Source: S. Petrovski, Q. Wang, E. L. Heinzen, A. S. Allen, and D. B. Goldstein,
"Genic Intolerance to Functional Variation and the Interpretation of Personal Genomes",
PLoS Genetics 9 (2013), e1003709, https://doi.org/10.1371/journal.pgen.1003709.
-/

@[expose] public section

namespace WantedExt.Biology.ResidualVariationIntoleranceScoreWanted

open Matrix
open MathlibExt.Probability.Statistics.LinearModel

/-- Common missense, nonsense, or splice single-nucleotide variants among the supplied
protein-coding variants, using the strict minor-allele-frequency cutoff `ρ`. -/
noncomputable def commonFunctionalVariants (V : Type*) (variants : Finset V)
    (singleNucleotide missense nonsense splice : V → Bool) (maf : V → ℝ) (ρ : ℝ) :
    Finset V := by
  classical
  exact variants.filter fun v => singleNucleotide v = true ∧
    (missense v || nonsense v || splice v) = true ∧ ρ < maf v

/-- Pearson's sample correlation of `x` and `y` over `G` observations,
$r(x, y) = \sum_g (x_g - \bar x)(y_g - \bar y) \big/ \big(\sqrt{\sum_g (x_g - \bar x)^2}\,\sqrt{\sum_g (y_g - \bar y)^2}\big)$,
where $\bar x = G^{-1} \sum_g x_g$ and $\bar y = G^{-1} \sum_g y_g$. The value is $0$ when either
centered sum of squares is zero; the ordinary correlation interpretation requires both to be positive. -/
noncomputable def sampleCorrelation (G : ℕ) (x y : Fin G → ℝ) : ℝ :=
  let x₀ := fun g => x g - (∑ i, x i) / (G : ℝ)
  let y₀ := fun g => y g - (∑ i, y i) / (G : ℝ)
  (∑ g, x₀ g * y₀ g) /
    (Real.sqrt (∑ g, x₀ g ^ 2) * Real.sqrt (∑ g, y₀ g ^ 2))

private theorem orthogonal (G : ℕ) (r w : Fin G → ℝ)
    (h : ∀ t : ℝ, (∑ g, r g ^ 2) ≤ ∑ g, (r g - t * w g) ^ 2) :
    (∑ g, w g * r g) = 0 := by
  have hmin : IsLocalMin (fun t : ℝ => ∑ g, (r g - t * w g) ^ 2) 0 :=
    Filter.Eventually.of_forall fun t => by simpa using h t
  have hd : HasDerivAt (fun t : ℝ => ∑ g, (r g - t * w g) ^ 2)
      (∑ g, 2 * r g * (-w g)) 0 := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun g _ =>
      ((hasDerivAt_const (0 : ℝ) (r g)).sub
        ((hasDerivAt_id (0 : ℝ)).mul_const (w g))).pow 2) using 1 <;> simp
  have he := hmin.hasDerivAt_eq_zero hd
  have hs : (∑ g, 2 * r g * (-w g)) = -2 * ∑ g, w g * r g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs] at he
  linarith

/-- Residual variation intolerance scoring for a finite population sequencing sample.
`codingVariants g` contains all observed protein-coding variants of gene `g`, including
synonymous variants at every frequency; the Boolean annotations identify single-nucleotide,
missense, nonsense, and splice variants. `X` counts all coding variants, while `Y` counts
common functional single-nucleotide variants at MAF strictly greater than `ρ`.

The fitted intercept and slope `β 0` and `β 1` minimize the residual sum of squares (`hfit`).
The raw residuals sum to zero and are orthogonal to total variant burden, including for a
rank-deficient fit. Their sample correlation with burden is zero whenever both sample
variances are nonzero. For the full-rank design with rows `[1, X g]`, the coefficients agree
with `olsEstimator`; leverage is the diagonal of the same design's `hatMatrix`, and the
residual standard deviation is `sqrt (RSS / (G - 2))`. The score is uniquely specified by
studentization. At a positive standardizing denominator, zero, negative, and positive scores
mean respectively the fitted genome-wide average, less, and more common functional variation
at the gene's total burden. Negative scores are interpreted biologically as intolerance,
typically reflecting purifying selection; this interpretation is not a causal implication.

Full rank is required only for the inverse-based estimator and leverage representation.
The studentized formula uses totalized real division outside its ordinary domain; its sign
interpretation requires a positive denominator. Neither Gaussian errors nor independence
are assumed.

Source: S. Petrovski, Q. Wang, E. L. Heinzen, A. S. Allen, and D. B. Goldstein,
"Genic Intolerance to Functional Variation and the Interpretation of Personal Genomes",
PLoS Genetics 9 (2013), e1003709, https://doi.org/10.1371/journal.pgen.1003709. -/
public theorem residual_variation_intolerance_score (G : ℕ) (V : Type*)
    (codingVariants : Fin G → Finset V)
    (singleNucleotide missense nonsense splice : V → Bool) (maf : V → ℝ) (ρ : ℝ)
    (β : Fin 2 → ℝ)
    (hfit :
      let X := fun g => ((codingVariants g).card : ℝ)
      let Y := fun g => ((commonFunctionalVariants V (codingVariants g)
        singleNucleotide missense nonsense splice maf ρ).card : ℝ)
      ∀ γ : Fin 2 → ℝ,
        (∑ g, (Y g - β 0 - β 1 * X g) ^ 2) ≤
          ∑ g, (Y g - γ 0 - γ 1 * X g) ^ 2) :
    let X := fun g => ((codingVariants g).card : ℝ)
    let Y := fun g => ((commonFunctionalVariants V (codingVariants g)
      singleNucleotide missense nonsense splice maf ρ).card : ℝ)
    let A : Matrix (Fin G) (Fin 2) ℝ := fun g => ![1, X g]
    let fitted := fun g => β 0 + β 1 * X g
    let r := fun g => Y g - β 0 - β 1 * X g
    let X₀ := fun g => X g - (∑ i, X i) / (G : ℝ)
    let r₀ := fun g => r g - (∑ i, r i) / (G : ℝ)
    (∑ g, r g) = 0 ∧
    (∑ g, X g * r g) = 0 ∧
    (0 < (∑ g, X₀ g ^ 2) → 0 < (∑ g, r₀ g ^ 2) →
      sampleCorrelation G r X = 0) ∧
    (IsUnit (Aᵀ * A) →
      β = olsEstimator A Y ∧
      fitted = hatMatrix A *ᵥ Y ∧
      let σ := Real.sqrt ((∑ g, r g ^ 2) / ((G : ℝ) - 2))
      let d := fun g => σ * Real.sqrt (1 - hatMatrix A g g)
      ∃! S : Fin G → ℝ,
        (∀ g, S g = r g / d g) ∧
        (∀ g, 0 < d g →
          (S g = 0 ↔ Y g = fitted g) ∧
          (S g < 0 ↔ Y g < fitted g) ∧
          (0 < S g ↔ fitted g < Y g)))
    := by
  classical
  let X := fun g => ((codingVariants g).card : ℝ)
  let Y := fun g => ((commonFunctionalVariants V (codingVariants g)
    singleNucleotide missense nonsense splice maf ρ).card : ℝ)
  let A : Matrix (Fin G) (Fin 2) ℝ := fun g => ![1, X g]
  let fitted := fun g => β 0 + β 1 * X g
  let r := fun g => Y g - β 0 - β 1 * X g
  change ∀ γ : Fin 2 → ℝ, (∑ g, r g ^ 2) ≤
    ∑ g, (Y g - γ 0 - γ 1 * X g) ^ 2 at hfit
  have hr : (∑ g, r g) = 0 := by
    have h := orthogonal G r (fun _ => 1) fun t => by
      convert hfit ![β 0 + t, β 1] using 1
      apply Finset.sum_congr rfl
      intro g _
      dsimp [r]
      ring
    simpa using h
  have hx : (∑ g, X g * r g) = 0 := by
    apply orthogonal G r X
    intro t
    convert hfit ![β 0, β 1 + t] using 1
    apply Finset.sum_congr rfl
    intro g _
    dsimp [r]
    ring
  refine ⟨hr, hx, ?_, ?_⟩
  · intro _ _
    change sampleCorrelation G r X = 0
    unfold sampleCorrelation
    simp only [hr, zero_div, sub_zero]
    have hn : (∑ g, r g * (X g - (∑ i, X i) / (G : ℝ))) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hr, zero_mul, sub_zero]
      simpa only [mul_comm] using hx
    rw [hn, zero_div]
  · intro hA
    change IsUnit (Aᵀ * A) at hA
    have hrow : ∀ g, (A *ᵥ β) g = fitted g := by
      intro g
      simp [A, fitted, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    have hn : Aᵀ *ᵥ r = 0 := by
      funext j
      fin_cases j
      · change (∑ g, 1 * r g) = 0
        simpa using hr
      · change (∑ g, X g * r g) = 0
        exact hx
    have hy : Y = A *ᵥ β + r := by
      funext g
      simp only [Pi.add_apply, hrow]
      dsimp [Y, fitted, r]
      ring
    have hnormal : (Aᵀ * A) *ᵥ β = Aᵀ *ᵥ Y := by
      rw [hy, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, hn, add_zero]
    have hβ : β = olsEstimator A Y := by
      apply Matrix.mulVec_injective_of_isUnit hA
      rw [hnormal, olsEstimator, olsMatrix_eq,
        ← Matrix.mulVec_mulVec Y ((Aᵀ * A)⁻¹) Aᵀ, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
        Matrix.one_mulVec]
    refine ⟨hβ, ?_, ?_⟩
    · change fitted = hatMatrix A *ᵥ Y
      calc fitted = A *ᵥ β := funext fun g => (hrow g).symm
        _ = A *ᵥ olsEstimator A Y := by rw [hβ]
        _ = hatMatrix A *ᵥ Y := fitted_eq_hatMatrix_mulVec A Y
    · let σ := Real.sqrt ((∑ g, r g ^ 2) / ((G : ℝ) - 2))
      let d := fun g => σ * Real.sqrt (1 - hatMatrix A g g)
      change ∃! S : Fin G → ℝ, (∀ g, S g = r g / d g) ∧
        (∀ g, 0 < d g → (S g = 0 ↔ Y g = fitted g) ∧
          (S g < 0 ↔ Y g < fitted g) ∧ (0 < S g ↔ fitted g < Y g))
      refine ⟨fun g => r g / d g, ⟨fun _ => rfl, ?_⟩, ?_⟩
      · intro g hd
        have he : r g = Y g - fitted g := by dsimp [r, fitted]; ring
        dsimp only
        rw [he, div_eq_zero_iff, div_lt_iff₀ hd, lt_div_iff₀ hd]
        simp only [ne_of_gt hd, or_false, zero_mul]
        exact ⟨sub_eq_zero, sub_lt_zero, sub_pos⟩
      · intro S hS
        exact funext hS.1

end WantedExt.Biology.ResidualVariationIntoleranceScoreWanted
