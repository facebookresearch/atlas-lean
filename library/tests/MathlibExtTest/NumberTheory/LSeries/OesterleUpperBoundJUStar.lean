/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleUpperBoundJUStar

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleUpperBoundJUStar`. -/

namespace OesterleUpperBoundJUStarTest

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity
open scoped LSeries.notation

#check @MetaMathlibExt.OesterleFundamentalIdentity.norm_oesterleIntegral_le_closingAlphaFive

/-- With `α₁ = (∑_{q ∈ Q_d^{réd}} a(q)^{-1}) / ∏_{p ∈ P(d)} (1 + 1/p)`, (3.5.1) holds with
equality, so the bound applies with this `α₁`. -/
example {d : ℤ}
    (hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    {M : ℝ} (hM : 0 < M) {U : ℝ} (hU : 1 ≤ U) {σ : ℝ} (hσ : 1 < σ) (ψ g : ℕ → ℂ)
    (hψ : ∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n)
    (hg : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
      (reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
        reducedFormsCoeffs (reducedFormsOfDiscriminant (-d))) n) :
    let P₀ := ∏ p ∈ d.natAbs.primeFactors.erase (d.natAbs.primeFactors.sup id), (1 + 1 / (p : ℝ))
    let S := ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹
    ‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ + 1 / 2)‖ ≤
      2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) *
        (S / P₀ + M / 72 / (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) *
            (gaussClassNumber (-d) / √U) * (|Real.log (d * M / U)| + 3) ^ 4 +
          4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) /
            (2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ)) * (gaussClassNumber (-d) / √(d : ℝ))) *
        gaussClassNumber (-d) * P₀ := by
  intro P₀ S
  have hP₀ : 0 < P₀ := Finset.prod_pos fun p _ => by positivity
  exact norm_oesterleIntegral_le_closingAlphaFive hD hM hU hσ ψ g hψ hg
    (le_of_eq (div_mul_cancel₀ S hP₀.ne').symm)

open MetaMathlibExt.OesterleFundamentalIdentity in
#check @exists_norm_oesterleIntegral_le_closingAlphaFive_of_oesterleU

end OesterleUpperBoundJUStarTest
