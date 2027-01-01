/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ReplicatorPolynomialPersistence
import MathlibExt.Probability.Distributions.GaussianTail

/-!
# Tests for persistence of the random replicator polynomial

The linear case gives an exact probability from the signs of the two coefficients.
The two logarithmic rates in the general result have vanishing difference.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.ReplicatorPolynomialPersistenceWanted

namespace DomainsTest.Biology.Ecology.ReplicatorPolynomialPersistence

private lemma linear_poly (a : Fin 2 → ℝ) (x : ℝ) : replicatorPoly 1 a x = a 0 + a 1 * x := by
  simp [replicatorPoly, Fin.sum_univ_two]

private lemma linear_persistence : polyPersistence 1 = 1 / 4 := by
  let μ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
  let E := {a | ∀ x : ℝ, 0 < x → 0 < replicatorPoly 1 a x}
  have lower : Set.univ.pi (fun _ : Fin 2 => Set.Ioi (0 : ℝ)) ⊆ E := by
    intro a ha x hx
    rw [linear_poly]
    exact add_pos (ha 0 (Set.mem_univ _)) (mul_pos (ha 1 (Set.mem_univ _)) hx)
  have upper : E ⊆ Set.univ.pi (fun _ : Fin 2 => Set.Ici (0 : ℝ)) := by
    intro a ha i _
    have h (x : ℝ) (hx : 0 < x) : 0 < a 0 + a 1 * x := by
      rw [← linear_poly]; exact ha x hx
    have hsum := h 1 one_pos
    have hn (hp : 0 < -a 0 / a 1) (h₁ : a 1 ≠ 0) : False := by
      have hz := h _ hp
      rw [mul_div_cancel₀ _ h₁] at hz
      linarith
    change 0 ≤ a i
    fin_cases i
    · change 0 ≤ a 0
      by_contra! h₀
      exact hn (div_pos (neg_pos.mpr h₀) (by linarith)) (by linarith)
    · change 0 ≤ a 1
      by_contra! h₁
      exact hn (div_pos_of_neg_of_neg (by linarith) h₁) h₁.ne
  have instNull : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hc : gaussianReal 0 1 (Set.Ici 0) = 1 / 2 :=
    (measure_congr Ioi_ae_eq_Ici).symm.trans (gaussianReal_Ioi_zero one_ne_zero)
  change μ.real E = _
  apply le_antisymm
  · refine (measureReal_mono upper).trans ?_
    simp only [μ, measureReal_def, Measure.pi_pi, hc]
    norm_num
  · refine le_trans ?_ (measureReal_mono lower)
    norm_num [μ, measureReal_def, Measure.pi_pi, gaussianReal_Ioi_zero one_ne_zero]

example
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ → Ω → ℝ)
    (hGauss : IsGaussianProcess Z P)
    (hmean : ∀ t, ∫ ω, Z t ω ∂P = 0)
    (hcov : ∀ s t, covariance (Z s) (Z t) P = Real.exp (-((s - t) ^ 2 / 4)))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => Z t ω)
    (b : ℝ)
    (hb : Tendsto (fun T : ℝ => Real.log (processPersistence P Z T) / T)
      atTop (𝓝 (-b))) :
    noInternalEquilibriumProb 1 = 1 / 2 ∧
    Tendsto (fun n : ℕ => Real.log (noInternalEquilibriumProb n) /
      (Real.pi * Real.sqrt (n + 1)) - Real.log (polyPersistence n) /
      (Real.pi * Real.sqrt n)) atTop (𝓝 0) := by
  obtain ⟨h, hsign, h'⟩ :=
    replicator_polynomial_persistence_limit P Z hGauss hmean hcov hcont b hb
  constructor
  · rw [hsign, linear_persistence]
    norm_num
  · simpa using h'.sub h

end DomainsTest.Biology.Ecology.ReplicatorPolynomialPersistence
