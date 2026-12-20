/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.FineMapping
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional posterior association

The conditional posterior for two diseases, its independence from the positive disease-1
Bayes factor, strict monotonicity in the positive disease-2 Bayes factor, and evidence
thresholds for positive normalized priors and independent-data product Bayes factors.

Source: S. Onengut-Gumuscu, W.-M. Chen, O. Burren et al., "Fine mapping of type 1 diabetes
susceptibility loci and evidence for colocalization of causal variants with lymphoid gene
enhancers", Nature Genetics 47 (2015), Online Methods, "Evidence for T1D association
conditional on genome-wide significant association in another autoimmune disease",
https://doi.org/10.1038/ng.3245.
-/

@[expose] public section

namespace WantedExt.Biology.ConditionalAssociationWanted

open MathlibExt.Biology.StatisticalGenetics.FineMapping

/-- Let `e i = normalizedWeightedEvidence π BF i`. The conditional posterior is
`e 3 / (e 1 + e 3)`: the weight for both diseases divided by the combined weight for disease 1
only and both diseases. The indices `0, 1, 2, 3` denote neither disease, disease 1 only, disease 2
only, and both diseases, respectively. -/
noncomputable def conditionalPosterior (π BF : Fin 4 → ℝ) : ℝ :=
  normalizedWeightedEvidence π BF 3 /
    (normalizedWeightedEvidence π BF 1 + normalizedWeightedEvidence π BF 3)

private theorem posterior_formula (π BF : Fin 4 → ℝ)
    (hπ : ∀ h, 0 < π h) (hπ_sum : ∑ h, π h = 1)
    (h_null : BF 0 = 1) (hφ1 : 0 < BF 1) (hφ2 : 0 < BF 2)
    (h_independent : BF 3 = BF 1 * BF 2) :
    conditionalPosterior π BF = π 3 * BF 2 / (π 1 + π 3 * BF 2) := by
  have hBF : ∀ h, 0 < BF h := by
    intro h
    fin_cases h
    · change 0 < BF 0
      rw [h_null]
      exact zero_lt_one
    · exact hφ1
    · exact hφ2
    · change 0 < BF 3
      rw [h_independent]
      exact mul_pos hφ1 hφ2
  have hd := PriorWeights.evidence_pos
    (⟨π, fun h => (hπ h).le, hπ_sum⟩ : PriorWeights (Fin 4)) hBF
  unfold conditionalPosterior normalizedWeightedEvidence
  rw [← add_div, div_div_div_cancel_right₀ hd.ne', h_independent]
  calc
    π 3 * (BF 1 * BF 2) / (π 1 * BF 1 + π 3 * (BF 1 * BF 2)) =
        (π 3 * BF 2) * BF 1 / ((π 1 + π 3 * BF 2) * BF 1) := by
          congr 1 <;> ring
    _ = π 3 * BF 2 / (π 1 + π 3 * BF 2) := mul_div_mul_right _ _ hφ1.ne'

/-- For one SNP, positive normalized priors and positive disease-specific Bayes factors,
the posterior of disease 2 conditional on disease 1 is `π₁₂ φ₂ / (π₁ + π₁₂ φ₂)`.
It is independent of the positive disease-1 Bayes factor, strictly increasing in the
positive disease-2 Bayes factor, and exceeds `τ ∈ (0, 1)` exactly when
`φ₂ > (τ / (1 - τ)) * (π₁ / π₁₂)`. For `π₁ = π₂ = 10⁻⁴` and `π₁₂ = 10⁻⁵`,
it exceeds `0.9` exactly when `φ₂ > 90`.

Bayes factors favor association and use each disease's data alone; `wakefieldABF` is
one example. Independent case–control data sets with no shared controls are represented
by `h_independent`, the product Bayes factor for association with both diseases.

The cited Online Methods give the independent-data Bayes factors and the conditional ratio
`PP₁₂ / (PP₁ + PP₁₂)`. The monotonicity and Bayes-factor thresholds stated here are algebraic
consequences.

Source: S. Onengut-Gumuscu, W.-M. Chen, O. Burren et al., "Fine mapping of type 1 diabetes
susceptibility loci and evidence for colocalization of causal variants with lymphoid gene
enhancers", Nature Genetics 47 (2015), Online Methods, "Evidence for T1D association
conditional on genome-wide significant association in another autoimmune disease",
https://doi.org/10.1038/ng.3245. -/
public theorem conditionalPosterior_eq (π BF : Fin 4 → ℝ)
    (hπ : ∀ h, 0 < π h) (hπ_sum : ∑ h, π h = 1)
    (h_null : BF 0 = 1) (hφ1 : 0 < BF 1) (hφ2 : 0 < BF 2)
    (h_independent : BF 3 = BF 1 * BF 2) :
    conditionalPosterior π BF = π 3 * BF 2 / (π 1 + π 3 * BF 2) ∧
    (∀ φ1' : ℝ, 0 < φ1' →
      conditionalPosterior π ![1, φ1', BF 2, φ1' * BF 2] = conditionalPosterior π BF) ∧
    StrictMonoOn
      (fun φ2 : ℝ => conditionalPosterior π ![1, BF 1, φ2, BF 1 * φ2]) (Set.Ioi 0) ∧
    (∀ τ : ℝ, 0 < τ → τ < 1 →
      (τ < conditionalPosterior π BF ↔ τ / (1 - τ) * (π 1 / π 3) < BF 2)) ∧
    (π 1 = 1 / 10000 → π 2 = 1 / 10000 → π 3 = 1 / 100000 →
      ((9 : ℝ) / 10 < conditionalPosterior π BF ↔ 90 < BF 2))
    := by
  have heq := posterior_formula π BF hπ hπ_sum h_null hφ1 hφ2 h_independent
  have hthreshold : ∀ τ : ℝ, 0 < τ → τ < 1 →
      (τ < conditionalPosterior π BF ↔ τ / (1 - τ) * (π 1 / π 3) < BF 2) := by
    intro τ _hτ hτ1
    rw [heq, lt_div_iff₀ (add_pos (hπ 1) (mul_pos (hπ 3) hφ2)),
      div_mul_div_comm, div_lt_iff₀ (mul_pos (sub_pos.mpr hτ1) (hπ 3))]
    constructor <;> intro h <;> nlinarith
  refine ⟨heq, ?_, ?_, hthreshold, ?_⟩
  · intro φ1' hφ1'
    rw [posterior_formula π ![1, φ1', BF 2, φ1' * BF 2] hπ hπ_sum
      (by simp) (by simpa using hφ1') (by simpa using hφ2) (by simp), heq]
    simp
  · intro a ha b hb hab
    change conditionalPosterior π ![1, BF 1, a, BF 1 * a] <
      conditionalPosterior π ![1, BF 1, b, BF 1 * b]
    rw [posterior_formula π ![1, BF 1, a, BF 1 * a] hπ hπ_sum
      (by simp) (by simpa using hφ1) (by simpa using ha) (by simp),
      posterior_formula π ![1, BF 1, b, BF 1 * b] hπ hπ_sum
        (by simp) (by simpa using hφ1) (by simpa using hb) (by simp)]
    change π 3 * a / (π 1 + π 3 * a) < π 3 * b / (π 1 + π 3 * b)
    apply (div_lt_div_iff₀ (add_pos (hπ 1) (mul_pos (hπ 3) ha))
      (add_pos (hπ 1) (mul_pos (hπ 3) hb))).2
    nlinarith [mul_pos (hπ 1) (mul_pos (hπ 3) (sub_pos.mpr hab))]
  · intro h1 _h2 h3
    have ht := hthreshold (9 / 10) (by norm_num) (by norm_num)
    norm_num [h1, h3] at ht
    exact ht

end WantedExt.Biology.ConditionalAssociationWanted
