/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.VirusLyticAggressivenessExtinctionProbabilityMono

/-!
# Tests of the virus extinction probability
-/

namespace DomainsTest.Biology.CancerGenomics.VirusLyticAggressivenessExtinctionProbabilityMono

open WantedExt.Biology.VirusLyticAggressivenessWanted
open scoped ENNReal NNReal

private lemma pure_mean (a : ℕ) : (∑' k : ℕ, (k : ℝ≥0∞) * PMF.pure a k) < ⊤ := by
  rw [tsum_eq_single a]
  · simp
  · intro k hk
    simp [PMF.pure_apply, hk]

private lemma pure_burst_tail (a k : ℕ) :
    (∑' j : ℕ, if k ≤ j then PMF.pure a j else 0) = if k ≤ a then 1 else 0 := by
  rw [tsum_eq_single a]
  · simp
  · intro j hj
    simp [PMF.pure_apply, hj]

example (P₁ P₂ : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hP₁ : IsVirusKernel (PMF.pure 2) (PMF.pure 1) 1 P₁)
    (hP₂ : IsVirusKernel (PMF.pure 2) (PMF.pure 2) 2 P₂) :
    extinctionProbability 1 P₁ (2, 1) ≤ extinctionProbability 2 P₂ (2, 1) := by
  have htail (k : ℕ) :
      (∑' j : ℕ, if k ≤ j then PMF.pure 1 j else 0) ≤
        ∑' j : ℕ, if k ≤ j then PMF.pure 2 j else 0 := by
    rw [pure_burst_tail, pure_burst_tail]
    by_cases hk : k ≤ 1
    · have hk' : k ≤ 2 := by omega
      simp [hk, hk']
    · simp [hk]
  exact (extinctionProbability_mono (PMF.pure 2) (PMF.pure 1) (PMF.pure 2)
    (pure_mean 2) (pure_mean 1) (pure_mean 2) (by simp [PMF.pure_apply])
    (by simp [PMF.pure_apply]) (by simp [PMF.pure_apply]) 2 1 (by decide) (by decide)
    1 2 (by norm_num) htail P₁ P₂ hP₁ hP₂).1

example (p γ : PMF ℕ) (lambda : ℝ≥0) (x y : ℕ)
    (hp : (∑' k : ℕ, (k : ℝ≥0∞) * p k) < ⊤)
    (hγ : (∑' k : ℕ, (k : ℝ≥0∞) * γ k) < ⊤)
    (hp₁ : p 1 ≠ 1) (hγ₀ : γ 0 = 0) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (P₀ P : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hP₀ : IsVirusKernel p γ 0 P₀) (hP : IsVirusKernel p γ lambda P) :
    1 - extinctionProbability lambda P (x, y) ≤ 1 - extinctionProbability 0 P₀ (x, y) :=
  (extinctionProbability_mono p γ γ hp hγ hγ hp₁ hγ₀ hγ₀ x y hx hy
    0 0 le_rfl (fun _ => le_rfl) P₀ P₀ hP₀ hP₀).2 lambda P₀ P hP₀ hP

end DomainsTest.Biology.CancerGenomics.VirusLyticAggressivenessExtinctionProbabilityMono
