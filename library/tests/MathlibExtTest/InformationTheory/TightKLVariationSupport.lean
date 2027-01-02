/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TightKLVariationSupport
import Mathlib.Tactic.NormNum

open scoped BigOperators
open MathlibExt.InformationTheory (bernoulliMass)
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

-- At slope ln 2 the two contacting likelihood ratios are ln 2 and 2 ln 2.
example {α : Type*} [Fintype α] (P Q : α → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (hac : ∀ i, Q i = 0 → P i = 0)
    (hp1 : ∑ i, P i = 1) (hq1 : ∑ i, Q i = 1) :
    Real.log 2 * tvDist P Q + 1 + Real.log (Real.log 2) - Real.log 2 ≤
      ∑ i, P i * Real.log (P i / Q i) := by
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := InformationTheory.tight_kl_variation_support (Real.log 2) hs P Q hp hq hac hp1 hq1
  simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ)-1 = 1 by norm_num, div_one] using h

-- At slope s = ln 2 (so a = s), the Bernoulli pair satisfies 0 < q < p < 1, its variation is
-- p - q, and its divergence equals the affine bound evaluated at that variation.
example :
    let s := Real.log 2
    let q := (1-s)/s
    let p := (s+s)*q
    0 < q ∧ q < p ∧ p < 1 ∧
    tvDist (bernoulliMass p) (bernoulliMass q) = p-q ∧
    ∑ i, bernoulliMass p i * Real.log (bernoulliMass p i / bernoulliMass q i) =
      s * (p-q) + 1 + Real.log s - s := by
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := InformationTheory.tight_kl_variation_support_attained (Real.log 2) hs
  simp only [Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show (2 : ℝ)-1 = 1 by norm_num, div_one] at h
  obtain ⟨h0, hlt, h1, htv, heq⟩ := h
  exact ⟨h0, hlt, h1, htv, htv ▸ heq⟩

-- Both zero-mass cases: P = (1,0,0) and Q = (1/2,1/2,0) have a coordinate with P = 0 < Q and one
-- with P = Q = 0. Here TV = 1/2 and KL = log 2, and the bound applies at every slope.
example (s : ℝ) (hs : 0 < s) :
    let P : Fin 3 → ℝ := ![1, 0, 0]
    let Q : Fin 3 → ℝ := ![1/2, 1/2, 0]
    tvDist P Q = 1/2 ∧ ∑ i, P i * Real.log (P i / Q i) = Real.log 2 ∧
    s * (1/2) + 1 + Real.log (s / (Real.exp s - 1)) - s / (Real.exp s - 1) ≤ Real.log 2 := by
  intro P Q
  have htv : tvDist P Q = 1/2 := by
    rw [tvDist_eq_sum_abs_sub_div_two]; simp [P, Q, Fin.sum_univ_three]; norm_num
  have hkl : ∑ i, P i * Real.log (P i / Q i) = Real.log 2 := by
    simp [P, Q, Fin.sum_univ_three]
  have hb := InformationTheory.tight_kl_variation_support s hs P Q
    (by intro i; fin_cases i <;> simp [P]) (by intro i; fin_cases i <;> simp [Q])
    (by intro i; fin_cases i <;> simp [P, Q])
    (by simp [P, Fin.sum_univ_three]) (by simp [Q, Fin.sum_univ_three]; norm_num)
  refine ⟨htv, hkl, ?_⟩
  simpa only [htv, hkl] using hb
