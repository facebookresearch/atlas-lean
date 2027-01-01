/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HeightOneMultipleZetaLaurentLinearCoeff

/-!
# Tests for the linear Laurent coefficient of height one multiple zeta functions

For $\operatorname{Re}(s) > 1$, the depth-one series equals Riemann's zeta function.
The specialization gives at most a simple pole at $s = 1$.
The order-zero endpoint of the beta-kernel expansion has sum one.
-/

open MetaMathlibExt

example : ∃ c : ℂ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧
    (∀ᶠ s in nhdsWithin (1 : ℂ) {s | 1 < s.re}, riemannZeta s = c / (s - 1) + F s) ∧
    -deriv F 1 = (∫ r in (0 : ℝ)..1,
      (1 - (r : ℂ)) * multipleHurwitzZeta r 3 - multipleHurwitzZeta r 2) -
      iteratedDeriv 2 (fun z : ℂ => (Complex.Gamma (z + 1))⁻¹) 0 / 2 := by
  obtain ⟨c, F, ha, he, hd⟩ := heightOneMultipleZeta_laurent_linear_coeff 1 le_rfl
  refine ⟨c 0, F, ha, ?_, ?_⟩
  · filter_upwards [he, self_mem_nhdsWithin] with s hs hsr
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsr]
    simpa [heightOneMultipleZeta_zero, Complex.cpow_neg, one_div] using hs
  · norm_num [Nat.factorial] at hd
    exact hd

example (p : ℕ) : HasSum (fun n : ℕ =>
    ((HeightOneMultipleZeta.harmonicCoeff n p / ((n + 1) * (n + 1 + 1)) : ℝ) : ℂ)) 1 := by
  simpa only [Complex.ofReal_one, sub_self, multipleHurwitzZeta_zero] using
    HeightOneMultipleZeta.hasSum_kernel (x := 1) (by simp) p
