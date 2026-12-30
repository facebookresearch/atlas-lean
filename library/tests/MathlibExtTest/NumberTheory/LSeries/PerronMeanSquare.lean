/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.PerronMeanSquare

open MetaMathlibExt Complex Set Polynomial

-- Check the exponents at the first admissible gcd-sum moment. One polynomial works
-- simultaneously at every height and for every admissible left-edge bound.
example {F G : ℂ → ℂ} {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, ‖(a j : ℂ)‖ ≤ (n : ℝ) ^ 3)
    (hg : ∀ s : ℂ, s.re ∈ Icc (3 / 8) 4 → DifferentiableAt ℂ G s)
    (he : ∀ s : ℂ, s ≠ 1 → F s = G s / (s - 1) ^ 4)
    (hh : ∀ s : ℂ, s.re ∈ Icc (3 / 8) 4 → 1 ≤ |s.im| → ‖F s‖ ≤ 1 / |s.im| ^ (1 / 4 : ℝ))
    (hr : ∀ s : ℂ, s.re = 4 → 1 ≤ |s.im| → ‖F s‖ ≤ 1 / |s.im|)
    (heq : ∀ s : ℂ, s.re = 4 → F s = LSeries (fun n => (a n : ℂ)) s / s) :
    ∃ (P : ℝ[X]) (K : ℝ), 0 ≤ K ∧ ∀ T A : ℝ, 1 ≤ T →
      (∀ t : ℝ, |t| ≤ T ^ (20 : ℕ) →
        ‖F ((3 / 8 : ℝ) + (2 * Real.pi * t : ℝ) * I)‖ ^ 2 ≤ A / (1 + |t|)) →
      (∫ u in (1 : ℝ)..T,
        ((∑ j ∈ Finset.Icc 1 ⌊u⌋₊, a j) - u * P.eval (Real.log u)) ^ 2) ≤
          T ^ (7 / 4 : ℝ) * (K + 6 * A * Real.log (1 + T ^ (20 : ℕ))) := by
  have h := Perron.exists_mean_square_bound (a := a) (b := 3 / 8) (c := 4)
    (D := 1) (B := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one zero_le_one
    (by norm_num at ha ⊢; exact ha) hg he hh hr heq
  norm_num at h ⊢
  exact h
