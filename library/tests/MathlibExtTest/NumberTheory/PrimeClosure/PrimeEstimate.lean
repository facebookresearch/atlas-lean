/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.PrimeEstimate

open Real MathlibExt.NumberTheory.PrimeClosure

example : ∃ (C D : ℝ) (U : ℕ → ℝ), ∀ (k N : ℕ) (X θ δ : ℝ),
    0 < N → 1 ≤ log N → 2 ≤ X →
    (N : ℝ) = X ^ scalePower k → 0 < δ → 1 / X ≤ δ →
    log N / X ≤ δ → log N ^ 2 / √X ≤ δ →
    Chebyshev.psi N - Chebyshev.theta N ≤ δ * N → (∀ r, loss N θ r ≤ δ) →
    0 < C ∧ 0 < D ∧ 0 < U k ∧
      let A : ℝ := scalePower k
      ‖primeSum N θ‖ / N ≤ log 4 * δ + δ + 2 * ((2 * δ + U k) * C * A + (2 + 2 * π) * δ) +
        2 * D * A + (1 / log 2 + 1) * (16 * δ + (2 * δ + 4 * π * δ) * (4 * D ^ 2 * A ^ 2)) := by
  obtain ⟨C, D, U, hc, hd, hu, _, h⟩ := prime_estimate
  refine ⟨C, D, U, ?_⟩
  intro k N X θ δ hn hl hx hnx he h₁ h₂ h₃ h₄ h₅
  have h₀ : X ^ 9 ≤ 1 * (N : ℝ) := by
    rw [one_mul, hnx]
    apply pow_le_pow_right₀ (by linarith : 1 ≤ X)
    unfold scalePower
    ring_nf; omega
  refine ⟨hc, hd, hu k, ?_⟩
  simpa [one_add_one_eq_two] using h k N X θ 1 δ hn hl hx hnx one_pos le_rfl h₀ he h₁ h₂ h₃ h₄ h₅
