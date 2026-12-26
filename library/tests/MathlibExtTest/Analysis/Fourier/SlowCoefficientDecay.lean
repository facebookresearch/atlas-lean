/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.SlowCoefficientDecay

open Filter Set Topology Function Real AddCircle

-- A one-sided spectrum may have a nonreal constant term, but all negative frequencies vanish.
example {T : ℝ} [Fact (0 < T)] : ∃ f : C(AddCircle T, ℂ), AddCircle.fourierCoeff f 0 = Complex.I ∧
    AddCircle.fourierCoeff f (-1) = 0 := by
  let w (n : ℕ) : ℂ := if n = 0 then Complex.I else 0
  have hw : Summable (fun n => ‖w n‖) := by
    simpa [w, apply_ite] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
  obtain ⟨f, hon, hoff⟩ := exists_continuous_sparse_fourier (T := T)
    (Nat.cast_injective (R := ℤ)) hw
  refine ⟨f, by simpa [w] using hon 0, hoff (-1) ?_⟩
  rintro ⟨n, hn⟩
  change (n : ℤ) = -1 at hn
  omega

-- The geometric construction has a coefficient of one even for the zero input sequence.
example {T : ℝ} [Fact (0 < T)] : ∃ (f : C(AddCircle T, ℂ)) (k : ℕ), AddCircle.fourierCoeff f k = 1 := by
  obtain ⟨f, j, _, hv, _⟩ := exists_geometric_fourier_subsequence (T := T)
    (show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
  exact ⟨f, j 0, by simpa using (hv 0).2⟩

-- No positive null sequence can eventually strictly bound the coefficients of every such map.
example {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ¬ ∀ f : ℝ → ℝ, Continuous f → Periodic f (2 * π) →
      ∀ᶠ n : ℕ in atTop, ‖AddCircle.fourierCoeffOn (neg_lt_self pi_pos) (fun x => (f x : ℂ)) n‖ < a n := by
  intro h
  obtain ⟨f, hc, hp, hf⟩ := exists_periodic_fourier_coefficients_slow_decay ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h f hc hp)
  obtain ⟨k, hk, hak⟩ := hf N
  exact (hN k hk).not_ge hak
