/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.CrossSpectralDensityMatrix
import Mathlib.Algebra.Order.Star.Real

/-!
# A delayed pair of channels

Take a unit-variance white-noise signal and its one-step delay. Their off-diagonal covariances
are supported at opposite lags, so exchanging the two channels reverses the Fourier phase.
-/

open scoped Matrix.Norms.Elementwise
open MathlibExt.Analysis.Fourier.CrossSpectralDensity

namespace MathlibExtTest.Analysis.Fourier.CrossSpectralDensityMatrix

-- Channel `i` at time `r` reads the signal at `r - i`.
private def delayedPair (h : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if h = (i : ℤ) - j then 1 else 0

-- The only possible lags are -1, 0 and 1.
private lemma delayedPair_summable : Summable fun h => ‖delayedPair h‖ := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-1) 1)
  intro h hh
  apply norm_eq_zero.mpr
  apply Matrix.ext
  intro i j
  have hne : h ≠ (i : ℤ) - j := by
    simp only [Finset.mem_Icc] at hh
    omega
  simp [delayedPair, hne]

-- The covariance of the time-channel pairs is a submatrix of the identity on signal times.
private lemma delayedPair_nonneg (n : ℕ) (a : Fin n → Fin 2 → ℝ) :
    0 ≤ ∑ r, ∑ s : Fin n, ∑ i, ∑ j, a r i * delayedPair ((r : ℤ) - s) i j * a s j := by
  let time (p : Fin n × Fin 2) : ℤ := (p.1 : ℤ) - p.2
  have h := (Matrix.PosSemidef.one (n := ℤ) (R := ℝ)).submatrix time
  have entry (r s : Fin n) (i j : Fin 2) :
      (1 : Matrix ℤ ℤ ℝ).submatrix time time (r, i) (s, j) = delayedPair ((r : ℤ) - s) i j := by
    simp [Matrix.one_apply, time, delayedPair,
      show (r : ℤ) - i = s - j ↔ (r : ℤ) - s = i - j by omega]
  calc
    0 ≤ ∑ r, ∑ i, ∑ s : Fin n, ∑ j, a r i * delayedPair ((r : ℤ) - s) i j * a s j := by
      simpa only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_trivial,
        Finset.mul_sum, ← mul_assoc, entry] using h.dotProduct_mulVec_nonneg (fun p => a p.1 p.2)
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

example : Continuous (crossSpectralDensityMatrix delayedPair) ∧
    Function.Periodic (crossSpectralDensityMatrix delayedPair) (2 * Real.pi) ∧
    ∀ ω : ℝ, crossSpectralDensityMatrix delayedPair ω 0 1 =
        star (crossSpectralDensityMatrix delayedPair ω 1 0) ∧
      crossSpectralDensityMatrix delayedPair (-ω) 0 1 =
        star (crossSpectralDensityMatrix delayedPair ω 0 1) := by
  have symm (h : ℤ) : delayedPair (-h) = (delayedPair h).transpose := by
    apply Matrix.ext
    intro i j
    simp [delayedPair, show -h = (i : ℤ) - j ↔ h = (j : ℤ) - i by omega]
  obtain ⟨hc, hp, hh, hn⟩ := InformationTheory.crossSpectralDensityMatrix_properties 2
    delayedPair delayedPair_summable symm delayedPair_nonneg
  exact ⟨hc, hp, fun ω => ⟨(congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (hh ω)).symm,
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) (hn ω)⟩⟩

-- At a quarter turn the upper off-diagonal entry is imaginary, not real.
example : crossSpectralDensityMatrix delayedPair (Real.pi / 2) 0 1 = Complex.I := by
  let phase (h : ℤ) := Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * h)
  have hs : HasSum (fun h : ℤ => phase h • (delayedPair h).map Complex.ofReal)
      (Matrix.of fun i j : Fin 2 => phase ((i : ℤ) - j)) := by
    apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    refine (hasSum_ite_eq ((i : ℤ) - j) (phase ((i : ℤ) - j))).congr_fun fun h => ?_
    by_cases e : h = (i : ℤ) - j <;> simp [delayedPair, e]
  change (∑' h : ℤ, phase h • (delayedPair h).map Complex.ofReal) 0 1 = _
  rw [hs.tsum_eq]
  simpa [phase, mul_comm] using Complex.exp_pi_div_two_mul_I

end MathlibExtTest.Analysis.Fourier.CrossSpectralDensityMatrix
