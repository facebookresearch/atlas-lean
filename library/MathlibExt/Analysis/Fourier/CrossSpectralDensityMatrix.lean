/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.CrossSpectralDensity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Properties of the multivariate cross-spectral density matrix

The Fourier series of an absolutely summable real autocovariance sequence is continuous
and periodic. Conjugation reverses frequency, and transposition reverses lag.
-/

open scoped Matrix.Norms.Elementwise
open MathlibExt.Analysis.Fourier.CrossSpectralDensity

namespace InformationTheory

-- Adding a period changes the exponent by an integral multiple of `2πi`.
private lemma periodic_phase (h : ℤ) :
    Function.Periodic (fun ω : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * h)) (2 * Real.pi) := by
  intro ω
  have he : -Complex.I * ((ω + 2 * Real.pi : ℝ) : ℂ) * h =
      -Complex.I * (ω : ℂ) * h + ((-h : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  dsimp only
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

-- Conjugation reverses the Fourier phase and fixes the real covariance entries.
private lemma adjoint_eq_transpose_neg {d : ℕ} (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ) (ω : ℝ) :
    (crossSpectralDensityMatrix Γ ω).conjTranspose =
      (crossSpectralDensityMatrix Γ (-ω)).transpose := by
  unfold crossSpectralDensityMatrix
  rw [Matrix.conjTranspose_tsum, Matrix.transpose_tsum]
  apply tsum_congr
  intro h
  apply Matrix.ext
  intro i j
  simp [Matrix.conjTranspose_apply, ← Complex.exp_conj]

-- Nonnegative definiteness is part of the source's autocovariance hypothesis, but all four
-- conclusions follow from absolute summability and lag-transpose symmetry alone.
private lemma properties_of_summable_of_lag_transpose {d : ℕ}
    (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ) (hΓsumm : Summable fun h => ‖Γ h‖)
    (hΓsymm : ∀ h : ℤ, Γ (-h) = (Γ h).transpose) :
    Continuous (crossSpectralDensityMatrix Γ) ∧
      Function.Periodic (crossSpectralDensityMatrix Γ) (2 * Real.pi) ∧
      (∀ ω : ℝ, (crossSpectralDensityMatrix Γ ω).conjTranspose = crossSpectralDensityMatrix Γ ω) ∧
      (∀ ω : ℝ, crossSpectralDensityMatrix Γ (-ω) =
        (crossSpectralDensityMatrix Γ ω).map (starRingEnd ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold crossSpectralDensityMatrix
    refine continuous_tsum (fun h => ?_) hΓsumm fun h ω => ?_
    · fun_prop
    · rw [norm_smul, Matrix.norm_map_eq _ _ Complex.norm_real, Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
  · intro ω
    unfold crossSpectralDensityMatrix
    exact tsum_congr fun h => congrArg (· • (Γ h).map Complex.ofReal) (periodic_phase h ω)
  · intro ω
    rw [adjoint_eq_transpose_neg]
    unfold crossSpectralDensityMatrix
    rw [Matrix.transpose_tsum]
    refine Eq.trans ?_ ((Equiv.neg ℤ).tsum_eq _)
    apply tsum_congr
    intro h
    simp [hΓsymm, Matrix.transpose_map]
  · intro ω
    exact congrArg Matrix.transpose (adjoint_eq_transpose_neg Γ ω).symm

public section

/-- **Multivariate cross-spectral density matrix and complex coherency.** Let
`Γ : ℤ → Matrix (Fin d) (Fin d) ℝ` be the autocovariance sequence of a `d`-channel real-valued
zero-mean weakly stationary time series: absolutely summable,
`Summable (fun h : ℤ => ‖Γ h‖)` with `‖·‖` the elementwise sup norm, with lag-transpose symmetry
`∀ h, Γ (-h) = (Γ h).transpose`, and nonnegative definite
(`0 ≤ ∑ r s i j, a r i * Γ (r - s) i j * a s j` for all `n` and `a`). Then its cross-spectral
density matrix `S = crossSpectralDensityMatrix Γ` is continuous, `2π`-periodic
(`Function.Periodic S (2 * Real.pi)`), Hermitian (`(S ω).conjTranspose = S ω`) and
conjugate-symmetric (`S (-ω)` is the entrywise conjugate of `S ω`).

Sources: D. R. Brillinger, _Time Series: Data Analysis and Theory_, Classics in Applied
Mathematics 36, SIAM, 2001, Section 2.5, https://doi.org/10.1137/1.9780898719246;
P. J. Brockwell and R. A. Davis, _Time Series: Theory and Methods_, 2nd ed., Springer,
1991, Section 11.6, https://doi.org/10.1007/978-1-4419-0320-4. -/
theorem crossSpectralDensityMatrix_properties (d : ℕ)
    (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hΓsumm : Summable (fun h : ℤ => ‖Γ h‖))
    (hΓsymm : ∀ h : ℤ, Γ (-h) = (Γ h).transpose)
    (_hΓnndef : ∀ (n : ℕ) (a : Fin n → Fin d → ℝ),
      0 ≤ ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        a r i * Γ ((r : ℤ) - (s : ℤ)) i j * a s j) :
    Continuous (crossSpectralDensityMatrix Γ) ∧
      Function.Periodic (crossSpectralDensityMatrix Γ) (2 * Real.pi) ∧
      (∀ ω : ℝ, (crossSpectralDensityMatrix Γ ω).conjTranspose = crossSpectralDensityMatrix Γ ω) ∧
      (∀ ω : ℝ, crossSpectralDensityMatrix Γ (-ω) =
        (crossSpectralDensityMatrix Γ ω).map (starRingEnd ℂ)) :=
  properties_of_summable_of_lag_transpose Γ hΓsumm hΓsymm

end

end InformationTheory
