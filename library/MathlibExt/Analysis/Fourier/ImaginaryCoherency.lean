/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.CrossSpectralDensityMatrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Imaginary part of coherency

The normalizing factor is real and symmetric in the two channels. Hence taking the imaginary
part turns Hermitian symmetry of the spectrum into a change of sign.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.CrossSpectralDensity

variable {d : ℕ}

/-- **Imaginary part of coherency.** For a sequence `Γ` of real `d × d` lag matrices, channels
`i, j : Fin d` and frequency `ω : ℝ`, take the imaginary coordinate of `complexCoherency Γ i j ω`.
Here `S = crossSpectralDensityMatrix Γ ω` is the matrix Fourier sum (zero if not summable).
The divisor is the real square root of `re (S i i) * re (S j j)`, with the square root of a
negative number and any quotient by zero both set to zero.

Source: ATLAS, *Imaginary part of coherency* (definition), with the conventions of
`complexCoherency` in `CrossSpectralDensity.lean`. -/
noncomputable def imaginaryCoherency (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (ω : ℝ) : ℝ :=
  (complexCoherency Γ i j ω).im

/-- **Real quotient for imaginary coherency.** For any real lag sequence `Γ`, channels `i, j`
and real frequency `ω`, write `S = crossSpectralDensityMatrix Γ ω`. Imaginary coherency equals
`im (S i j)` divided by the square root of the product of `re (S i i)` and `re (S j j)`.
A nonpositive product gives a zero denominator and the quotient is then zero.

Source: ATLAS, *Imaginary part of coherency* (displayed formula); the extension to all real
frequencies and all denominators is derived here using `Complex.div_ofReal_im`. -/
theorem imaginaryCoherency_eq (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (ω : ℝ) :
    imaginaryCoherency Γ i j ω = (crossSpectralDensityMatrix Γ ω i j).im /
      Real.sqrt ((crossSpectralDensityMatrix Γ ω i i).re *
        (crossSpectralDensityMatrix Γ ω j j).re) :=
  Complex.div_ofReal_im _ _

variable {Γ : ℤ → Matrix (Fin d) (Fin d) ℝ} {ω : ℝ}

/-- **Exchanging channels in imaginary coherency.** If the spectrum of the real lag sequence `Γ`
is Hermitian at the real frequency `ω`, swapping channels `i, j` negates imaginary coherency,
including when the normalizing factor is zero.

Source: Derived here from `Matrix.IsHermitian.apply` and `imaginaryCoherency_eq`. -/
theorem imaginaryCoherency_swap (hS : (crossSpectralDensityMatrix Γ ω).IsHermitian) (i j : Fin d) :
    imaginaryCoherency Γ j i ω = -imaginaryCoherency Γ i j ω := by
  rw [imaginaryCoherency_eq, imaginaryCoherency_eq, ← hS.apply j i, Complex.star_def,
    Complex.conj_im, mul_comm, neg_div]

/-- **Diagonal of imaginary coherency.** If the spectrum of the real lag sequence `Γ` is Hermitian
at the real frequency `ω`, the imaginary coherency of channel `i` with itself is zero, even at
zero auto-spectrum.

Source: Derived here by exchanging the two equal channels in `imaginaryCoherency_swap`. -/
theorem imaginaryCoherency_self (hS : (crossSpectralDensityMatrix Γ ω).IsHermitian) (i : Fin d) :
    imaginaryCoherency Γ i i ω = 0 :=
  eq_zero_of_neg_eq (imaginaryCoherency_swap hS i i).symm

end MathlibExt.Analysis.Fourier.CrossSpectralDensity

open scoped Matrix.Norms.Elementwise
open MathlibExt.Analysis.Fourier.CrossSpectralDensity

namespace InformationTheory

/-- **Imaginary coherency of an autocovariance sequence.** Let `Γ` be a real `d`-channel
lag sequence, absolutely summable in the elementwise sup norm, with `Γ (-h) = (Γ h).transpose`
and nonnegative covariance quadratic forms on every finite time interval. For `ω ∈ [-π, π]`
and channels `i, j` with positive auto-spectra, imaginary coherency is the imaginary part of
the cross-spectrum divided by the geometric mean of those auto-spectra. It vanishes on the
diagonal and changes sign under channel exchange. The frequency range and positivity specify
the domain of the definition in the source; the totalized identities do not require them.

Source: ATLAS, *Imaginary part of coherency* (definition and symmetry laws), using the
Hermitian conclusion of `InformationTheory.crossSpectralDensityMatrix_properties`. -/
theorem imaginaryCoherency_properties {d : ℕ} (Γ : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hΓsumm : Summable fun h => ‖Γ h‖) (hΓsymm : ∀ h : ℤ, Γ (-h) = (Γ h).transpose)
    (hΓnndef : ∀ (n : ℕ) (a : Fin n → Fin d → ℝ),
      0 ≤ ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin d, ∑ j : Fin d,
        a r i * Γ ((r : ℤ) - (s : ℤ)) i j * a s j)
    (i j : Fin d) (ω : ℝ) (_hω : ω ∈ Set.Icc (-Real.pi) Real.pi)
    (_hi : 0 < (crossSpectralDensityMatrix Γ ω i i).re)
    (_hj : 0 < (crossSpectralDensityMatrix Γ ω j j).re) :
    imaginaryCoherency Γ i j ω = (crossSpectralDensityMatrix Γ ω i j).im /
        Real.sqrt ((crossSpectralDensityMatrix Γ ω i i).re *
          (crossSpectralDensityMatrix Γ ω j j).re) ∧
      imaginaryCoherency Γ i i ω = 0 ∧
      imaginaryCoherency Γ j i ω = -imaginaryCoherency Γ i j ω := by
  have hS : (crossSpectralDensityMatrix Γ ω).IsHermitian :=
    (crossSpectralDensityMatrix_properties d Γ hΓsumm hΓsymm hΓnndef).2.2.1 ω
  exact ⟨imaginaryCoherency_eq Γ i j ω, imaginaryCoherency_self hS i,
    imaginaryCoherency_swap hS i j⟩

end InformationTheory
