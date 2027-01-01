/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The logarithm of the characteristic polynomial of a random matrix

For a unitary matrix `U`, `circularCharPoly U θ = det(I - U e^{-iθ})`, its log-modulus
`circularLogField U θ`, and the complex logarithm by continuation, `IsCircularLogCharPoly`. For a
Hermitian matrix `H`, the centered logarithm `hermitianLogField hH ν E` is meant for `E` off
the spectrum and a probability measure `ν` with bounded density and integrable `log |E - x|`.
For a random matrix these are random fields in `θ` or `E`.

## Implementation notes

* The eigenvalues of a unitary matrix, with multiplicity, are the roots of its characteristic
  polynomial; the eigenvalues of a Hermitian matrix are Mathlib's `IsHermitian.eigenvalues`.
* Mathlib's `Complex.log` is the principal branch with argument in `(-π, π]`, so it is the branch
  extended to the negative real axis by continuity from above.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Probability.LogCharacteristicPolynomialWanted

open MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The characteristic polynomial `Z(U, θ) = det(I - U e^{-iθ})` of a unitary matrix `U` at the
real angle `θ`.

Source: J. P. Keating and N. C. Snaith, "Random matrix theory and ζ(1/2 + it)", Communications in
Mathematical Physics 214 (2000), 57–89, Eq. (1), p. 57. -/
noncomputable def circularCharPoly (U : Matrix.unitaryGroup (Fin N) ℂ) (θ : ℝ) : ℂ :=
  ((1 : Matrix (Fin N) (Fin N) ℂ) -
    Complex.exp (-(θ : ℂ) * Complex.I) • (U : Matrix (Fin N) (Fin N) ℂ)).det

/-- The circular log-characteristic polynomial field `X_N(θ) = log |det(I - e^{-iθ} U)|` of a
unitary matrix `U`, meant for angles `θ` away from the eigenangles of `U`.

Source: J. P. Keating and N. C. Snaith, "Random matrix theory and ζ(1/2 + it)", Communications in
Mathematical Physics 214 (2000), 57–89, Eq. (1), p. 57, and the real part of `log Z`, p. 59. -/
noncomputable def circularLogField (U : Matrix.unitaryGroup (Fin N) ℂ) (θ : ℝ) : ℝ :=
  Real.log ‖circularCharPoly U θ‖

/-- `L` is the complex logarithm of `Z(U, θ)` by continuation: there is a continuous `ℓ` on
`(0, 1)` with `exp (ℓ r) = det(I - r e^{-iθ} U)` for `0 < r < 1`, `ℓ r → 0` as `r → 0`, and
`ℓ r → L` as `r → 1`. Keating and Snaith define `log Z(U, θ)` by continuous variation along
`θ - iε`, starting at `ε = ∞` where `log Z(U, θ - iε) → 0`, in the limit `ε → 0`, for `θ` not an
eigenangle; with `r = e^{-ε}`, `Z(U, θ - iε) = det(I - r e^{-iθ} U)`. This reading of their
convention through `r` is the formalization's: it is the exact change of variable `r = e^{-ε}`.

Source: J. P. Keating and N. C. Snaith, "Random matrix theory and ζ(1/2 + it)", Communications in
Mathematical Physics 214 (2000), 57–89, the definition of `arg Z(U, θ)` after Eq. (7), p. 59. -/
def IsCircularLogCharPoly (U : Matrix.unitaryGroup (Fin N) ℂ) (θ : ℝ) (L : ℂ) : Prop :=
  ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Set.Ioo 0 1) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, Complex.exp (ℓ r) =
      ((1 : Matrix (Fin N) (Fin N) ℂ) -
        ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) • (U : Matrix (Fin N) (Fin N) ℂ)).det) ∧
    Filter.Tendsto ℓ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto ℓ (nhdsWithin 1 (Set.Iio 1)) (nhds L)

/-- The centered log-characteristic polynomial field of a Hermitian matrix `H` with eigenvalues
`λ₁, …, λ_N`: `L_N(E) = ∑ⱼ log(E - λⱼ) - N ∫ log(E - x) dν(x)` for real `E`, with the principal
branch of the logarithm extended to the negative real numbers by continuity from above. It is
meant for `E` off the spectrum of `H` and a probability measure `ν` with bounded density and
integrable `log |E - x|`, such as the semicircle law for Wigner matrices.

Source: P. Bourgade, P. Lopatto and O. Zeitouni, "Optimal rigidity and maximum of the
characteristic polynomial of Wigner matrices", Geometric and Functional Analysis 35 (2025),
161–253, Section 1.2, the branch convention and Eq. (1.5). -/
noncomputable def hermitianLogField {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (ν : Measure ℝ) (E : ℝ) : ℂ :=
  ∑ j, Complex.log ((E : ℂ) - (hH.eigenvalues j : ℂ)) -
    (N : ℂ) * ∫ x, Complex.log ((E : ℂ) - (x : ℂ)) ∂ν

/-- **The circular logarithm by continuation.** For an angle `θ` that is not an eigenangle of the
unitary matrix `U`, there is exactly one `L` that is the logarithm of `Z(U, θ)` by continuation,
and `exp L = Z(U, θ)`.

Source: J. P. Keating and N. C. Snaith, "Random matrix theory and ζ(1/2 + it)", Communications in
Mathematical Physics 214 (2000), 57–89, the definition of `arg Z(U, θ)` after Eq. (7), p. 59. -/
theorem_wanted existsUnique_isCircularLogCharPoly (U : Matrix.unitaryGroup (Fin N) ℂ) (θ : ℝ)
    (hθ : ∀ μ ∈ (U : Matrix (Fin N) (Fin N) ℂ).charpoly.roots,
      μ ≠ Complex.exp ((θ : ℂ) * Complex.I)) :
    (∃! L : ℂ, IsCircularLogCharPoly U θ L) ∧
      ∀ L : ℂ, IsCircularLogCharPoly U θ L → Complex.exp L = circularCharPoly U θ

/-- **The circular log-modulus as a sum over eigenvalues.** For an angle `θ` that is not an
eigenangle of the unitary matrix `U`, `X_N(θ) = ∑ⱼ log |1 - e^{i(θⱼ - θ)}|`, where the
`e^{iθⱼ}` are the eigenvalues of `U` with multiplicity.

Source: J. P. Keating and N. C. Snaith, "Random matrix theory and ζ(1/2 + it)", Communications in
Mathematical Physics 214 (2000), 57–89, Eq. (1), p. 57, and Eq. (20), p. 62. -/
theorem_wanted circularLogField_eq_sum (U : Matrix.unitaryGroup (Fin N) ℂ) (θ : ℝ)
    (hθ : ∀ μ ∈ (U : Matrix (Fin N) (Fin N) ℂ).charpoly.roots,
      μ ≠ Complex.exp ((θ : ℂ) * Complex.I)) :
    circularLogField U θ =
      ((U : Matrix (Fin N) (Fin N) ℂ).charpoly.roots.map
        (fun μ => Real.log ‖1 - Complex.exp (-(θ : ℂ) * Complex.I) * μ‖)).sum

/-- **Real and imaginary parts of the Hermitian field.** For a probability measure `ν` with
bounded density for which `log |E - x|` is integrable, and `E` not an eigenvalue of `H`,
`Re L_N(E) = log |det(H - E I)| - N ∫ log |E - x| dν(x)` and
`Im L_N(E) = π (#{j : λⱼ > E} - N ν((E, ∞)))`. Away from zero the real part of the logarithm
is the log modulus; on the real axis the argument is `π` for negative inputs and zero for
positive inputs. Summing and integrating gives the identities. The source takes `ν` with
bounded density (§1.2); the identities do not use it, so it is the unused hypothesis `_hν`.
The integrability of `log |E - ·|`, which (1.5)
presupposes for the integral, is a hypothesis here.

Source: P. Bourgade, P. Lopatto and O. Zeitouni, "Optimal rigidity and maximum of the
characteristic polynomial of Wigner matrices", Geometric and Functional Analysis 35 (2025),
161–253, Section 1.2, the branch convention and Eq. (1.5). -/
theorem_wanted hermitianLogField_re_im {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (_hν : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ν ≤ C • volume) (E : ℝ) (hE : ∀ j, hH.eigenvalues j ≠ E)
    (hint : Integrable (fun x => Real.log |E - x|) ν) :
    (hermitianLogField hH ν E).re =
        Real.log ‖(H - (E : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖ -
          N * ∫ x, Real.log |E - x| ∂ν ∧
      (hermitianLogField hH ν E).im =
        Real.pi * (((Finset.univ.filter fun j => E < hH.eigenvalues j).card : ℝ) -
          N * (ν (Set.Ioi E)).toReal)

end WantedExt.Probability.LogCharacteristicPolynomialWanted

end
