/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# The mean reproductive matrix of infectious units

A Markovian `SIR` or `SIS` epidemic spreads in a large population whose individuals are grouped
into local units (households, partnerships, neighbourhoods on a circle). A unit containing at
least one infective is an *infectious unit*, in one of finitely many states. An infective in a
state-`i` unit next moves to a state-`j` unit with probability `P i j` (and recovers first with
probability `1 - ∑ j, P i j`), and produces on average `Φ i j` new state-`j` infectives before it
leaves state `i`. Conditioning on the first change of state, the matrix `M` of mean numbers of
state-`j` infectives produced over the whole infectious period of an infective starting in state
`i` satisfies `M = Φ + P M`; when `1 - P` is invertible this gives `M = (1 - P)⁻¹ Φ`, and when
the spectral radius of `P` is below one, `M = (∑ n, Pⁿ) Φ`. The basic reproduction number is the
spectral radius of `M`.

## Main definitions

* `meanReproductiveMatrix P Φ = (1 - P)⁻¹ * Φ`.
* `basicReproductionNumber P Φ`: the spectral radius of `meanReproductiveMatrix P Φ`.
* `expectedGenerationSize M n = ∑ i, ∑ j, (Mⁿ) i j`.

## Main results

* `meanReproductiveMatrix_eq_add_mul`: `M = Φ + P M` when `1 - P` is invertible.
* `eq_meanReproductiveMatrix_of_eq_add_mul`: `M` is then the only solution of `X = Φ + P X`.
* `hasSum_pow_mul`: `∑ n, Pⁿ Φ` converges to `M` when the spectral radius of `P` is `< 1`.

## References

* P. Neal and T. Theparod, "The basic reproduction number, `R₀`, in structured populations",
  Mathematical Biosciences 315 (2019), 108224, <https://doi.org/10.1016/j.mbs.2019.108224>;
  arXiv:1903.10353, <https://doi.org/10.48550/arXiv.1903.10353>, Sections 2.2 and 2.3.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.InfectiousUnitReproduction

open Filter Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **mean reproductive matrix** `M = (1 - P)⁻¹ Φ` of infectious units (Neal and Theparod
2019, Section 2.3): `P i j` is the probability that an infective in a state-`i` unit next moves to
a state-`j` unit, and `Φ i j` the mean number of new state-`j` infectives it creates before
leaving state `i`. When the spectral radius of `P` is below one (`Pⁿ → 0`), `M i j` is the mean
number of state-`j` infectives produced over the whole infectious period of an infective starting
in state `i` (`hasSum_pow_mul`). Mathlib's `⁻¹` is `0` on a singular matrix, so then `M = 0`. -/
noncomputable def meanReproductiveMatrix (P Φ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - P)⁻¹ * Φ

/-- The **basic reproduction number** of infectious units (Neal and Theparod 2019, Section 2.2):
the spectral radius of `meanReproductiveMatrix P Φ`, which for a nonempty type set is the largest
modulus of a complex eigenvalue (and `0` for an empty one). When the type set is nonempty and that
matrix is entrywise nonnegative, as for substochastic `P` with spectral radius below one and
nonnegative `Φ`, this is its largest real eigenvalue (its Perron root). -/
noncomputable def basicReproductionNumber (P Φ : Matrix ι ι ℝ) : ℝ :=
  (spectralRadius ℂ ((meanReproductiveMatrix P Φ).map (algebraMap ℝ ℂ))).toReal

/-- The expected total size `∑ i, ∑ j, (Mⁿ) i j` of generation `n` of a multitype branching
process with mean offspring matrix `M`, started from one ancestor of each type. -/
noncomputable def expectedGenerationSize (M : Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, (M ^ n) i j

/-- **The renewal identity** (Neal and Theparod 2019, Section 2.3): if `1 - P` is invertible,
then `M = meanReproductiveMatrix P Φ` satisfies `M = Φ + P M`. -/
theorem meanReproductiveMatrix_eq_add_mul {P : Matrix ι ι ℝ} (Φ : Matrix ι ι ℝ)
    (hP : IsUnit (1 - P)) :
    meanReproductiveMatrix P Φ = Φ + P * meanReproductiveMatrix P Φ := by
  have hdet : IsUnit (1 - P).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have h : (1 - P) * meanReproductiveMatrix P Φ = Φ := by
    rw [meanReproductiveMatrix, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul]
  calc meanReproductiveMatrix P Φ
      = (1 - P) * meanReproductiveMatrix P Φ + P * meanReproductiveMatrix P Φ := by
        rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
    _ = Φ + P * meanReproductiveMatrix P Φ := by rw [h]

/-- **Uniqueness in the renewal identity** (Neal and Theparod 2019, Section 2.3): if `1 - P` is
invertible, every solution `X` of `X = Φ + P X` is `meanReproductiveMatrix P Φ`. -/
theorem eq_meanReproductiveMatrix_of_eq_add_mul {P Φ X : Matrix ι ι ℝ} (hP : IsUnit (1 - P))
    (hX : X = Φ + P * X) : X = meanReproductiveMatrix P Φ := by
  have hdet : IsUnit (1 - P).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have h : (1 - P) * X = Φ := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    nth_rw 1 [hX]
    abel
  rw [meanReproductiveMatrix, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mul]

/-- **The Neumann series** (Neal and Theparod 2019, Section 2.3): if the spectral radius of `P`
is `< 1`, then `∑ n, Pⁿ Φ` converges to `meanReproductiveMatrix P Φ`. -/
theorem hasSum_pow_mul {P : Matrix ι ι ℝ} (Φ : Matrix ι ι ℝ)
    (hP : spectralRadius ℂ (P.map (algebraMap ℝ ℂ)) < 1) :
    HasSum (fun n : ℕ => P ^ n * Φ) (meanReproductiveMatrix P Φ) :=
  (Matrix.hasSum_pow_of_spectralRadius_lt_one hP).mul_right Φ

end Domains.Biology.Epidemiology.InfectiousUnitReproduction
