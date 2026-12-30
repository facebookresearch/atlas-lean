/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Analytic.RadiusLiminf

/-!
# The Cauchy–Hadamard formula for a complex power series

For a sequence `(aₙ)` of complex numbers, the radius of convergence of `∑ aₙ zⁿ` is
`R = sup {r ≥ 0 : (|aₙ| rⁿ) is bounded}` in `[0, ∞]`, and `limsup |aₙ|^{1/n} = R⁻¹`.

## Main results

* `Complex.limsup_nnnorm_rpow_one_div_eq_inv_iSup`: the Cauchy–Hadamard formula, in `ℝ≥0∞`, with
  `R` written as the supremum above.

## Implementation notes

The supremum `R` is Mathlib's radius of the formal multilinear series
`FormalMultilinearSeries.ofScalars ℂ a`, whose `n`-th term has norm `|aₙ|`
(`FormalMultilinearSeries.ofScalars_norm`); Mathlib's `FormalMultilinearSeries.radius_inv_eq_limsup`
is the formula for that series.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (Note IV.4; equation (17) and
  Note IV.14) (not read; unverified)][flajolet2009analytic]
-/

open Filter
open scoped NNReal ENNReal

public section

namespace Complex

/-- **The Cauchy–Hadamard formula for a complex power series.** Let $(a_n)_{n \ge 0}$ be a
sequence of complex numbers and let
$$R = \sup\{r \ge 0 : \text{the sequence } (|a_n|\,r^n)_{n \ge 0} \text{ is bounded}\}
\in [0, \infty]$$
be the radius of convergence of $\sum_{n \ge 0} a_n z^n$. Then
$$\limsup_{n \to \infty} |a_n|^{1/n} = R^{-1}$$
in $[0, \infty]$, with $0^{-1} = \infty$ and $\infty^{-1} = 0$. The sequences $(|a_n|\,r^n)$ are
nonnegative, so bounded means bounded above. For $n = 0$ the exponent $1/n$ is read as $0$, so that
term is $|a_0|^0 = 1$; a single term does not affect the upper limit. A vanishing coefficient
$a_n = 0$ with $n \ge 1$ gives the term $0$.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (Note IV.4, pp. 230–231, for
this definition of the radius; equation (17) and Note IV.14, p. 244, for the identity) (not read;
unverified)][flajolet2009analytic]. This is Mathlib's
`FormalMultilinearSeries.radius_inv_eq_limsup` for the scalar series
`FormalMultilinearSeries.ofScalars ℂ a`, whose $n$-th term has norm $|a_n|$
(`FormalMultilinearSeries.ofScalars_norm`). -/
theorem limsup_nnnorm_rpow_one_div_eq_inv_iSup (a : ℕ → ℂ) :
    limsup (fun n => ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop =
      (⨆ (r : ℝ≥0) (_ : BddAbove (Set.range fun n => ‖a n‖ * (r : ℝ) ^ n)), (r : ℝ≥0∞))⁻¹ := by
  -- The supremum is the radius of the scalar series `ofScalars ℂ a`, whose terms have norm `|aₙ|`.
  have hnorm (n : ℕ) : ‖FormalMultilinearSeries.ofScalars ℂ a n‖ = ‖a n‖ :=
    FormalMultilinearSeries.ofScalars_norm ℂ a n
  have hnnnorm (n : ℕ) : ‖FormalMultilinearSeries.ofScalars ℂ a n‖₊ = ‖a n‖₊ :=
    NNReal.eq (hnorm n)
  have hR : (⨆ (r : ℝ≥0) (_ : BddAbove (Set.range fun n => ‖a n‖ * (r : ℝ) ^ n)),
      (r : ℝ≥0∞)) = (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    simp only [FormalMultilinearSeries.radius, hnorm, bddAbove_def, Set.forall_mem_range,
      iSup_exists]
  rw [hR, FormalMultilinearSeries.radius_inv_eq_limsup]
  simp only [hnnnorm]

end Complex
