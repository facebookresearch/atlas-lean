/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircle
public import MathlibExt.Analysis.InnerProductSpace.HilbertBasisDiagonal

/-!
# The periodic Hilbert transform as a Fourier multiplier

On the circle `T = ℝ/2πℤ` (`ConvolutionTranslateClosureCircleWanted.T`), every `f ∈ L²(T)` is the
sum in `L²` of its Fourier series `∑ₙ cₙ eⁱⁿˣ` (Mathlib's `hasSum_fourier_series_L2`), with
`cₙ = fourierCoeff f n`. The periodic Hilbert transform `periodicHilbertTransform` multiplies the
coefficient `cₙ` by `mₙ = i` for `n > 0`, `m₀ = 0` and `mₙ = -i` for `n < 0`. As `|mₙ| ≤ 1`, it is
the bounded diagonal operator (`HilbertBasisDiagonal.diagonalOperator`) with coefficients `mₙ` in
Mathlib's Hilbert basis `fourierBasis` of the functions `eⁱⁿˣ`.

* `periodicHilbertTransform`: the definition.
* `periodicHilbertTransform_apply`: `H f = ∑ₙ mₙ cₙ eⁱⁿˣ`.
* `fourierCoeff_periodicHilbertTransform`: the Fourier coefficients of `H f` are `mₙ cₙ`.
* `periodicHilbertTransform_fourierLp`: `H` sends `eⁱⁿˣ` to `mₙ eⁱⁿˣ`.

## Implementation notes

`L²(T)` is Mathlib's `Lp ℂ 2 haarAddCircle`, for the Haar measure of `T` normalized to total mass
`1`, the measure of Mathlib's Fourier series on the circle. The instance `0 < 2π` that
`haarAddCircle` needs is local to this file, as in the module of `T`.

## References

* J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001 (§8.4, Example 8.32,
  p. 200) (not read; unverified)
-/

@[expose] public section

open MeasureTheory AddCircle Complex
open MathlibExt.Analysis.Fourier.ConvolutionTranslateClosureCircleWanted (T)
open MathlibExt.Analysis.InnerProductSpace.HilbertBasisDiagonal

noncomputable section

namespace MathlibExt.Analysis.Fourier

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- **Periodic Hilbert transform.** Let $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$ be the circle,
with its Haar measure normalized to total mass $1$, and let $L^2(\mathbb{T})$ be the space of
complex square-integrable functions on $\mathbb{T}$, up to equality almost everywhere. Every
$f \in L^2(\mathbb{T})$ is the sum in $L^2$ of its Fourier series
$f(x) = \sum_{n \in \mathbb{Z}} c_n e^{inx}$, where
$c_n = \frac{1}{2\pi} \int_0^{2\pi} f(x) e^{-inx} \, dx$ is its $n$-th Fourier coefficient. The
periodic Hilbert transform $H f$ of $f$ is the function with Fourier series

$$(Hf)(x) = \sum_{n \in \mathbb{Z}} m_n c_n e^{inx},$$

summed in $L^2$, where $m_n = i$ for $n > 0$, $m_0 = 0$ and $m_n = -i$ for $n < 0$. As
$|m_n| \le 1$ for every $n$, $H$ is a bounded linear operator on $L^2(\mathbb{T})$: the diagonal
operator with coefficients $m_n$ in the Hilbert basis $(e^{inx})_{n \in \mathbb{Z}}$ of
$L^2(\mathbb{T})$.

Source: J. K. Hunter and B. Nachtergaele, *Applied Analysis*, World Scientific, 2001 (§8.4,
Example 8.32, p. 200) (not read; unverified). -/
def periodicHilbertTransform :
    Lp ℂ 2 (haarAddCircle : Measure T) →L[ℂ] Lp ℂ 2 (haarAddCircle : Measure T) :=
  diagonalOperator fourierBasis (fun n : ℤ => if 0 < n then I else if n = 0 then 0 else -I)
    (C := 1) (fun n => by split_ifs <;> simp)

-- The periodic Hilbert transform of `f` is the sum in `L²` of `mₙ cₙ eⁱⁿˣ`: this is
-- `HilbertBasisDiagonal.diagonalOperator_eq_tsum` for `fourierBasis`, with `fourierBasis_repr`.
theorem periodicHilbertTransform_apply (f : Lp ℂ 2 (haarAddCircle : Measure T)) :
    periodicHilbertTransform f =
      ∑' n : ℤ, ((if 0 < n then I else if n = 0 then 0 else -I) * fourierCoeff f n) •
        fourierLp 2 n := by
  rw [periodicHilbertTransform, diagonalOperator_eq_tsum]
  congr 1
  funext n
  rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr, coe_fourierBasis]

-- The Fourier coefficients of the periodic Hilbert transform of `f` are `mₙ cₙ`: this is
-- `HilbertBasisDiagonal.repr_diagonalOperator_apply` for `fourierBasis`, with `fourierBasis_repr`.
theorem fourierCoeff_periodicHilbertTransform (f : Lp ℂ 2 (haarAddCircle : Measure T)) (n : ℤ) :
    fourierCoeff (periodicHilbertTransform f) n =
      (if 0 < n then I else if n = 0 then 0 else -I) * fourierCoeff f n := by
  rw [← fourierBasis_repr, periodicHilbertTransform, repr_diagonalOperator_apply,
    ← HilbertBasis.repr_apply_apply, fourierBasis_repr]

-- The periodic Hilbert transform sends `eⁱⁿˣ` to `mₙ eⁱⁿˣ`: this is
-- `HilbertBasisDiagonal.diagonalOperator_apply_basis` for `fourierBasis`, with `coe_fourierBasis`.
theorem periodicHilbertTransform_fourierLp (n : ℤ) :
    periodicHilbertTransform (fourierLp 2 n) =
      (if 0 < n then I else if n = 0 then 0 else -I) • fourierLp 2 n := by
  rw [← coe_fourierBasis, periodicHilbertTransform, diagonalOperator_apply_basis]

end MathlibExt.Analysis.Fourier
