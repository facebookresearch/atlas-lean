/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cosine-series temperature field on an interval

The cosine-series temperature field built from the cosine coefficients of an initial profile on
an interval with insulated ends: the limit, in increasing mode number, of the partial sums of its
cosine series, each mode damped by its decay factor in time.

## Main definitions

* `WantedExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeatWanted.cosineSeriesTemperature`: the
  field, for all real `L` and `κ` and every profile `f`.
* `WantedExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeatWanted.cosineSeriesTemperatureField`:
  the same field, with the hypotheses `L > 0`, `κ > 0` and the integrability of the coefficient
  integrands, which its value does not use.

## References

* [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.4.2, pp. 219–220,
  and §4.6.3, p. 239)][leblDiffyQsV611] (not read; unverified).
-/

public section

open Filter

namespace WantedExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeatWanted

/-- **Cosine-series temperature field, for all parameters.** Let $L$ and $\kappa$ be real numbers
and let $f \colon \mathbb{R} \to \mathbb{R}$. For $n = 0, 1, 2, \ldots$ put $q_n = n\pi/L$ and
$a_n = \frac{2}{L}\int_0^L f(s)\cos(q_n s)\,ds$, where division by $0$ gives $0$, the integral
is oriented ($\int_0^L = -\int_L^0$ when $L < 0$), and an integrand that is not integrable has
integral $0$. For real $x$ and $t$ and $N = 0, 1, 2, \ldots$ put
$S_N(x, t) = \frac{a_0}{2} + \sum_{n=1}^{N} a_n e^{-\kappa q_n^2 t}\cos(q_n x)$. The definition
gives the function $U \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with
$U(x, t) = \lim_{N \to \infty} S_N(x, t)$ wherever this limit exists, and an unspecified real
value wherever it does not, together with the proof of this defining equation. For $L = 0$ every
$q_n$ and every $a_n$ is $0$, so $U$ is $0$.

The Lean form, for all real $L$ and $\kappa$ and every $f$, is introduced here.

Source: as defined on the repository page
[Cosine-series temperature field on an interval](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/insulated-interval/cosine-series-temperature-field.md),
for $L > 0$, $\kappa > 0$ and a profile $f$ on $[0, L]$ whose coefficient integrals exist, at
$0 \le x \le L$ and $t \ge 0$ where the series converges; the page credits [Jiří Lebl,
*Notes on Diffy Qs: Differential Equations for Engineers* (ed. 6, version 6.11, §4.4.2,
pp. 219–220; §4.6.3, p. 239)][leblDiffyQsV611] (not read; unverified). -/
public noncomputable def cosineSeriesTemperature (L κ : ℝ) (f : ℝ → ℝ) :
    let q : ℕ → ℝ := fun n => n * Real.pi / L
    let a : ℕ → ℝ := fun n => 2 / L * ∫ s in (0 : ℝ)..L, f s * Real.cos (q n * s)
    {U : ℝ → ℝ → ℝ // ∀ x t, U x t = limUnder atTop (fun N : ℕ =>
      a 0 / 2 + ∑ n ∈ Finset.Icc 1 N, a n * Real.exp (-κ * q n ^ 2 * t) * Real.cos (q n * x))} :=
  let q : ℕ → ℝ := fun n => n * Real.pi / L
  let a : ℕ → ℝ := fun n => 2 / L * ∫ s in (0 : ℝ)..L, f s * Real.cos (q n * s)
  ⟨fun x t => limUnder atTop (fun N : ℕ =>
      a 0 / 2 + ∑ n ∈ Finset.Icc 1 N, a n * Real.exp (-κ * q n ^ 2 * t) * Real.cos (q n * x)),
    fun _ _ => rfl⟩

-- The value is `cosineSeriesTemperature`, the same field without the hypotheses.
/-- **Cosine-series temperature field on an interval.** Let `L > 0` and `κ > 0`, and let
`f : ℝ → ℝ` be an initial temperature profile on `[0, L]` for which each integral
`∫₀ᴸ f(s) cos(q_n s) ds` exists, where `q_n = n π / L`. Its cosine coefficients are
`a_n = (2 / L) ∫₀ᴸ f(s) cos(q_n s) ds` for `n = 0, 1, 2, …`, and the cosine-series temperature
field at position `x` and time `t` is

`U_f(x, t) = a_0 / 2 + ∑_{n ≥ 1} a_n exp(-κ q_n² t) cos(q_n x)`,

the limit of the partial sums `a_0 / 2 + ∑_{n = 1}^{N} a_n exp(-κ q_n² t) cos(q_n x)` as `N`
increases, taken in increasing mode number.

The source defines `U_f(x, t)` for `0 ≤ x ≤ L` and `t ≥ 0` where the series converges. Here
the value is `limUnder` of the partial sums, which is that limit wherever the partial sums
converge; elsewhere, and outside `[0, L] × [0, ∞)`, it is a junk value that carries no meaning.
The integrability hypothesis states the source's assumption that the coefficients exist; the
Lean integral would be `0` without it, and it and `L > 0`, `κ > 0` are named with a leading
underscore as the value does not use them.

Source: Jiří Lebl, *Notes on Diffy Qs*, ed. 6, v6.11, §4.4.2, pp. 219–220 (the cosine
coefficients, including `n = 0`) and §4.6.3, p. 239 (the series for the temperature). -/
@[expose]
public noncomputable def cosineSeriesTemperatureField (L κ : ℝ) (_hL : 0 < L) (_hκ : 0 < κ)
    (f : ℝ → ℝ)
    (_hf : ∀ n : ℕ, IntervalIntegrable (fun s => f s * Real.cos (n * Real.pi / L * s))
      MeasureTheory.volume 0 L) :
    let q : ℕ → ℝ := fun n => n * Real.pi / L
    let a : ℕ → ℝ := fun n => 2 / L * ∫ s in (0 : ℝ)..L, f s * Real.cos (q n * s)
    {U : ℝ → ℝ → ℝ // ∀ x t, U x t = limUnder atTop (fun N : ℕ =>
      a 0 / 2 + ∑ n ∈ Finset.Icc 1 N, a n * Real.exp (-κ * q n ^ 2 * t) * Real.cos (q n * x))} :=
  cosineSeriesTemperature L κ f

end WantedExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeatWanted
