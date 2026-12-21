/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cosine-series temperature field on an interval (statement)

The cosine-series temperature field built from the cosine coefficients of an initial profile on
an interval with insulated ends.

## References

* Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6,
  version 6.11, <https://www.jirka.org/diffyqs/diffyqs.pdf>, §4.4.2, pp. 219–220, and §4.6.3,
  p. 239.
-/

@[expose] public section

open Filter

namespace WantedExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeatWanted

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
public def_wanted cosineSeriesTemperatureField (L κ : ℝ) (_hL : 0 < L) (_hκ : 0 < κ)
    (f : ℝ → ℝ)
    (_hf : ∀ n : ℕ, IntervalIntegrable (fun s => f s * Real.cos (n * Real.pi / L * s))
      MeasureTheory.volume 0 L) :
    let q : ℕ → ℝ := fun n => n * Real.pi / L
    let a : ℕ → ℝ := fun n => 2 / L * ∫ s in (0 : ℝ)..L, f s * Real.cos (q n * s)
    {U : ℝ → ℝ → ℝ // ∀ x t, U x t = limUnder atTop (fun N : ℕ =>
      a 0 / 2 + ∑ n ∈ Finset.Icc 1 N, a n * Real.exp (-κ * q n ^ 2 * t) * Real.cos (q n * x))}

end WantedExt.Analysis.HarmonicAnalysis.InsulatedIntervalHeatWanted
