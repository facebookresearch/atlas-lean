/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace MathlibExt.Combinatorics

/-- **Directional diagonal of a formal power series.** For `d ≥ 1`, a formal power series
`H ∈ ℂ[[x₁, …, x_d]]`, and a direction `u ∈ ℝᵈ`, the directional diagonal is the univariate
formal power series `D(t) = ∑_{n ≥ 0} h_{n u} t^n`. Its coefficient at `n` equals the
coefficient of `H` at a natural exponent vector `k` whenever `kᵢ = n uᵢ` for every coordinate;
it is zero if no such natural exponent vector exists. For the all-ones direction, this
formula reads `[t^n] D = h_{(n, …, n)}`, the main (complete) diagonal.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, §2.1, p. 33,
Definition 2.28 and the observation following it, pp. 61–62:
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=61. -/
public def_wanted directionalDiagonal (d : ℕ) (hd : 1 ≤ d)
    (H : MvPowerSeries (Fin d) ℂ) (u : Fin d → ℝ) :
    {D : PowerSeries ℂ // ∀ n : ℕ,
      (∀ k : Fin d →₀ ℕ,
        (∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i) →
          PowerSeries.coeff n D = MvPowerSeries.coeff k H) ∧
      ((¬ ∃ k : Fin d →₀ ℕ, ∀ i : Fin d, (k i : ℝ) = (n : ℝ) * u i) →
        PowerSeries.coeff n D = 0)}

end MathlibExt.Combinatorics
