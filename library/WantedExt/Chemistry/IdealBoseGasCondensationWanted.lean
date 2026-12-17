/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Order.IntermediateValue

/-! # Condensation of the ideal Bose gas -/

open Filter Topology
open scoped BigOperators

namespace WantedExt.Chemistry

/-- **Condensation of the ideal spinless Bose gas.** Fix positive mass `m`, reduced Planck
constant `ℏ`, Boltzmann constant `k`, temperature `T`, and density `n`. Put `β = 1 / (k * T)`
and `lambdaT = sqrt (2 * π * ℏ ^ 2 / (m * k * T))`. The Bose function is
`g z = ∑ j ≥ 1, z ^ j / j ^ (3 / 2)` for `0 ≤ z ≤ 1`, and `g 1 = ζ(3/2)`.

Modes `q : Fin 3 → ℤ` label the periodic momentum lattice `(2 * π / L) * ℤ³` in a cube
of side `L > 0`. Their energy is `ℏ ^ 2 * ∑ i, ((2 * π / L) * q i) ^ 2 / (2 * m)`;
there is one spinless mode per lattice point. For negative chemical potential `μ`, its mean
occupation is `1 / (exp (β * (energy - μ)) - 1)`. These occupations are summable. Their
sum is strictly increasing and continuous on `μ < 0`, tends to zero at minus infinity,
and tends to infinity as `μ` approaches zero from below. Thus there is a unique negative
`μ` for each `L > 0` with mean particle number `n * L ^ 3`.

For any family `μL` of these normalized chemical potentials, as `L → ∞`:
* if `n * lambdaT ^ 3 < ζ(3/2)`, `μL` tends to the unique negative `μinf` satisfying
  `g (exp (β * μinf)) = n * lambdaT ^ 3`, and the zero-mode fraction tends to zero;
* if `ζ(3/2) ≤ n * lambdaT ^ 3`, `μL` tends to zero, and the zero-mode fraction tends to
  `1 - ζ(3/2) / (n * lambdaT ^ 3)`.

The limiting fraction is `max 0 (1 - ζ(3/2) / (n * lambdaT ^ 3))`, positive exactly when
`ζ(3/2) < n * lambdaT ^ 3`. With critical temperature
`Tc = (2 * π * ℏ ^ 2 / (m * k)) * (n / ζ(3/2)) ^ (2 / 3)`, it is
`1 - (T / Tc) ^ (3 / 2)` for `T ≤ Tc` and zero for `Tc < T`.
All fractional powers are real powers. The Bose series is indexed by `j + 1` to start at
one, and the real zeta value is the real part of Mathlib's `riemannZeta`.

Sources: A. Einstein, *Quantentheorie des einatomigen idealen Gases. Zweite Abhandlung*,
Sitzungsberichte der Preußischen Akademie der Wissenschaften (1925), 3–14; English
translation, *The Essential Einstein: Scientific Writings* (2025), 354–368,
https://doi.org/10.1515/9780691272184-026. D. Tong, *Statistical Physics*, §§3.5.3 and 2.2,
https://www.damtp.cam.ac.uk/user/tong/statphys.html. R. M. Ziff, G. E. Uhlenbeck and M. Kac,
*The ideal Bose–Einstein gas, revisited*, Physics Reports 32 (1977), 169–248,
https://doi.org/10.1016/0370-1573(77)90052-7. -/
public theorem_wanted idealBoseGas_condensation
    (m ℏ k T n : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ) (hk : 0 < k)
    (hT : 0 < T) (hn : 0 < n) :
    let β : ℝ := 1 / (k * T)
    let lambdaT : ℝ := Real.sqrt (2 * Real.pi * ℏ ^ 2 / (m * k * T))
    let ζ : ℝ := (riemannZeta (3 / 2 : ℂ)).re
    let g : ℝ → ℝ := fun z =>
      ∑' j : ℕ, z ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
    let momentum : ℝ → (Fin 3 → ℤ) → Fin 3 → ℝ :=
      fun L q i => (2 * Real.pi / L) * (q i : ℝ)
    let energy : ℝ → (Fin 3 → ℤ) → ℝ :=
      fun L q => ℏ ^ 2 * (∑ i, (momentum L q i) ^ 2) / (2 * m)
    let occupation : ℝ → ℝ → (Fin 3 → ℤ) → ℝ :=
      fun L μ q => 1 / (Real.exp (β * (energy L q - μ)) - 1)
    let total : ℝ → ℝ → ℝ := fun L μ => ∑' q : Fin 3 → ℤ, occupation L μ q
    let fraction : (ℝ → ℝ) → ℝ → ℝ :=
      fun μL L => occupation L (μL L) 0 / (n * L ^ 3)
    let condensed : ℝ := max 0 (1 - ζ / (n * lambdaT ^ 3))
    let Tc : ℝ := (2 * Real.pi * ℏ ^ 2 / (m * k)) * (n / ζ) ^ (2 / 3 : ℝ)
    0 < ζ ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun j : ℕ => z ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ∧
    g 1 = ζ ∧
    (∀ L : ℝ, 0 < L →
      (∀ μ : ℝ, μ < 0 → Summable (occupation L μ)) ∧
      StrictMonoOn (total L) (Set.Iio 0) ∧
      ContinuousOn (total L) (Set.Iio 0) ∧
      Tendsto (total L) atBot (𝓝 0) ∧
      Tendsto (total L) (𝓝[<] 0) atTop ∧
      ∃! μ : ℝ, μ < 0 ∧ total L μ = n * L ^ 3) ∧
    (∀ μL : ℝ → ℝ, (∀ L : ℝ, 0 < L → μL L < 0 ∧ total L (μL L) = n * L ^ 3) →
      (n * lambdaT ^ 3 < ζ →
        ∃ μinf : ℝ, (μinf < 0 ∧ g (Real.exp (β * μinf)) = n * lambdaT ^ 3) ∧
          (∀ μ : ℝ, μ < 0 ∧ g (Real.exp (β * μ)) = n * lambdaT ^ 3 → μ = μinf) ∧
          Tendsto μL atTop (𝓝 μinf) ∧
          Tendsto (fraction μL) atTop (𝓝 0)) ∧
      (ζ ≤ n * lambdaT ^ 3 →
        Tendsto μL atTop (𝓝 0) ∧
          Tendsto (fraction μL) atTop (𝓝 (1 - ζ / (n * lambdaT ^ 3)))) ∧
      Tendsto (fraction μL) atTop (𝓝 condensed) ∧
      (0 < condensed ↔ ζ < n * lambdaT ^ 3) ∧
      0 < Tc ∧
      (T ≤ Tc → Tendsto (fraction μL) atTop (𝓝 (1 - (T / Tc) ^ (3 / 2 : ℝ)))) ∧
      (Tc < T → Tendsto (fraction μL) atTop (𝓝 0)))

end WantedExt.Chemistry
