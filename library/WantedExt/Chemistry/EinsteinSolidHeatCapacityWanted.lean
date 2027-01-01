/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Heat capacity of the Einstein solid -/

open Asymptotics Filter Topology

namespace WantedExt.Chemistry

/-- In Einstein's model, a solid consists of `3 * N` independent distinguishable quantum
oscillators of frequency `ω`, with `N ≥ 1` and `ℏ, k, ω > 0`. The zero-point choice is
`ε₀ ∈ {0, 1}`. A microstate assigns a natural-number level to each labeled oscillator;
its energy is the sum of `(j + ε₀ / 2) * ℏ * ω`. For `T > 0`, the canonical mean energy `U` is
the Boltzmann-weighted infinite sum divided by the partition function `Z`. For `T > 0`,
convergence of both sums and positivity of `Z` are included, so no finite-state truncation is
assumed.

Writing `x T = ℏ * ω / (k * T)` and `θE = ℏ * ω / k`, the mean energy for `T > 0` is
`3 * N * (ℏ * ω / (exp (x T) - 1) + ε₀ / 2 * ℏ * ω)`. Its derivative, the heat capacity
`C`, equals `3 * N * k * E (x T)`, where
`E y = y ^ 2 * exp y / (exp y - 1) ^ 2 = ((y / 2) / sinh (y / 2)) ^ 2` for `y > 0`.
For positive temperatures, `0 < C T < 3 * N * k`, and `C` is strictly increasing.
At high temperature, `C T / (3 * N * k) = 1 - (θE / T) ^ 2 / 12 + O(T⁻⁴)` and
`C T → 3 * N * k`. As `T → 0⁺`, `C T / (3 * N * k * (x T) ^ 2 * exp (-x T)) → 1`
and `C T / T ^ m → 0` for every nonnegative real exponent `m`.

Sources: A. Einstein, "Die Plancksche Theorie der Strahlung und die Theorie der spezifischen
Wärme", Annalen der Physik 327 (1907), 180–190, doi:10.1002/andp.19063270110;
English translation in The Essential Einstein: Scientific Writings (2025), 82–92,
doi:10.1515/9780691272184-008. P. Ellgen, Thermodynamics and Chemical Equilibrium,
LibreTexts, Section 22.6, "Energy and Heat Capacity of the 'Einstein Crystal'".
D. Tong, Statistical Physics, University of Cambridge lecture notes, Section 3.3.1. -/
public theorem_wanted einstein_solid_heat_capacity
    (N ε₀ : ℕ) (hN : 1 ≤ N) (hε₀ : ε₀ = 0 ∨ ε₀ = 1)
    (ℏ k ω : ℝ) (hℏ : 0 < ℏ) (hk : 0 < k) (hω : 0 < ω) :
    let level : ℕ → ℝ := fun j => ((j : ℝ) + (ε₀ : ℝ) / 2) * ℏ * ω
    let energy : (Fin (3 * N) → ℕ) → ℝ := fun s => ∑ i, level (s i)
    let weight : ℝ → (Fin (3 * N) → ℕ) → ℝ :=
      fun T s => Real.exp (-energy s / (k * T))
    let Z : ℝ → ℝ := fun T => ∑' s, weight T s
    let U : ℝ → ℝ := fun T => (∑' s, energy s * weight T s) / Z T
    let C : ℝ → ℝ := deriv U
    let x : ℝ → ℝ := fun T => ℏ * ω / (k * T)
    let θE : ℝ := ℏ * ω / k
    let E : ℝ → ℝ := fun y => y ^ 2 * Real.exp y / (Real.exp y - 1) ^ 2
    (∀ T : ℝ, 0 < T →
      Summable (weight T) ∧ Summable (fun s => energy s * weight T s) ∧ 0 < Z T) ∧
    (∀ T : ℝ, 0 < T →
      U T = 3 * (N : ℝ) * (ℏ * ω / (Real.exp (x T) - 1) + (ε₀ : ℝ) / 2 * ℏ * ω)) ∧
    (∀ T : ℝ, 0 < T → HasDerivAt U (3 * (N : ℝ) * k * E (x T)) T) ∧
    (∀ T : ℝ, 0 < T → C T = 3 * (N : ℝ) * k * E (x T)) ∧
    (∀ y : ℝ, 0 < y → E y = ((y / 2) / Real.sinh (y / 2)) ^ 2) ∧
    (∀ T : ℝ, 0 < T → 0 < C T ∧ C T < 3 * (N : ℝ) * k) ∧
    StrictMonoOn C (Set.Ioi 0) ∧
    ((fun T : ℝ => C T / (3 * (N : ℝ) * k) - (1 - (θE / T) ^ 2 / 12))
      =O[atTop] fun T : ℝ => T ^ (-4 : ℤ)) ∧
    Tendsto C atTop (𝓝 (3 * (N : ℝ) * k)) ∧
    Tendsto (fun T : ℝ => C T / (3 * (N : ℝ) * k * (x T) ^ 2 * Real.exp (-x T)))
      (𝓝[>] 0) (𝓝 1) ∧
    (∀ m : ℝ, 0 ≤ m → Tendsto (fun T : ℝ => C T / T ^ m) (𝓝[>] 0) (𝓝 0))

end WantedExt.Chemistry
