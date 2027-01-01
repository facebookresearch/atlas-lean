/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Whiting's mode stability of subextremal Kerr

Mode solutions of Teukolsky's master equation `ψ_s = e^{-iωt} e^{imφ} S(θ) R(r)` on the Kerr
exterior (Boyer–Lindquist coordinates, `Δ = r² - 2Mr + a²`), with complex frequency `ω`.
-/

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The Kerr tortoise coordinate
`r_* = r + (2M r₊/(r₊ - r₋)) log(r - r₊) - (2M r₋/(r₊ - r₋)) log(r - r₋)` with
`r± = M ± √(M² - a²)`, which satisfies `dr_*/dr = (r² + a²)/Δ` for `r > r₊` when `|a| < M`. -/
def bhKerrTortoise (M a r : ℝ) : ℝ :=
  let rp := M + √(M ^ 2 - a ^ 2)
  let rm := M - √(M ^ 2 - a ^ 2)
  r + 2 * M * rp / (rp - rm) * Real.log (r - rp) - 2 * M * rm / (rp - rm) * Real.log (r - rm)

/-- The radial Teukolsky operator of spin weight `s`, frequency `ω`, azimuthal number `m` and
separation constant `λ` applied to `R : ℝ → ℂ`:
`Δ^{-s} (Δ^{s+1} R')' + ((K² - 2is(r - M)K)/Δ + 4isωr - λ) R` with `K = (r² + a²)ω - am` and
`Δ = r² - 2Mr + a²`. -/
def bhRadialTeukolsky (M a : ℝ) (s : ℤ) (freq : ℂ) (m : ℤ) (lam : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  let Δ : ℝ → ℂ := fun ρ => ((kerrDelta M a ρ : ℝ) : ℂ)
  let K : ℂ := ((r ^ 2 + a ^ 2 : ℝ) : ℂ) * freq - (a : ℂ) * m
  (Δ r) ^ (-s) * deriv (fun ρ => (Δ ρ) ^ (s + 1) * deriv R ρ) r +
    ((K ^ 2 - 2 * Complex.I * s * ((r - M : ℝ) : ℂ) * K) / Δ r +
      4 * Complex.I * s * freq * r - lam) * R r

/-- The angular Teukolsky operator of spin weight `s` with `ω`, `m` and eigenvalue `A` applied to
`S : ℝ → ℂ`: `(sin θ)⁻¹ (sin θ S')' + (a²ω² cos²θ - m²/sin²θ - 2aωs cos θ
  - 2ms cos θ/sin²θ - s² cot²θ + s + A) S`. -/
def bhAngularTeukolsky (a : ℝ) (s : ℤ) (freq : ℂ) (m : ℤ) (A : ℂ) (S : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ((sin θ : ℝ) : ℂ)⁻¹ * deriv (fun t => ((sin t : ℝ) : ℂ) * deriv S t) θ +
    ((a : ℂ) ^ 2 * freq ^ 2 * ((cos θ : ℝ) : ℂ) ^ 2 - (m : ℂ) ^ 2 / ((sin θ : ℝ) : ℂ) ^ 2 -
      2 * a * freq * s * ((cos θ : ℝ) : ℂ) -
      2 * m * s * ((cos θ : ℝ) : ℂ) / ((sin θ : ℝ) : ℂ) ^ 2 -
      (s : ℂ) ^ 2 * ((cos θ / sin θ : ℝ) : ℂ) ^ 2 + s + A) * S θ

/-- **Mode stability of Kerr (Whiting 1989).** Let `0 ≤ |a| < M`, `r₊ = M + √(M² - a²)`,
`Ω_H = a/(r₊² + a²)`, and `s ∈ {0, ±1, ±2}`. Suppose `ω ∈ ℂ` with `Im ω > 0`, `m ∈ ℤ`, and
`S` is a bounded non-zero smooth spin-weighted spheroidal harmonic on `(0, π)` solving the angular
Teukolsky equation with eigenvalue `A`, so that `λ = A + a²ω² - 2amω`. If `R` is of class `C²` and
solves the radial Teukolsky equation on `(r₊, ∞)` with the physical boundary conditions — ingoing at
the future event horizon, `R = Δ^{-s} e^{-ikr_*} F(r)` with `F` smooth up to `r₊` and
`k = ω - mΩ_H`, and outgoing at null infinity, `r^{1+2s} e^{-iωr_*} R → c` as `r → ∞` — then
`R = 0`: there is no non-trivial exponentially growing mode solution of the Teukolsky equation.

Sources: S. A. Teukolsky, Perturbations of a rotating black hole. I, Astrophys. J. 185 (1973),
635–647; B. F. Whiting, Mode stability of the Kerr black hole, J. Math. Phys. 30 (1989), 1301;
Y. Shlapentokh-Rothman, Quantitative mode stability for the wave equation on the Kerr spacetime,
Ann. Henri Poincaré 16 (2015), 289–345. -/
public theorem_wanted whiting_mode_stability_kerr (M a : ℝ) (hM : 0 < M) (ha : |a| < M)
    (s : ℤ) (hs : s ∈ ({-2, -1, 0, 1, 2} : Set ℤ)) (freq : ℂ) (hω : 0 < freq.im) (m : ℤ) (A : ℂ)
    (S : ℝ → ℂ) (hS : ContDiffOn ℝ ∞ S (Ioo 0 π)) (hSb : ∃ C, ∀ θ ∈ Ioo 0 π, ‖S θ‖ ≤ C)
    (hSne : ∃ θ ∈ Ioo 0 π, S θ ≠ 0)
    (hSeq : ∀ θ ∈ Ioo 0 π, bhAngularTeukolsky a s freq m A S θ = 0)
    (R : ℝ → ℂ) (hR : ContDiffOn ℝ 2 R (Ioi (M + √(M ^ 2 - a ^ 2))))
    (hReq : ∀ r > M + √(M ^ 2 - a ^ 2),
      bhRadialTeukolsky M a s freq m (A + (a : ℂ) ^ 2 * freq ^ 2 - 2 * a * m * freq) R r = 0)
    (hhor : ∃ F : ℝ → ℂ, ∃ ε > 0,
      ContDiffOn ℝ ∞ F (Ioo (M + √(M ^ 2 - a ^ 2) - ε) (M + √(M ^ 2 - a ^ 2) + ε)) ∧
      ∀ r ∈ Ioo (M + √(M ^ 2 - a ^ 2)) (M + √(M ^ 2 - a ^ 2) + ε),
        R r = ((kerrDelta M a r : ℝ) : ℂ) ^ (-s) *
          Complex.exp (-Complex.I * (freq - m * (a / ((M + √(M ^ 2 - a ^ 2)) ^ 2 + a ^ 2) : ℝ)) *
            (bhKerrTortoise M a r : ℝ)) * F r)
    (hinf : ∃ c : ℂ, Tendsto (fun r : ℝ => ((r : ℂ) ^ (1 + 2 * s)) *
      Complex.exp (-Complex.I * freq * (bhKerrTortoise M a r : ℝ)) * R r) atTop (𝓝 c)) :
    ∀ r > M + √(M ^ 2 - a ^ 2), R r = 0

end WantedExt.Physics.BlackHoles
