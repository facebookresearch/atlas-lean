/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhyslibExt.EarthScience.GlobalMeanSolarInput
import Batteries.Util.ProofWanted

/-! # Insolation along a Kepler ellipse -/

namespace EarthScience

open Real

/-- **Milankovitch–Berger insolation theorem.** A sphere of radius `R > 0` orbits with semimajor
axis `a > 0`, eccentricity `0 ≤ e < 1` and period `T > 0`. The flux `S₀` at `a`, obliquity `ε`
and longitude of perihelion `ϖ` are arbitrary reals. True longitude `L : ℝ → ℝ` is a strictly
increasing bijection of time with `L(T) = L(0) + 2π`. For `r = a (1 - e²) / (1 + e cos (L - ϖ))`,
assume Kepler's area law `r² dL/dt = 2π a² √(1 - e²) / T` at every real time. All angles are
in radians. Longitude is measured from the vernal equinox without reduction modulo `2π`.

For latitude `-π/2 ≤ φ ≤ π/2` and declination `δ = arcsin (sin ε sin L)`, put
`u = sin φ sin δ` and `v = cos φ cos δ`. The sunset angle `h` is zero for `u ≤ -v` (polar
night, including the Sun staying on the horizon), `π` for `u ≥ v` in the remaining polar day
case, and `arccos (-u / v)` otherwise. This avoids dividing by zero even at the poles.
With `Ψ = h u + v sin h` the daily mean at the top of the atmosphere is `Q = S₀ (a/r)² Ψ / π`.
At incident flux `F = S₀ (a/r)²`, the global mean is the intercepted power divided by the
sphere's area, `F π R² / (4π R²) = F / 4` by `EarthScience.global_mean_solar_input_eq` since
`R > 0`. For the global energy `E` on a longitude arc, integrate this mean times `4π R²`
over the corresponding time interval.

The time average of `Q` over `[0, T]` is the longitude integral of `Ψ` from `0` to `2π` times
`S₀ / (2π² √(1 - e²))`. For any real `x ≤ y`, global energy on the arc from `x` to `y` is
`π R² S₀ T / (2π √(1 - e²))` times `y - x`. The equinox-to-equinox arcs `[0, π]` and
`[π, 2π]` receive equal global energy, although their durations differ if `e sin ϖ ≠ 0`.
For all real `l`, `Ψ(φ, l + π) = Ψ(-φ, l)`. The time integral `W` of `Q` on the first arc at `φ`
equals that over the second at `-φ`, and is the integral of `Ψ` over the first arc at `φ`
times `S₀ T / (2π² √(1 - e²))`. None of the three formulas involves `ϖ` on the right.

Source: ATLAS roadmap, *Milankovitch–Berger insolation theorem* (preamble and items 1–3,
`af_fb5b8dc64a685a5fcbaec2ac` at `e1a18a5b6c6a`). The roadmap attributes items 1–3 to
M. Milankovitch (1941, chapters on annual insolation and caloric half-years) (not read; unverified)
and the daily mean to A. L. Berger (1978, pp. 2362–2367, second part on the calculation of
daily insolation) (not read; unverified). -/
public theorem_wanted milankovitch_berger_insolation (R a e T S₀ ε ϖ φ : ℝ)
    (_hR : 0 < R) (ha : 0 < a) (he : e ∈ Set.Ico 0 1) (hT : 0 < T)
    (hφ : φ ∈ Set.Icc (-(π / 2)) (π / 2)) (L : ℝ ≃o ℝ) (hyear : L T = L 0 + 2 * π) :
    let r (l : ℝ) := a * (1 - e ^ 2) / (1 + e * cos (l - ϖ))
    let δ (l : ℝ) := arcsin (sin ε * sin l)
    let Ψ (p l : ℝ) :=
      let u := sin p * sin (δ l)
      let v := cos p * cos (δ l)
      let h := if u ≤ -v then 0 else if v ≤ u then π else arccos (-u / v)
      h * u + v * sin h
    let flux (l : ℝ) := S₀ * (a / r l) ^ 2
    let Q (p l : ℝ) := flux l / π * Ψ p l
    let E (x y : ℝ) := ∫ t in L.symm x..L.symm y, flux (L t) / 4 * (4 * π * R ^ 2)
    let W (p x y : ℝ) := ∫ t in L.symm x..L.symm y, Q p (L t)
    (∀ t : ℝ, HasDerivAt L (2 * π * a ^ 2 * √(1 - e ^ 2) / (T * r (L t) ^ 2)) t) →
      (∫ t in (0 : ℝ)..T, Q φ (L t)) / T =
        S₀ / (2 * π ^ 2 * √(1 - e ^ 2)) * (∫ l in (0 : ℝ)..2 * π, Ψ φ l) ∧
      (∀ x y : ℝ, x ≤ y → E x y =
        π * R ^ 2 * S₀ * T / (2 * π * √(1 - e ^ 2)) * (y - x)) ∧
      E 0 π = E π (2 * π) ∧
      (e * sin ϖ ≠ 0 → L.symm π - L.symm 0 ≠ L.symm (2 * π) - L.symm π) ∧
      (∀ l : ℝ, Ψ φ (l + π) = Ψ (-φ) l) ∧
      W φ 0 π = S₀ * T / (2 * π ^ 2 * √(1 - e ^ 2)) * (∫ l in (0 : ℝ)..π, Ψ φ l) ∧
      W φ 0 π = W (-φ) π (2 * π)

end EarthScience
