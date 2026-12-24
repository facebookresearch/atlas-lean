/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The extinction-free distance modulus

A steady isotropic source of luminosity `L > 0` has flux `L / (4 * π * d ^ 2)` at distance
`d > 0`, and apparent magnitude `-(5 / 2) * logb 10 (L / (4 * π * d ^ 2) / F₀)` for a reference
flux `F₀ > 0`. The magnitudes at two positive distances differ by five times the base-ten logarithm
of the distance ratio, so neither the luminosity nor the reference flux enters. With the reference
distance of ten parsecs this is the distance modulus.

## Main statements

* `WantedExt.Physics.magnitude_sub_magnitude`: for `L > 0`, `F₀ > 0` and distances `d₁ > 0` and
  `d₂ > 0`, the magnitude at `d₁` minus the magnitude at `d₂` is `5 * logb 10 (d₁ / d₂)`.
* `WantedExt.Physics.distance_modulus`: for `L > 0` and `F₀ > 0`, with `m d` the magnitude at `d`
  parsecs and `M = m 10`, every `d > 0` has the distance modulus `m d - M = 5 * logb 10 (d / 10)`,
  its inverse `d / 10 = 10 ^ ((m d - M) / 5)`, and `m (10 * d) = m d + 5`.
-/

namespace WantedExt.Physics

open Real

/-- **Magnitudes at two distances.** For a source of luminosity $L > 0$ and a reference flux
$F_0 > 0$, let $F(d) = L / (4 \pi d^2)$ be the flux and $m(d) = -\frac{5}{2} \log_{10}(F(d) / F_0)$
the apparent magnitude at distance $d > 0$, with $\log_{10}$ the base-ten logarithm. Then for all
$d_1 > 0$ and $d_2 > 0$, $m(d_1) - m(d_2) = 5 \log_{10}(d_1 / d_2)$.

Source: derived here. -/
public theorem magnitude_sub_magnitude {L F₀ d₁ d₂ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    -(5 / 2) * logb 10 (L / (4 * π * d₁ ^ 2) / F₀) -
        -(5 / 2) * logb 10 (L / (4 * π * d₂ ^ 2) / F₀) =
      5 * logb 10 (d₁ / d₂) := by
  have h₁ : L / (4 * π * d₁ ^ 2) / F₀ ≠ 0 := by positivity
  have h₂ : L / (4 * π * d₂ ^ 2) / F₀ ≠ 0 := by positivity
  have hratio : L / (4 * π * d₁ ^ 2) / F₀ / (L / (4 * π * d₂ ^ 2) / F₀) = ((d₁ / d₂) ^ 2)⁻¹ := by
    field_simp
  rw [← mul_sub, ← logb_div h₁ h₂, hratio, logb_inv, logb_pow]
  push_cast
  ring

/-- For a steady isotropic source in transparent Euclidean space, with luminosity `L > 0` in one
passband and reference flux `F₀ > 0`, the flux at distance `d > 0` is `F d = L / (4 * π * d ^ 2)`
and the apparent magnitude is `m d = -(5 / 2) * logb 10 (F d / F₀)`, with `logb 10` the base-ten
logarithm. Distances are numbers of parsecs, so the reference distance `d₀ = 10 pc` is the real
number `10`, and `M = m d₀`. Then for every `d > 0`, the distance modulus is
`m d - M = 5 * logb 10 (d / d₀)`, equivalently `d / d₀ = 10 ^ ((m d - M) / 5)` (real power), which
involves neither `L` nor `F₀`. In particular a tenfold increase of the distance raises the apparent
magnitude by five: `m (10 * d) = m d + 5`.

The statement assumes no extinction, no variability between observations and one passband.

Source: Sloan Digital Sky Survey, [*The Distance Modulus*][sdss]; Andrew Fraknoi, David Morrison
and Sidney C. Wolff, *Astronomy 2e* (OpenStax, 2022), §17.1.

[sdss]: https://voyages.sdss.org/expeditions/expedition-to-the-milky-way/star-clusters/distance-modulus/ -/
public theorem distance_modulus {L F₀ : ℝ} (hL : 0 < L) (hF₀ : 0 < F₀) :
    let F : ℝ → ℝ := fun d => L / (4 * π * d ^ 2)
    let m : ℝ → ℝ := fun d => -(5 / 2) * logb 10 (F d / F₀)
    let d₀ : ℝ := 10
    let M : ℝ := m d₀
    ∀ d : ℝ, 0 < d →
      m d - M = 5 * logb 10 (d / d₀) ∧ d / d₀ = (10 : ℝ) ^ ((m d - M) / 5) ∧
        m (10 * d) = m d + 5 := by
  intro F m d₀ M d hd
  have h₁ : m d - M = 5 * logb 10 (d / d₀) :=
    magnitude_sub_magnitude hL hF₀ hd (by norm_num)
  refine ⟨h₁, ?_, ?_⟩
  · rw [h₁, mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) ≠ 0),
      rpow_logb (by norm_num) (by norm_num) (by positivity)]
  · have h₂ : m (10 * d) - m d = 5 * logb 10 (10 * d / d) :=
      magnitude_sub_magnitude hL hF₀ (by positivity) hd
    rw [mul_div_cancel_right₀ _ hd.ne', logb_self_eq_one (by norm_num)] at h₂
    linarith

end WantedExt.Physics
