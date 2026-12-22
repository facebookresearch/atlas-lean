/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Eddington luminosity

In a radiative layer of a spherical star in hydrostatic equilibrium, write the total pressure as
$P = P_{\mathrm{gas}} + P_{\mathrm{rad}}$. Hydrostatic equilibrium gives
$P'(r) = -G m \rho / r^2$ and radiative diffusion gives
$P_{\mathrm{rad}}'(r) = -\kappa \rho l / (4 \pi c r^2)$, so
$P_{\mathrm{gas}}'(r) = \frac{\rho}{4 \pi c r^2} (\kappa l - 4 \pi c G m)$. The gas-pressure
gradient is therefore negative, zero or positive exactly when the luminosity $l$ is below, at or
above the local Eddington luminosity $4 \pi c G m / \kappa$. Besides the two gradient equations and
the differentiability of both pressures at $r$, the comparison needs only $c$, $r$, $\rho$ and
$\kappa$ positive; the signs of $G$ and $m$ play no role.

## Main results

* `eddington_luminosity_at_radius`: the three-way comparison at one radius, for any real $G$
  and $m$.
* `eddington_luminosity`: the comparison at every radius of a set of radii where the density,
  the enclosed mass and the opacity are positive, and its consequence that a negative
  gas-pressure gradient at every radius of the set forces a luminosity below the Eddington
  value there.

## References

* ATLAS roadmap, *Eddington luminosity*: the statement and the derivation of the gas-pressure
  gradient.
-/

@[expose] public section

namespace WantedExt.Physics

open Real

/-- **The Eddington luminosity at one radius, with no sign condition on $G$ or $m$.** Let $G$,
$c$, $r$, $\rho$, $m$, $\kappa$ and $l$ be real numbers with $c > 0$, $r > 0$, $\rho > 0$ and
$\kappa > 0$, and let $P_{\mathrm{gas}}$ and $P_{\mathrm{rad}}$ be real functions of a real
variable, both differentiable at $r$, such that
$(P_{\mathrm{gas}} + P_{\mathrm{rad}})'(r) = -G m \rho / r^2$ and
$P_{\mathrm{rad}}'(r) = -\kappa \rho l / (4 \pi c r^2)$. Write
$l_{\mathrm{Edd}} = 4 \pi c G m / \kappa$. Then $P_{\mathrm{gas}}'(r) < 0$ exactly when
$l < l_{\mathrm{Edd}}$, $P_{\mathrm{gas}}'(r) = 0$ exactly when $l = l_{\mathrm{Edd}}$, and
$P_{\mathrm{gas}}'(r) > 0$ exactly when $l > l_{\mathrm{Edd}}$.

When $G > 0$ is the gravitational constant, $c$ the speed of light, and $\rho$, $m$, $\kappa$ and
$l$ are the density, the enclosed mass, the Rosseland mean opacity and the luminosity at radius $r$
of a spherical star whose gas and radiation pressures are $P_{\mathrm{gas}}$ and
$P_{\mathrm{rad}}$, the two equations are hydrostatic equilibrium and radiative diffusion, and
$l_{\mathrm{Edd}}$ is the local Eddington luminosity.

Source: derived here, generalizing the theorem of the ATLAS roadmap page *Eddington luminosity*,
which states it for a spherical star, with $G$ the gravitational constant and $m > 0$. -/
theorem eddington_luminosity_at_radius {G c r ρ m κ l : ℝ} {Pgas Prad : ℝ → ℝ} (hc : 0 < c)
    (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ) (hgas : DifferentiableAt ℝ Pgas r)
    (hrad : DifferentiableAt ℝ Prad r)
    (hHydro : deriv (fun s => Pgas s + Prad s) r = -G * m * ρ / r ^ 2)
    (hDiff : deriv Prad r = -κ * ρ * l / (4 * π * c * r ^ 2)) :
    (deriv Pgas r < 0 ↔ l < 4 * π * c * G * m / κ) ∧
      (deriv Pgas r = 0 ↔ l = 4 * π * c * G * m / κ) ∧
      (0 < deriv Pgas r ↔ 4 * π * c * G * m / κ < l) := by
  have hk : 0 < ρ / (4 * π * c * r ^ 2) := by positivity
  have hD : deriv Pgas r = ρ / (4 * π * c * r ^ 2) * (l * κ - 4 * π * c * G * m) := by
    have hsum : deriv Pgas r + deriv Prad r = -G * m * ρ / r ^ 2 := by
      rw [← deriv_add hgas hrad]
      exact hHydro
    rw [hDiff] at hsum
    have hπ : π ≠ 0 := pi_ne_zero
    field_simp at hsum ⊢
    linarith
  rw [hD, lt_div_iff₀ hκ, eq_div_iff hκ.ne', div_lt_iff₀ hκ]
  refine ⟨⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg hk (sub_neg.2 h)⟩, ?_, ?_⟩
  · by_contra h'
    have := mul_nonneg hk.le (sub_nonneg.2 (not_lt.1 h'))
    linarith
  · rw [mul_eq_zero, or_iff_right hk.ne', sub_eq_zero]
  · rw [mul_pos_iff_of_pos_left hk, sub_pos]

-- `eddington_luminosity` applies `eddington_luminosity_at_radius` at each radius of `S`; it uses
-- neither `hG` nor the positivity of `m r`, which the statement keeps from the page's setting.
set_option linter.unusedVariables false in
/-- Let a spherical star be in hydrostatic equilibrium, with total pressure `P = Pgas + Prad`
(physically `Prad = a T ^ 4 / 3`; this relation is background, not a hypothesis, and the
statement only uses the two gradient equations below), at radii `r` of a set `S` of positive
radii at which the density `ρ r`, the enclosed mass `m r` and the Rosseland mean opacity `κ r` are
positive, `Pgas` and `Prad` are differentiable, and, with `G` the gravitational constant, `c` the
speed of light and `l r` the luminosity through the sphere of radius `r`,

* `deriv (Pgas + Prad) r = -G * m r * ρ r / r ^ 2` (hydrostatic equilibrium), and
* `deriv Prad r = -κ r * ρ r * l r / (4 * π * c * r ^ 2)` (radiative diffusion).

Then at every `r ∈ S`, with `lEdd r = 4 * π * c * G * m r / κ r`, the gas-pressure gradient
`deriv Pgas r` is negative exactly when `l r < lEdd r`, zero exactly when `l r = lEdd r`, and
positive exactly when `l r > lEdd r`. Hence if the gradient is negative at every radius in `S`, the
luminosity is below the local Eddington value `lEdd` throughout `S`.

The page's numerical value of the electron-scattering Eddington luminosity is not stated here.

Source: O. R. Pols, [*Stellar Structure and Evolution*][pols], lecture notes, Utrecht University
(2011), §5.4, Eqs. (5.36)–(5.38).

[pols]: https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf -/
@[nolint unusedArguments]
theorem eddington_luminosity {G c : ℝ} (hG : 0 < G) (hc : 0 < c)
    (Pgas Prad ρ m κ l : ℝ → ℝ) (S : Set ℝ)
    (hr : ∀ r ∈ S, 0 < r ∧ 0 < ρ r ∧ 0 < m r ∧ 0 < κ r ∧
      DifferentiableAt ℝ Pgas r ∧ DifferentiableAt ℝ Prad r)
    (hHydro : ∀ r ∈ S, deriv (fun s => Pgas s + Prad s) r = -G * m r * ρ r / r ^ 2)
    (hDiff : ∀ r ∈ S, deriv Prad r = -κ r * ρ r * l r / (4 * π * c * r ^ 2)) :
    let lEdd : ℝ → ℝ := fun r => 4 * π * c * G * m r / κ r
    (∀ r ∈ S, (deriv Pgas r < 0 ↔ l r < lEdd r) ∧ (deriv Pgas r = 0 ↔ l r = lEdd r) ∧
      (0 < deriv Pgas r ↔ lEdd r < l r)) ∧
    ((∀ r ∈ S, deriv Pgas r < 0) → ∀ r ∈ S, l r < lEdd r) := by
  intro lEdd
  have key : ∀ r ∈ S, (deriv Pgas r < 0 ↔ l r < lEdd r) ∧ (deriv Pgas r = 0 ↔ l r = lEdd r) ∧
      (0 < deriv Pgas r ↔ lEdd r < l r) := by
    intro r hrS
    obtain ⟨hr0, hρ, -, hκ, hgas, hrad⟩ := hr r hrS
    exact eddington_luminosity_at_radius hc hr0 hρ hκ hgas hrad (hHydro r hrS) (hDiff r hrS)
  exact ⟨key, fun hneg r hrS => (key r hrS).1.1 (hneg r hrS)⟩

end WantedExt.Physics
