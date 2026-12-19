/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Temperature of a gray atmosphere in the Eddington approximation

Let $J, H, K$ (the zeroth, first and second angular moments of the radiation intensity,
respectively) be continuously differentiable on $[0, \infty)$ and $S$ (the source function)
continuous there, as functions of the optical depth $\tau$. Suppose that for $\tau \ge 0$ they
satisfy the moment equations $dH/d\tau = J - S$ and $dK/d\tau = H$, radiative equilibrium $J = S$,
the Eddington closure $K = J/3$, and the surface condition $J(0) = 2H(0)$. Then $H$ is a constant
$H_0$ and $J(\tau) = 3H_0(\tau + 2/3)$. If moreover $S = \sigma T^4/\pi$ with $\sigma > 0$ and
$T > 0$, and $T_{\mathrm{eff}} > 0$ satisfies $4\pi H_0 = \sigma T_{\mathrm{eff}}^4$, then
$T(\tau)^4 = \tfrac34 T_{\mathrm{eff}}^4(\tau + 2/3)$, so $T(2/3) = T_{\mathrm{eff}}$ and
$T(0) = 2^{-1/4} T_{\mathrm{eff}}$ (`WantedExt.Physics.grayAtmosphere_eddington`).

## Main results

* `WantedExt.Physics.grayAtmosphere_eddington`: the temperature stratification of a gray
  atmosphere in the Eddington approximation.

## Implementation notes

Radiative equilibrium makes the derivative of $H$ vanish, so $H$ is constant on $[0, \infty)$ by
`constant_of_has_deriv_right_zero` applied on each interval $[0, \tau]$; the same argument
applied to $K(\tau) - H_0 \tau$ makes $K$ affine. The closure and the surface condition then give
$J$, and the temperature follows by taking fourth roots of positive numbers. The assumptions that
$J$ is continuously differentiable and that $S$ is continuous are not used: on $[0, \infty)$ they
follow from the closure, $J = 3K$, and from radiative equilibrium, $S = J$.

## References

* S. Srinivasan, *Stellar Atmospheres*, lecture notes, Instituto de Radioastronomía y Astrofísica,
  Universidad Nacional Autónoma de México (2020), Lecture 05, slides 4, 7, 8, 9 and 10.
  https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf
-/

open Set Real

namespace WantedExt.Physics

/-- Let `τ ≥ 0` be the gray optical depth measured inward from the surface, and let `J, H, K` (the
zeroth, first and second angular moments of the radiation intensity, respectively) be continuously
differentiable on `[0, ∞)` and `S` (the source function) continuous on `[0, ∞)`. Suppose that, for
`τ ≥ 0`, they satisfy the moment equations `dH/dτ = J - S` and `dK/dτ = H` of the gray transfer
equation, radiative equilibrium `J = S`, the Eddington closure `K = J / 3`, and the surface
condition `J 0 = 2 * H 0` (the two-stream Eddington field with no incident radiation), with
derivatives on `[0, ∞)`. Then `H` is a constant `H₀` and `J τ = 3 * H₀ * (τ + 2 / 3)` for `τ ≥ 0`.
If moreover the atmosphere is in local thermodynamic equilibrium, `S τ = σ * T τ ^ 4 / π` with
`σ > 0` the Stefan–Boltzmann constant and `T τ > 0`, and `Teff > 0` is defined by the flux
`4 * π * H₀ = σ * Teff ^ 4`, then `T τ ^ 4 = (3 / 4) * Teff ^ 4 * (τ + 2 / 3)` for `τ ≥ 0`, so
`T (2 / 3) = Teff` and the surface temperature is `T 0 = 2 ^ (-1 / 4 : ℝ) * Teff`.

The assumptions that `J` is continuously differentiable and that `S` is continuous are redundant:
on `[0, ∞)`, the closure gives `J = 3 * K` and radiative equilibrium gives `S = J`.

Source: S. Srinivasan, [*Stellar Atmospheres*][srinivasan], lecture notes, Instituto de
Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México (2020), Lecture 05, slides
4, 7, 8, 9 and 10 ("Moments for some standard Iν(μ)", "Grey atmospheres", "Moments of the RT
equation for GLPP atmospheres", "The Eddington Approximation(s)", "GLPP + Edd. Application #1:
Temperature Stratification"). The regularity assumptions are introduced here, and the source gives
the surface temperature as `0.841 * Teff`; the exact value `2 ^ (-1 / 4 : ℝ) * Teff` and the
redundancy of the assumptions on `J` and `S` are derived here.

[srinivasan]: https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf -/
public theorem grayAtmosphere_eddington (J H K S : ℝ → ℝ) (_hJ : ContDiffOn ℝ 1 J (Ici 0))
    (hH : ContDiffOn ℝ 1 H (Ici 0)) (hK : ContDiffOn ℝ 1 K (Ici 0)) (_hS : ContinuousOn S (Ici 0))
    (hdH : ∀ τ ∈ Ici (0 : ℝ), derivWithin H (Ici 0) τ = J τ - S τ)
    (hdK : ∀ τ ∈ Ici (0 : ℝ), derivWithin K (Ici 0) τ = H τ)
    (hEq : ∀ τ ∈ Ici (0 : ℝ), J τ = S τ) (hClosure : ∀ τ ∈ Ici (0 : ℝ), K τ = J τ / 3)
    (hSurface : J 0 = 2 * H 0) :
    ∃ H₀ : ℝ, (∀ τ ∈ Ici (0 : ℝ), H τ = H₀) ∧ (∀ τ ∈ Ici (0 : ℝ), J τ = 3 * H₀ * (τ + 2 / 3)) ∧
      ∀ (σ : ℝ) (T : ℝ → ℝ) (Teff : ℝ), 0 < σ → (∀ τ ∈ Ici (0 : ℝ), 0 < T τ) →
        (∀ τ ∈ Ici (0 : ℝ), S τ = σ * T τ ^ 4 / π) → 0 < Teff → 4 * π * H₀ = σ * Teff ^ 4 →
        (∀ τ ∈ Ici (0 : ℝ), T τ ^ 4 = 3 / 4 * Teff ^ 4 * (τ + 2 / 3)) ∧ T (2 / 3) = Teff ∧
          T 0 = (2 : ℝ) ^ (-1 / 4 : ℝ) * Teff := by
  -- The flux `H` has vanishing right derivative, so it is constant on `[0, ∞)`.
  have hHd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt H 0 (Ici x) x := by
    intro x hx
    have h := ((hH.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
    rw [hdH x hx, hEq x hx, sub_self] at h
    exact h.mono (Ici_subset_Ici.mpr hx)
  have hHc : ∀ τ ∈ Ici (0 : ℝ), H τ = H 0 := fun τ hτ =>
    constant_of_has_deriv_right_zero (hH.continuousOn.mono Icc_subset_Ici_self)
      (fun x hx => hHd x hx.1) τ ⟨hτ, le_rfl⟩
  -- With `dK/dτ = H₀`, the function `K τ - H₀ τ` is constant on `[0, ∞)`.
  have hKd : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => K τ - H 0 * τ) 0 (Ici x) x := by
    intro x hx
    have h := ((hK.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
    rw [hdK x hx, hHc x hx] at h
    have h' := h.sub ((hasDerivAt_id' x).const_mul (H 0)).hasDerivWithinAt
    rw [mul_one, sub_self] at h'
    exact h'.mono (Ici_subset_Ici.mpr hx)
  have hKc : ∀ τ ∈ Ici (0 : ℝ), K τ - H 0 * τ = K 0 - H 0 * 0 := fun τ hτ =>
    constant_of_has_deriv_right_zero
      ((hK.continuousOn.sub (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self)
      (fun x hx => hKd x hx.1) τ ⟨hτ, le_rfl⟩
  -- The closure and the surface condition give the mean intensity.
  have hJ' : ∀ τ ∈ Ici (0 : ℝ), J τ = 3 * H 0 * (τ + 2 / 3) := by
    intro τ hτ
    linear_combination
      (-3) * hClosure τ hτ + 3 * hKc τ hτ + 3 * hClosure 0 self_mem_Ici + hSurface
  refine ⟨H 0, hHc, hJ', ?_⟩
  intro σ T Teff hσ hT hST hTeff hflux
  have hπ : 0 < π := pi_pos
  -- The temperature stratification.
  have key : ∀ τ ∈ Ici (0 : ℝ), T τ ^ 4 = 3 / 4 * Teff ^ 4 * (τ + 2 / 3) := by
    intro τ hτ
    have h1 : σ * T τ ^ 4 = π * (3 * H 0 * (τ + 2 / 3)) := by
      rw [← hJ' τ hτ, hEq τ hτ, hST τ hτ]
      field_simp
    have h2 : σ * T τ ^ 4 = σ * (3 / 4 * Teff ^ 4 * (τ + 2 / 3)) := by
      rw [h1]
      linear_combination (3 / 4 * (τ + 2 / 3)) * hflux
    exact mul_left_cancel₀ hσ.ne' h2
  refine ⟨key, ?_, ?_⟩
  · -- At `τ = 2 / 3`, the fourth powers of `T (2 / 3)` and `Teff` agree.
    have h : T (2 / 3) ^ 4 = Teff ^ 4 := by
      rw [key (2 / 3) (by norm_num)]
      ring
    exact (pow_left_inj₀ (hT _ (by norm_num)).le hTeff.le (by norm_num)).mp h
  · -- At the surface, `T 0 ^ 4 = Teff ^ 4 / 2`.
    have h2 : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg_one]
    have h : T 0 ^ 4 = ((2 : ℝ) ^ (-1 / 4 : ℝ) * Teff) ^ 4 := by
      rw [key 0 self_mem_Ici, mul_pow, h2]
      ring
    exact (pow_left_inj₀ (hT 0 self_mem_Ici).le (by positivity) (by norm_num)).mp h

end WantedExt.Physics
