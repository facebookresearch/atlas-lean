/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.ControlAffineAveraging
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Energy flux of surface waves

For two linear travelling modes, mean power is mean energy times group velocity.

## i. Overview

Use velocity `-∇φ` and pressure perturbation `ρ φₜ` in each fluid. We integrate in height
first, then take the time mean at a fixed horizontal position. The gravity wave carries
energy by pressure work alone. For the capillary wave, pressure accounts for only a third
of the flux; the rest is work done by interfacial tension.

## ii. Key results

* `FluidDynamics.gravityWave_energyFlux`: finite-depth gravity wave.
* `FluidDynamics.capillaryWave_energyFlux`: pure capillary wave between two half-planes.

## iii. Table of contents

* A. Averaging the two quadratures
* B. Gravity waves
* C. Capillary waves

## iv. References

* [H. Lamb, *Hydrodynamics* (6th ed., Arts. 227–230, 236–237,
  266)][lamb1932hydrodynamics] (not read; unverified).
* [Lord Rayleigh, *The Theory of Sound* (vol. I, 2nd ed., Appendix,
  pp. 475, 477)][rayleigh1894soundI] (not read; unverified).

## A. Averaging the two quadratures
-/

public section

namespace FluidDynamics

open Real MeasureTheory MathlibExt.Analysis.ODE.ControlAffineAveraging

private lemma phase_x (k x w t : ℝ) : HasDerivAt (fun X => k * X - w * t) k x := by
  have hd : HasDerivAt (fun X => k * X - w * t) (k * 1 - 0) x :=
    ((hasDerivAt_id' x).const_mul k).sub (hasDerivAt_const x (w * t))
  simpa using hd

private lemma wave_mean {w : ℝ} (hw : 0 < w) (u A B : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t, f t = A * sin (u - w * t) ^ 2 + B * cos (u - w * t) ^ 2) :
    periodMean (2 * π / w) f = (A + B) / 2 := by
  have hT : w * (2 * π / w) = 2 * π := by field_simp
  rw [periodMean, funext hf, intervalIntegral.integral_add
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (fun s => sin s ^ 2) hw.ne',
    intervalIntegral.integral_comp_sub_mul (fun s => cos s ^ 2) hw.ne', hT,
    show u - w * 0 = u by simp, integral_sin_sq, integral_cos_sq, sin_sub_two_pi, cos_sub_two_pi]
  simp only [smul_eq_mul]
  field_simp
  ring

/-! ## B. Gravity waves -/

-- A single primitive handles both components of kinetic energy and the pressure work.
private lemma gravity_depth {k : ℝ} (hk : 0 < k) (h A B : ℝ) {f : ℝ → ℝ}
    (hf : ∀ y, f y = A * cosh (k * (y + h)) ^ 2 + B * sinh (k * (y + h)) ^ 2) :
    let D := sinh (k * h) * cosh (k * h) / k
    (∫ y in -h..0, f y) = A * ((D + h) / 2) + B * ((D - h) / 2) := by
  intro D
  let P := fun y => (A + B) / (2 * k) * (sinh (k * (y + h)) * cosh (k * (y + h))) +
    (A - B) / 2 * y
  have hd (y : ℝ) : HasDerivAt P (f y) y := by
    have hv := ((hasDerivAt_id' y).add_const h).const_mul k
    rw [hf]
    convert ((hv.sinh.mul hv.cosh).const_mul ((A + B) / (2 * k))).add
      ((hasDerivAt_id' y).const_mul ((A - B) / 2)) using 1
    field_simp
    linear_combination (A - B) * cosh_sq_sub_sinh_sq (k * (y + h))
  have hc : Continuous f := by rw [funext hf]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hc.intervalIntegrable _ _)]
  simp only [P, D, neg_add_cancel, mul_zero, sinh_zero, zero_mul, zero_add]
  ring

private lemma gravity_group {g h k : ℝ} (hg : 0 < g) (hh : 0 < h) (hk : 0 < k) :
    let ω := fun q => √(g * q * tanh (q * h))
    HasDerivAt ω (ω k / k / 2 * (1 + 2 * k * h / sinh (2 * k * h))) k := by
  intro ω
  have hs := sinh_pos_iff.mpr (mul_pos hk hh)
  have hc := cosh_pos (k * h)
  have hp : 0 < g * k * tanh (k * h) := by rw [tanh_eq_sinh_div_cosh]; positivity
  have hw : 0 < ω k := sqrt_pos.mpr hp
  have hth := (hasDerivAt_tanh (k * h)).comp k ((hasDerivAt_id' k).mul_const h)
  have hd : HasDerivAt (fun q => g * q * tanh (q * h))
      (g * 1 * tanh (k * h) + g * k * ((1 - tanh (k * h) ^ 2) * (1 * h))) k :=
    ((hasDerivAt_id' k).const_mul g).mul hth
  have ht : 1 - tanh (k * h) ^ 2 = 1 / cosh (k * h) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    exact cosh_sq_sub_sinh_sq _
  convert hd.sqrt hp.ne' using 1
  change ω k / k / 2 * (1 + 2 * k * h / sinh (2 * k * h)) =
    (g * 1 * tanh (k * h) + g * k * ((1 - tanh (k * h) ^ 2) * (1 * h))) / (2 * ω k)
  rw [ht, mul_assoc 2 k h, sinh_two_mul]
  field_simp
  rw [show ω k ^ 2 = g * k * tanh (k * h) from sq_sqrt hp.le, tanh_eq_sinh_div_cosh]
  field_simp

/-- **Energy flux at group velocity for surface gravity waves.** In the linear irrotational
mode of a homogeneous inviscid incompressible layer at rest, the bed is at `-h` and the free
surface at `0` has constant external pressure and no tension. Take positive density `ρ`,
gravity `g`, depth `h`, amplitude `a` and wavenumber `k`. Write `ω = √(g k tanh(kh))`,
`ψ = kx - ωt` and `c = ω/k`. Use `η = a sin ψ` and
`φ = (ga/ω) cosh(k(y+h)) cos ψ / cosh(kh)` with velocity `-∇φ`. At fixed `x`, let
$\langle\cdot\rangle$ denote the time mean from `0` to `2π/ω`. The mean energy per area
combines gravitational energy at the surface with kinetic energy throughout the layer:

$$
E = \left\langle \frac{\rho g}{2}\eta^2
  + \frac{\rho}{2}\int_{-h}^0 (\phi_x^2 + \phi_y^2)\,dy \right\rangle.
$$

The pressure perturbation is $\rho\phi_t$. Its mean work per unit time and crest length is

$$
F = \left\langle \int_{-h}^0 (\rho\phi_t)(-\phi_x)\,dy \right\rangle.
$$

Then `E = ρ g a² / 2` and `F = E ω'(k)` with `ω'(k) = (c/2)(1 + 2kh/sinh(2kh))`.

The integrals use Lebesgue measure. In Lean a nonintegrable function has integral zero,
`deriv` is zero where no derivative exists, `√x = 0` for `x < 0` and division by zero gives
zero. Here the mode is smooth, the frequency is positive and `HasDerivAt` supplies the
classical group velocity. Positivity of `ρ` and `a` describes the physical mode;
the identities are algebraic in both parameters.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Art. 227 (1)–(6), Art. 228 (4)–(5), pp. 363–364;
Art. 229 (11)–(12), p. 369; Art. 230, pp. 369–370; Art. 236 (1)–(5), p. 381; Art. 237 (8)–(12),
p. 383)][lamb1932hydrodynamics] (not read; unverified).

Source: [Lord Rayleigh, *The Theory of Sound* (vol. I, 2nd ed., Appendix (1), p. 475,
ratio before (4) and (4)–(8), p. 477)][rayleigh1894soundI] (not read; unverified). -/
theorem gravityWave_energyFlux (ρ g h a k x : ℝ) (_hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h)
    (_ha : 0 < a) (hk : 0 < k) :
    let ω := fun q => √(g * q * tanh (q * h))
    let w := ω k
    let c := w / k
    let T := 2 * π / w
    let η := fun t => a * sin (k * x - w * t)
    let φ := fun X y t => g * a / w / cosh (k * h) * cosh (k * (y + h)) * cos (k * X - w * t)
    let E := periodMean T fun t => ρ * g / 2 * η t ^ 2 + ρ / 2 *
      ∫ y in -h..0, deriv (fun X => φ X y t) x ^ 2 + deriv (fun Y => φ x Y t) y ^ 2
    let F := periodMean T fun t =>
      ∫ y in -h..0, ρ * deriv (φ x y) t * (-deriv (fun X => φ X y t) x)
    let v := c / 2 * (1 + 2 * k * h / sinh (2 * k * h))
    E = ρ * g * a ^ 2 / 2 ∧ F = E * deriv ω k ∧ F = E * v ∧ HasDerivAt ω v k := by
  intro ω w c T η φ E F v
  have hs := sinh_pos_iff.mpr (mul_pos hk hh)
  have hc := cosh_pos (k * h)
  have hp : 0 < g * k * tanh (k * h) := by rw [tanh_eq_sinh_div_cosh]; positivity
  have hw : 0 < w := sqrt_pos.mpr hp
  have hw2 : w ^ 2 = g * k * tanh (k * h) := sq_sqrt hp.le
  let b := g * a / w / cosh (k * h)
  let D := sinh (k * h) * cosh (k * h) / k
  have hb : (b * k) ^ 2 * D = g * a ^ 2 := by
    dsimp only [b, D]
    field_simp
    rw [hw2, tanh_eq_sinh_div_cosh]
    field_simp
  have dx (y t : ℝ) : deriv (fun X => φ X y t) x =
      -(b * k) * cosh (k * (y + h)) * sin (k * x - w * t) := by
    rw [((phase_x k x w t).cos.const_mul
      (b * cosh (k * (y + h)))).deriv]
    ring
  have dy (y t : ℝ) : deriv (fun Y => φ x Y t) y =
      b * k * sinh (k * (y + h)) * cos (k * x - w * t) := by
    rw [(((((hasDerivAt_id' y).add_const h).const_mul k).cosh.const_mul b).mul_const
      (cos (k * x - w * t))).deriv]
    ring
  have dt (y t : ℝ) : deriv (φ x y) t =
      b * w * cosh (k * (y + h)) * sin (k * x - w * t) := by
    rw [((((hasDerivAt_id' t).const_mul w).const_sub (k * x)).cos.const_mul
      (b * cosh (k * (y + h)))).deriv]
    ring
  have hE : E = ρ * g * a ^ 2 / 2 := by
    refine Eq.trans (wave_mean hw (k * x)
      (ρ * g / 2 * a ^ 2 + ρ / 2 * (b * k) ^ 2 * ((D + h) / 2))
      (ρ / 2 * (b * k) ^ 2 * ((D - h) / 2)) ?_) ?_
    · intro t
      simp only [η, dx, dy]
      rw [gravity_depth hk h ((b * k) ^ 2 * sin (k * x - w * t) ^ 2)
        ((b * k) ^ 2 * cos (k * x - w * t) ^ 2) (by intro y; ring)]
      unfold D
      ring
    · linear_combination ρ / 4 * hb
  have hF : F = E * v := by
    refine Eq.trans (wave_mean hw (k * x) (ρ * (b * w) * (b * k) * ((D + h) / 2)) 0 ?_) ?_
    · intro t
      simp only [dx, dt]
      rw [gravity_depth hk h (ρ * (b * w) * (b * k) * sin (k * x - w * t) ^ 2)
        0 (by intro y; ring)]
      unfold D
      ring
    · have hD : 0 < D := by unfold D; positivity
      have h2 : sinh (2 * k * h) = 2 * k * D := by
        rw [mul_assoc 2 k h, sinh_two_mul]
        unfold D
        field_simp
      rw [hE, show ρ * g * a ^ 2 = ρ * ((b * k) ^ 2 * D) by rw [hb]; ring]
      unfold v c
      rw [h2]
      field_simp
      ring
  have hv : HasDerivAt ω v k := gravity_group hg hh hk
  exact ⟨hE, by rw [hv.deriv, hF], hF, hv⟩

/-! ## C. Capillary waves -/

-- The sign of q selects the decaying exponential on the chosen half-line.
private lemma capillary_layer (ρ b w x t : ℝ) {k q : ℝ} (hk : 0 < k) (hq : q ^ 2 = k ^ 2)
    {S : Set ℝ} (hm : (∫ y in S, exp (2 * q * y)) = 1 / (2 * k)) :
    let φ := fun X y s => b * exp (q * y) * sin (k * X - w * s)
    (∫ y in S, deriv (fun X => φ X y t) x ^ 2 + deriv (fun Y => φ x Y t) y ^ 2) =
        b ^ 2 * k / 2 ∧
      (∫ y in S, ρ * deriv (φ x y) t * (-deriv (fun X => φ X y t) x)) =
        ρ * b ^ 2 * w / 2 * cos (k * x - w * t) ^ 2 := by
  intro φ
  have dx (y : ℝ) : deriv (fun X => φ X y t) x =
      b * exp (q * y) * (cos (k * x - w * t) * k) :=
    ((phase_x k x w t).sin.const_mul (b * exp (q * y))).deriv
  have dy (y : ℝ) : deriv (fun Y => φ x Y t) y =
      b * (exp (q * y) * (q * 1)) * sin (k * x - w * t) :=
    ((((hasDerivAt_id' y).const_mul q).exp.const_mul b).mul_const (sin (k * x - w * t))).deriv
  have dt (y : ℝ) : deriv (φ x y) t =
      b * exp (q * y) * (cos (k * x - w * t) * -(w * 1)) :=
    ((((hasDerivAt_id' t).const_mul w).const_sub (k * x)).sin.const_mul (b * exp (q * y))).deriv
  have scale (A : ℝ) {f : ℝ → ℝ} (hf : ∀ y, f y = A * exp (q * y) ^ 2) :
      (∫ y in S, f y) = A * (1 / (2 * k)) := by
    have he (y : ℝ) : exp (q * y) ^ 2 = exp (2 * q * y) := by
      rw [sq, ← exp_add, two_mul, add_mul]
    simp only [hf, he, integral_const_mul, hm]
  constructor
  · refine Eq.trans (scale (b ^ 2 * k ^ 2) ?_) ?_
    · intro y
      rw [dx, dy]
      simp only [mul_pow, hq, mul_one]
      linear_combination b ^ 2 * k ^ 2 * exp (q * y) ^ 2 * sin_sq_add_cos_sq (k * x - w * t)
    · field_simp
  · refine Eq.trans (scale (ρ * b ^ 2 * k * w * cos (k * x - w * t) ^ 2) ?_) ?_
    · intro y
      rw [dx, dt]
      ring
    · field_simp

/-- **Pressure work and surface work in the energy flux of a capillary wave.** Two inviscid
incompressible fluids of constant positive densities `ρ₁` below and `ρ₂` above meet at `y = 0`.
For the linear irrotational mode about rest with no gravity, tension `γ > 0`, amplitude `a > 0`
and wavenumber `k > 0`, set `ω = √(γ k³ / (ρ₁ + ρ₂))`, `c = ω/k` and `ψ = kx - ωt`. The
interface displacement is `η = a cos ψ`; the potentials are `φ₁ = -ac exp(ky) sin ψ` below
and `φ₂ = ac exp(-ky) sin ψ` above. Use velocity `-∇φ` in each fluid. At fixed `x`, write
$\langle\cdot\rangle$ for the time mean from `0` to `2π/ω`. Write
$|\nabla\phi_j|^2 = (\partial_x\phi_j)^2 + (\partial_y\phi_j)^2$. The mean energy per area
includes the kinetic energy of each fluid and the energy of the displaced interface:

$$
E = \left\langle
  \frac{\rho_1}{2}\int_{y<0} |\nabla\phi_1|^2\,dy
  + \frac{\rho_2}{2}\int_{y>0} |\nabla\phi_2|^2\,dy
  + \frac{\gamma}{2}\eta_x^2 \right\rangle.
$$

Pressure and tension contribute the following mean rightward powers per unit width:

$$
\begin{aligned}
F_p &= \left\langle
  \int_{y<0} (\rho_1\partial_t\phi_1)(-\partial_x\phi_1)\,dy
  + \int_{y>0} (\rho_2\partial_t\phi_2)(-\partial_x\phi_2)\,dy \right\rangle, \\
F_\gamma &= \langle -\gamma\eta_x\eta_t \rangle.
\end{aligned}
$$

Then `E = γ k² a² / 2` and `Fp = c E / 2`. Tension work is `γ k² c a² sin² ψ` with mean
`Fγ = c E`, giving `Fp + Fγ = ω'(k) E = 3 c E / 2`.

Integrals are Lebesgue integrals; nonintegrable integrands, missing derivatives, negative
radicands of real square roots and division by zero give zero in Lean. Here the exponentials
are integrable on their respective half-lines, the dispersion derivative exists and the period
is positive. Positivity of `a` fixes the physical amplitude, not an algebraic restriction.

Source: [H. Lamb, *Hydrodynamics* (6th ed., Art. 266 (1)–(6), pp. 456–457; (7)–(12),
(14)–(16), p. 457; (17)–(21) and comparison after (21),
p. 458)][lamb1932hydrodynamics] (not read; unverified). -/
theorem capillaryWave_energyFlux (ρ₁ ρ₂ γ a k x : ℝ) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂)
    (hγ : 0 < γ) (_ha : 0 < a) (hk : 0 < k) :
    let ω := fun q => √(γ * q ^ 3 / (ρ₁ + ρ₂))
    let w := ω k
    let c := w / k
    let T := 2 * π / w
    let η := fun X t => a * cos (k * X - w * t)
    let φ₁ := fun X y t => -(a * c) * exp (k * y) * sin (k * X - w * t)
    let φ₂ := fun X y t => a * c * exp (-k * y) * sin (k * X - w * t)
    let K := fun (φ : ℝ → ℝ → ℝ → ℝ) (S : Set ℝ) t =>
      ∫ y in S, deriv (fun X => φ X y t) x ^ 2 + deriv (fun Y => φ x Y t) y ^ 2
    let P := fun (φ : ℝ → ℝ → ℝ → ℝ) (S : Set ℝ) (ρ t : ℝ) =>
      ∫ y in S, ρ * deriv (φ x y) t * (-deriv (fun X => φ X y t) x)
    let E := periodMean T fun t => ρ₁ / 2 * K φ₁ (Set.Iio 0) t + ρ₂ / 2 * K φ₂ (Set.Ioi 0) t +
      γ / 2 * deriv (fun X => η X t) x ^ 2
    let Fp := periodMean T fun t => P φ₁ (Set.Iio 0) ρ₁ t + P φ₂ (Set.Ioi 0) ρ₂ t
    let Fγ := periodMean T fun t => -γ * deriv (fun X => η X t) x * deriv (η x) t
    E = γ * k ^ 2 * a ^ 2 / 2 ∧ Fp = c * E / 2 ∧
      Fγ = periodMean T (fun t => γ * k ^ 2 * c * a ^ 2 * sin (k * x - w * t) ^ 2) ∧
      Fγ = c * E ∧ Fp + Fγ = deriv ω k * E ∧ Fp + Fγ = 3 / 2 * c * E ∧
      HasDerivAt ω (3 / 2 * c) k := by
  intro ω w c T η φ₁ φ₂ K P E Fp Fγ
  have hp : 0 < γ * k ^ 3 / (ρ₁ + ρ₂) := by positivity
  have hw : 0 < w := sqrt_pos.mpr hp
  have hw2 : w ^ 2 = γ * k ^ 3 / (ρ₁ + ρ₂) := sq_sqrt hp.le
  have hv : HasDerivAt ω (3 / 2 * c) k := by
    have hd := ((hasDerivAt_pow 3 k).const_mul γ).div_const (ρ₁ + ρ₂)
    convert hd.sqrt hp.ne' using 1
    change 3 / 2 * (w / k) = γ * (↑(3 : ℕ) * k ^ (3 - 1)) / (ρ₁ + ρ₂) / (2 * w)
    norm_num
    field_simp
    rw [hw2]
    field_simp
  have hb : (ρ₁ + ρ₂) * (a * c) ^ 2 * k = γ * k ^ 2 * a ^ 2 := by
    unfold c
    field_simp
    rw [hw2]
    field_simp
  have hm₁ : (∫ y in Set.Iio (0 : ℝ), exp (2 * k * y)) = 1 / (2 * k) := by
    rw [← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic (by positivity), mul_zero, exp_zero]
  have hm₂ : (∫ y in Set.Ioi (0 : ℝ), exp (2 * -k * y)) = 1 / (2 * k) := by
    rw [integral_exp_mul_Ioi (by simp [hk]), mul_zero, exp_zero, mul_neg, neg_div_neg_eq]
  have hl (t : ℝ) := capillary_layer ρ₁ (-(a * c)) w x t hk rfl hm₁
  have hu (t : ℝ) := capillary_layer ρ₂ (a * c) w x t hk (neg_sq k) hm₂
  have dx (t : ℝ) : deriv (fun X => η X t) x = a * (-sin (k * x - w * t) * k) :=
    ((phase_x k x w t).cos.const_mul a).deriv
  have dt (t : ℝ) : deriv (η x) t = a * (-sin (k * x - w * t) * -(w * 1)) :=
    ((((hasDerivAt_id' t).const_mul w).const_sub (k * x)).cos.const_mul a).deriv
  have hE : E = γ * k ^ 2 * a ^ 2 / 2 := by
    refine Eq.trans (wave_mean hw (k * x) (3 * γ * k ^ 2 * a ^ 2 / 4)
      (γ * k ^ 2 * a ^ 2 / 4) ?_) (by ring)
    intro t
    unfold K φ₁ φ₂
    rw [(hl t).1, (hu t).1, dx]
    linear_combination hb / 4 - γ * k ^ 2 * a ^ 2 / 4 * sin_sq_add_cos_sq (k * x - w * t)
  have hFp : Fp = c * E / 2 := by
    refine Eq.trans (wave_mean hw (k * x) 0 (c * E) ?_) (by ring)
    intro t
    unfold P φ₁ φ₂
    rw [(hl t).2, (hu t).2, hE, show w = c * k by unfold c; field_simp]
    linear_combination c * cos (k * x - c * k * t) ^ 2 / 2 * hb
  have hwork : Fγ = periodMean T (fun t => γ * k ^ 2 * c * a ^ 2 * sin (k * x - w * t) ^ 2) := by
    unfold Fγ
    congr 1
    funext t
    rw [dx, dt]
    unfold c
    field_simp
  have hFγ : Fγ = c * E := by
    rw [hwork, hE]
    refine Eq.trans (wave_mean hw (k * x) (γ * k ^ 2 * c * a ^ 2) 0 ?_) (by ring)
    intro t
    ring
  have hF : Fp + Fγ = 3 / 2 * c * E := by rw [hFp, hFγ]; ring
  exact ⟨hE, hFp, hwork, hFγ, by rw [hv.deriv, hF], hF, hv⟩

end FluidDynamics
