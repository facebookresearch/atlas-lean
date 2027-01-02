/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exchange of stabilities in Rayleigh–Bénard convection

Normal modes of the linearised Rayleigh–Bénard boundary-value problem below have a real growth rate
when the Rayleigh number `Ra` is nonnegative, for any combination of rigid and stress-free plates.

## i. Overview

A fluid layer between the horizontal plates `z = 0` and `z = 1` is heated from below. In
dimensionless form, with lengths measured in units of the layer depth, times in units of the
thermal diffusion time and temperatures in units of the imposed temperature difference, the
linearised Boussinesq equations for a disturbance `(u, θ)` of the state of rest are
- `(1 / Pr) * ∂ₜ u = -∇p + Ra * θ * e_z + ∇² u` and `∇ · u = 0`,
- `∂ₜ θ = w + ∇² θ`, where `w` is the vertical component of `u`,

with Rayleigh number `Ra` and Prandtl number `Pr`. The vertical component of the double curl of the
first equation eliminates the pressure and leaves
`(1 / Pr) * ∂ₜ ∇² w = ∇⁴ w + Ra * (∂ₓ² + ∂ᵧ²) θ`. For `w` and `θ` equal to `W z` and `Θ z` times
`exp (σ * t + i * (k * x + l * y))`, with `a ^ 2 = k ^ 2 + l ^ 2` and `D` the derivative in `z`,
this gives
- `(σ / Pr) * (D ^ 2 - a ^ 2) W = (D ^ 2 - a ^ 2) ^ 2 W - Ra * a ^ 2 * Θ`,
- `σ * Θ = W + (D ^ 2 - a ^ 2) Θ`.

Both amplitudes vanish at the plates, and at each plate either `D W = 0`, for a rigid plate, or
`D ^ 2 W = 0`, for a stress-free one. `RayleighBenardMode a Ra Pr σ W Θ` records this boundary value
problem for `a > 0`, `Pr > 0` and amplitudes that are not both identically zero, with `W` four times
and `Θ` twice continuously differentiable on `[0, 1]` and derivatives taken within `[0, 1]`. It is
the definition used here; its derivation from the partial differential equations, sketched above for
a layer heated from below (`Ra > 0`), is not formalised. The boundary-value problem also makes sense
for `Ra = 0`, and the statements below cover this case.

If `Ra ≥ 0`, then `σ` is real. This is known as the principle of exchange of stabilities, or the
Pellew–Southwell theorem. For the proof, the momentum equation is multiplied
by the conjugate of `W` and integrated over `[0, 1]`. The heat equation expresses the integral of
`conj W * Θ` through `Θ` alone, and the result is
`(σ / Pr) * I₁ + I₂ = Ra * a ^ 2 * (conj σ * I₃ + I₄)`, where `I₁`, `I₂`, `I₃`, `I₄` are integrals
of nonnegative real functions. Its imaginary part is `σ.im * (I₁ / Pr + Ra * a ^ 2 * I₃) = 0`. If
`W` is not identically zero, then `I₁ > 0`, so `σ.im = 0`. If `W` is identically zero, then `I₃ > 0`
and the heat equation alone gives `conj σ * I₃ + I₄ = 0`, so again `σ.im = 0`.

In particular a mode with `σ.re = 0` has `σ = 0`: a mode that neither grows nor decays does not
oscillate either. These statements are about a given mode. They do not say that modes exist, that
modes form a complete family, or at which Rayleigh number convection starts, and they do not cover
nonlinear disturbances or a layer heated from above (`Ra < 0`).

## ii. Key results

- `FluidDynamics.HydrodynamicStability.RayleighBenardMode`: a normal mode of the linearised
  Rayleigh–Bénard problem, with a rigid or stress-free condition at each plate.
- `FluidDynamics.HydrodynamicStability.RayleighBenardMode.energy_identity`: the integral identity
  behind the proof, for every real `Ra`.
- `FluidDynamics.HydrodynamicStability.RayleighBenardMode.exchange_of_stabilities`: for `Ra ≥ 0`,
  the growth rate of a mode is real.
- `FluidDynamics.HydrodynamicStability.RayleighBenardMode.eq_zero_of_re_eq_zero`: for `Ra ≥ 0`, a
  mode with `σ.re = 0` has `σ = 0`.

## iii. Table of contents

- A. The normal-mode problem
- B. Integral identities
- C. The growth rate is real
-/

@[expose] public section

namespace FluidDynamics.HydrodynamicStability

open Set
open scoped ComplexConjugate

/-! ### A. The normal-mode problem -/

/-- A normal mode of the linearised Rayleigh–Bénard problem on the layer `[0, 1]`, with horizontal
wavenumber `a > 0`, Rayleigh number `Ra`, Prandtl number `Pr > 0` and complex growth rate `σ`. The
motivation is that `W` and `Θ` are the amplitudes of the vertical velocity and of the temperature
of a disturbance proportional to `exp (σ * t + i * (k * x + l * y))` with `a ^ 2 = k ^ 2 + l ^ 2`.

At every point of `[0, 1]`, with derivatives taken within `[0, 1]`, the amplitudes satisfy
- `(σ / Pr) * (W'' - a ^ 2 * W) = W'''' - 2 * a ^ 2 * W'' + a ^ 4 * W - Ra * a ^ 2 * Θ`,
- `σ * Θ = W + (Θ'' - a ^ 2 * Θ)`.

Both amplitudes vanish at `0` and at `1`. At each of the two plates, independently of the other,
`W' = 0` (a rigid plate) or `W'' = 0` (a stress-free plate). On `[0, 1]`, `W` is four times and `Θ`
twice continuously differentiable, and they are not both identically zero.

The sign of `Ra` is not restricted here; `Ra > 0` corresponds to a layer heated from below and
`Ra < 0` to one heated from above. The structure records this boundary value problem for the
amplitudes; its derivation from the partial differential equations is not part of it. -/
structure RayleighBenardMode (a Ra Pr : ℝ) (σ : ℂ) (W Θ : ℝ → ℂ) : Prop where
  /-- The horizontal wavenumber is positive. -/
  a_pos : 0 < a
  /-- The Prandtl number is positive. -/
  pr_pos : 0 < Pr
  /-- The vertical velocity amplitude is four times continuously differentiable on `[0, 1]`. -/
  contDiffOn_W : ContDiffOn ℝ 4 W (Icc 0 1)
  /-- The temperature amplitude is twice continuously differentiable on `[0, 1]`. -/
  contDiffOn_Θ : ContDiffOn ℝ 2 Θ (Icc 0 1)
  /-- The momentum equation on `[0, 1]`, after elimination of the pressure. -/
  momentum : ∀ z ∈ Icc (0 : ℝ) 1,
    σ / (Pr : ℂ) * (iteratedDerivWithin 2 W (Icc 0 1) z - (a : ℂ) ^ 2 * W z)
      = iteratedDerivWithin 4 W (Icc 0 1) z
        - 2 * (a : ℂ) ^ 2 * iteratedDerivWithin 2 W (Icc 0 1) z + (a : ℂ) ^ 4 * W z
        - (Ra : ℂ) * (a : ℂ) ^ 2 * Θ z
  /-- The heat equation on `[0, 1]`. -/
  heat : ∀ z ∈ Icc (0 : ℝ) 1,
    σ * Θ z = W z + (iteratedDerivWithin 2 Θ (Icc 0 1) z - (a : ℂ) ^ 2 * Θ z)
  /-- The vertical velocity vanishes at the lower plate. -/
  W_zero : W 0 = 0
  /-- The vertical velocity vanishes at the upper plate. -/
  W_one : W 1 = 0
  /-- The temperature disturbance vanishes at the lower plate. -/
  Θ_zero : Θ 0 = 0
  /-- The temperature disturbance vanishes at the upper plate. -/
  Θ_one : Θ 1 = 0
  /-- The lower plate is rigid (`W' = 0`) or stress-free (`W'' = 0`). -/
  plate_zero : derivWithin W (Icc 0 1) 0 = 0 ∨ iteratedDerivWithin 2 W (Icc 0 1) 0 = 0
  /-- The upper plate is rigid (`W' = 0`) or stress-free (`W'' = 0`). -/
  plate_one : derivWithin W (Icc 0 1) 1 = 0 ∨ iteratedDerivWithin 2 W (Icc 0 1) 1 = 0
  /-- The two amplitudes are not both identically zero on `[0, 1]`. -/
  exists_ne_zero : ∃ z ∈ Icc (0 : ℝ) 1, W z ≠ 0 ∨ Θ z ≠ 0

/-! ### B. Integral identities -/

/-- If `f` is `n` times continuously differentiable on `[0, 1]` and `m < n`, then at every point of
`[0, 1]` the iterated derivative of order `m + 1` within `[0, 1]` is the derivative within `[0, 1]`
of the one of order `m`. -/
private lemma hasDerivWithinAt_iteratedDerivWithin {f : ℝ → ℂ} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f (Icc 0 1)) (m : ℕ) (hm : m < n) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (iteratedDerivWithin m f (Icc 0 1))
      (iteratedDerivWithin (m + 1) f (Icc 0 1) z) (Icc 0 1) z := by
  rw [iteratedDerivWithin_succ]
  exact (hf.differentiableOn_iteratedDerivWithin hm (uniqueDiffOn_Icc one_pos) z
    hz).hasDerivWithinAt

/-- If `h` is continuous on `[0, 1]` and is there the derivative within `[0, 1]` of a function that
vanishes at `0` and at `1`, then the integral of `h` over `[0, 1]` is zero. -/
private lemma integral_eq_zero_of_hasDerivWithinAt {H h : ℝ → ℂ} (hh : ContinuousOn h (Icc 0 1))
    (dH : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (h z) (Icc 0 1) z) (h0 : H 0 = 0)
    (h1 : H 1 = 0) : ∫ z in (0 : ℝ)..1, h z = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun z hz => (dH z hz).continuousWithinAt)
    (fun z hz => (dH z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
    (hh.intervalIntegrable_of_Icc zero_le_one), h0, h1, sub_zero]

/-- The complex conjugate of a function differentiable at a point within a set has the conjugate
derivative there. -/
private lemma hasDerivWithinAt_conj {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {z : ℝ}
    (hf : HasDerivWithinAt f f' s z) : HasDerivWithinAt (fun x => conj (f x)) (conj f') s z :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt z hf

/-- If `f` is continuous on a set, then so is the real function `Complex.normSq ∘ f`. -/
private lemma continuousOn_normSq {f : ℝ → ℂ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun z => Complex.normSq (f z)) s :=
  Complex.continuous_normSq.comp_continuousOn hf

/-- Let `F'` be continuous on `[0, 1]` and let it be the derivative of `F` within `[0, 1]` at every
point of `[0, 1]`. If `F 0 = 0` and `F z ≠ 0` for some `z` in `[0, 1]`, then the integral of
`|F'| ^ 2 + a ^ 2 * |F| ^ 2` over `[0, 1]` is positive, for every real `a`. -/
private lemma integral_normSq_pos {F F' : ℝ → ℂ} (a : ℝ) (hF' : ContinuousOn F' (Icc 0 1))
    (dF : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' z) (Icc 0 1) z) (hF0 : F 0 = 0)
    (hF : ∃ z ∈ Icc (0 : ℝ) 1, F z ≠ 0) :
    0 < ∫ z in (0 : ℝ)..1, (Complex.normSq (F' z) + a ^ 2 * Complex.normSq (F z)) := by
  have h1 := continuousOn_normSq fun z hz => (dF z hz).continuousWithinAt
  have h2 := continuousOn_normSq hF'
  have hnn : ∀ z, 0 ≤ a ^ 2 * Complex.normSq (F z) := fun z =>
    mul_nonneg (sq_nonneg a) (Complex.normSq_nonneg _)
  refine intervalIntegral.integral_pos one_pos (by fun_prop)
    (fun z _ => add_nonneg (Complex.normSq_nonneg _) (hnn z)) ?_
  by_contra! hcon
  obtain ⟨z, hz, hFz⟩ := hF
  refine hFz ((constant_of_derivWithin_zero (fun x hx => (dF x hx).differentiableWithinAt)
    (fun x hx => ?_) z hz).trans hF0)
  have hx' := Ico_subset_Icc_self hx
  rw [(dF x hx').derivWithin (uniqueDiffOn_Icc one_pos x hx'), ← Complex.normSq_eq_zero]
  exact le_antisymm (by linarith [hcon x hx', hnn x]) (Complex.normSq_nonneg _)

namespace RayleighBenardMode

variable {a Ra Pr : ℝ} {σ : ℂ} {W Θ : ℝ → ℂ}

/-- For a `RayleighBenardMode`, the heat equation and `Θ = 0` at both plates give
`∫ conj W * Θ = conj σ * ∫ |Θ| ^ 2 + ∫ (|Θ'| ^ 2 + a ^ 2 * |Θ| ^ 2)`, with integrals over `[0, 1]`
and `Θ'` the derivative of `Θ` within `[0, 1]`. The Rayleigh number may have any sign. -/
lemma integral_conj_W_mul_Θ (h : RayleighBenardMode a Ra Pr σ W Θ) :
    ∫ z in (0 : ℝ)..1, conj (W z) * Θ z
      = conj σ * ((∫ z in (0 : ℝ)..1, Complex.normSq (Θ z) : ℝ) : ℂ)
        + ((∫ z in (0 : ℝ)..1, (Complex.normSq (derivWithin Θ (Icc 0 1) z)
            + a ^ 2 * Complex.normSq (Θ z)) : ℝ) : ℂ) := by
  have hW : ContinuousOn W (Icc 0 1) := h.contDiffOn_W.continuousOn
  have hΘ : ContinuousOn Θ (Icc 0 1) := h.contDiffOn_Θ.continuousOn
  have hΘ1 : ContinuousOn (derivWithin Θ (Icc 0 1)) (Icc 0 1) :=
    h.contDiffOn_Θ.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by norm_num)
  have d0 := fun z hz => hasDerivWithinAt_iteratedDerivWithin h.contDiffOn_Θ 0 (by norm_num)
    (z := z) hz
  have d1 := fun z hz => hasDerivWithinAt_iteratedDerivWithin h.contDiffOn_Θ 1 (by norm_num)
    (z := z) hz
  simp only [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one, Nat.reduceAdd] at d0 d1
  have n0 := continuousOn_normSq hΘ
  have n1 := continuousOn_normSq hΘ1
  have hWc : ContinuousOn (fun z => conj (W z)) (Icc 0 1) :=
    Complex.continuous_conj.comp_continuousOn hW
  -- the difference of the two integrands is the derivative of `-(conj Θ' * Θ)`
  have key := integral_eq_zero_of_hasDerivWithinAt
    (H := fun z => -(conj (derivWithin Θ (Icc 0 1) z) * Θ z))
    (h := fun z => conj (W z) * Θ z - (conj σ * ((Complex.normSq (Θ z) : ℝ) : ℂ)
      + ((Complex.normSq (derivWithin Θ (Icc 0 1) z) + a ^ 2 * Complex.normSq (Θ z) : ℝ) : ℂ)))
    (by fun_prop) (fun z hz => by
      refine ((hasDerivWithinAt_conj (d1 z hz)).fun_mul (d0 z hz)).fun_neg.congr_deriv ?_
      have h0 := congrArg conj (h.heat z hz)
      simp only [map_mul, map_add, map_sub, map_pow, Complex.conj_ofReal] at h0
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      linear_combination Θ z * h0) (by simp [h.Θ_zero]) (by simp [h.Θ_one])
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, sub_eq_zero] at key
  · exact key
  all_goals exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one (by fun_prop)

/-- For a `RayleighBenardMode`, the momentum equation multiplied by the conjugate of `W` gives
`(σ / Pr) * ∫ (|W'| ^ 2 + a ^ 2 * |W| ^ 2) + ∫ |W'' - a ^ 2 * W| ^ 2 = Ra * a ^ 2 * ∫ conj W * Θ`,
with integrals over `[0, 1]` and derivatives within `[0, 1]`. The boundary terms vanish for a rigid
and for a stress-free plate, and the Rayleigh number may have any sign. -/
lemma integral_momentum (h : RayleighBenardMode a Ra Pr σ W Θ) :
    σ / (Pr : ℂ) * ((∫ z in (0 : ℝ)..1, (Complex.normSq (derivWithin W (Icc 0 1) z)
            + a ^ 2 * Complex.normSq (W z)) : ℝ) : ℂ)
        + ((∫ z in (0 : ℝ)..1, Complex.normSq
            (iteratedDerivWithin 2 W (Icc 0 1) z - (a : ℂ) ^ 2 * W z) : ℝ) : ℂ)
      = (Ra : ℂ) * (a : ℂ) ^ 2 * ∫ z in (0 : ℝ)..1, conj (W z) * Θ z := by
  have hW : ContinuousOn W (Icc 0 1) := h.contDiffOn_W.continuousOn
  have hΘ : ContinuousOn Θ (Icc 0 1) := h.contDiffOn_Θ.continuousOn
  have hW1 : ContinuousOn (derivWithin W (Icc 0 1)) (Icc 0 1) :=
    h.contDiffOn_W.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by norm_num)
  have hW2 : ContinuousOn (iteratedDerivWithin 2 W (Icc 0 1)) (Icc 0 1) :=
    h.contDiffOn_W.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc one_pos)
  have d0 := fun z hz => hasDerivWithinAt_iteratedDerivWithin h.contDiffOn_W 0 (by norm_num)
    (z := z) hz
  have d1 := fun z hz => hasDerivWithinAt_iteratedDerivWithin h.contDiffOn_W 1 (by norm_num)
    (z := z) hz
  have d2 := fun z hz => hasDerivWithinAt_iteratedDerivWithin h.contDiffOn_W 2 (by norm_num)
    (z := z) hz
  have d3 := fun z hz => hasDerivWithinAt_iteratedDerivWithin h.contDiffOn_W 3 (by norm_num)
    (z := z) hz
  simp only [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one, Nat.reduceAdd]
    at d0 d1 d2 d3
  have n0 := continuousOn_normSq hW
  have n1 := continuousOn_normSq hW1
  have n2 : ContinuousOn (fun z => Complex.normSq
      (iteratedDerivWithin 2 W (Icc 0 1) z - (a : ℂ) ^ 2 * W z)) (Icc 0 1) :=
    continuousOn_normSq (by fun_prop)
  have hWc : ContinuousOn (fun z => conj (W z)) (Icc 0 1) :=
    Complex.continuous_conj.comp_continuousOn hW
  have hbc : ∀ z, W z = 0 →
      (derivWithin W (Icc 0 1) z = 0 ∨ iteratedDerivWithin 2 W (Icc 0 1) z = 0) →
      σ / (Pr : ℂ) * (conj (W z) * derivWithin W (Icc 0 1) z)
        - conj (W z) * (iteratedDerivWithin 3 W (Icc 0 1) z
          - (a : ℂ) ^ 2 * derivWithin W (Icc 0 1) z)
        + conj (derivWithin W (Icc 0 1) z)
          * (iteratedDerivWithin 2 W (Icc 0 1) z - (a : ℂ) ^ 2 * W z) = 0 := by
    rintro z hz (h1 | h1) <;> simp [hz, h1]
  -- with `V = W'' - a ^ 2 * W`, the difference of the two integrands is the derivative of
  -- `(σ / Pr) * conj W * W' - conj W * V' + conj W' * V`
  have key := integral_eq_zero_of_hasDerivWithinAt
    (H := fun z => σ / (Pr : ℂ) * (conj (W z) * derivWithin W (Icc 0 1) z)
        - conj (W z) * (iteratedDerivWithin 3 W (Icc 0 1) z
          - (a : ℂ) ^ 2 * derivWithin W (Icc 0 1) z)
        + conj (derivWithin W (Icc 0 1) z)
          * (iteratedDerivWithin 2 W (Icc 0 1) z - (a : ℂ) ^ 2 * W z))
    (h := fun z => σ / (Pr : ℂ) * ((Complex.normSq (derivWithin W (Icc 0 1) z)
            + a ^ 2 * Complex.normSq (W z) : ℝ) : ℂ)
        + ((Complex.normSq (iteratedDerivWithin 2 W (Icc 0 1) z - (a : ℂ) ^ 2 * W z) : ℝ) : ℂ)
        - (Ra : ℂ) * (a : ℂ) ^ 2 * (conj (W z) * Θ z))
    (by fun_prop) (fun z hz => by
      refine (((((hasDerivWithinAt_conj (d0 z hz)).fun_mul (d1 z hz)).const_mul
        (σ / (Pr : ℂ))).fun_sub ((hasDerivWithinAt_conj (d0 z hz)).fun_mul
          ((d3 z hz).fun_sub ((d1 z hz).const_mul ((a : ℂ) ^ 2))))).fun_add
        ((hasDerivWithinAt_conj (d1 z hz)).fun_mul
          ((d2 z hz).fun_sub ((d0 z hz).const_mul ((a : ℂ) ^ 2))))).congr_deriv ?_
      push_cast
      simp only [Complex.normSq_eq_conj_mul_self, map_sub, map_mul, map_pow, Complex.conj_ofReal]
      linear_combination conj (W z) * h.momentum z hz)
    (hbc 0 h.W_zero h.plate_zero) (hbc 1 h.W_one h.plate_one)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, sub_eq_zero] at key
  · exact key
  all_goals exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one (by fun_prop)

/-- For a `RayleighBenardMode`, with integrals over `[0, 1]` and derivatives within `[0, 1]`,
`(σ / Pr) * ∫ (|W'| ^ 2 + a ^ 2 * |W| ^ 2) + ∫ |W'' - a ^ 2 * W| ^ 2`
equals `Ra * a ^ 2 * (conj σ * ∫ |Θ| ^ 2 + ∫ (|Θ'| ^ 2 + a ^ 2 * |Θ| ^ 2))`. The Rayleigh number
may have any sign. -/
lemma energy_identity (h : RayleighBenardMode a Ra Pr σ W Θ) :
    σ / (Pr : ℂ) * ((∫ z in (0 : ℝ)..1, (Complex.normSq (derivWithin W (Icc 0 1) z)
            + a ^ 2 * Complex.normSq (W z)) : ℝ) : ℂ)
        + ((∫ z in (0 : ℝ)..1, Complex.normSq
            (iteratedDerivWithin 2 W (Icc 0 1) z - (a : ℂ) ^ 2 * W z) : ℝ) : ℂ)
      = (Ra : ℂ) * (a : ℂ) ^ 2 * (conj σ * ((∫ z in (0 : ℝ)..1, Complex.normSq (Θ z) : ℝ) : ℂ)
        + ((∫ z in (0 : ℝ)..1, (Complex.normSq (derivWithin Θ (Icc 0 1) z)
            + a ^ 2 * Complex.normSq (Θ z)) : ℝ) : ℂ)) := by
  rw [h.integral_momentum, h.integral_conj_W_mul_Θ]

/-! ### C. The growth rate is real -/

/-- For a `RayleighBenardMode` with Rayleigh number `Ra ≥ 0`, the growth rate `σ` is real. Each
plate may be rigid or stress-free, independently of the other. -/
theorem exchange_of_stabilities (h : RayleighBenardMode a Ra Pr σ W Θ) (hRa : 0 ≤ Ra) :
    σ.im = 0 := by
  by_cases hW : ∃ z ∈ Icc (0 : ℝ) 1, W z ≠ 0
  · -- the imaginary part of the energy identity
    have hI₁ := integral_normSq_pos a
      (h.contDiffOn_W.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by norm_num))
      (fun z hz => (h.contDiffOn_W.differentiableOn (by norm_num) z hz).hasDerivWithinAt)
      h.W_zero hW
    have hI₃ : 0 ≤ ∫ z in (0 : ℝ)..1, Complex.normSq (Θ z) :=
      intervalIntegral.integral_nonneg zero_le_one fun z _ => Complex.normSq_nonneg _
    have hE := h.energy_identity
    generalize ∫ z in (0 : ℝ)..1, (Complex.normSq (derivWithin W (Icc 0 1) z)
      + a ^ 2 * Complex.normSq (W z)) = I₁ at hI₁ hE
    generalize ∫ z in (0 : ℝ)..1, Complex.normSq (Θ z) = I₃ at hI₃ hE
    have him := congrArg Complex.im hE
    rw [div_mul_eq_mul_div, ← mul_div_assoc', ← Complex.ofReal_div, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul] at him
    simp only [Complex.add_im, Complex.im_mul_ofReal, Complex.im_ofReal_mul, Complex.ofReal_im,
      Complex.conj_im, add_zero] at him
    have hpos : 0 < I₁ / Pr + Ra * a ^ 2 * I₃ :=
      add_pos_of_pos_of_nonneg (div_pos hI₁ h.pr_pos)
        (mul_nonneg (mul_nonneg hRa (sq_nonneg a)) hI₃)
    exact (mul_eq_zero.1 (by linear_combination him :
      σ.im * (I₁ / Pr + Ra * a ^ 2 * I₃) = 0)).resolve_right hpos.ne'
  · -- `W` vanishes identically: the heat equation alone decides
    push Not at hW
    have hΘ : ∃ z ∈ Icc (0 : ℝ) 1, Θ z ≠ 0 := by
      obtain ⟨z, hz, h1 | h1⟩ := h.exists_ne_zero
      · exact absurd (hW z hz) h1
      · exact ⟨z, hz, h1⟩
    have hI₃ : 0 < ∫ z in (0 : ℝ)..1, Complex.normSq (Θ z) := by
      obtain ⟨z, hz, h1⟩ := hΘ
      exact intervalIntegral.integral_pos one_pos
        (continuousOn_normSq h.contDiffOn_Θ.continuousOn) (fun z _ => Complex.normSq_nonneg _)
        ⟨z, hz, Complex.normSq_pos.2 h1⟩
    have h0 : ∫ z in (0 : ℝ)..1, conj (W z) * Θ z = 0 :=
      (intervalIntegral.integral_congr fun z hz => by
        rw [uIcc_of_le zero_le_one] at hz
        simp [hW z hz]).trans intervalIntegral.integral_zero
    have him := congrArg Complex.im (h0.symm.trans h.integral_conj_W_mul_Θ)
    simp only [Complex.add_im, Complex.im_mul_ofReal, Complex.ofReal_im, Complex.conj_im,
      Complex.zero_im, add_zero] at him
    exact (mul_eq_zero.1 (by linear_combination him :
      σ.im * (∫ z in (0 : ℝ)..1, Complex.normSq (Θ z)) = 0)).resolve_right hI₃.ne'

/-- For a `RayleighBenardMode` with Rayleigh number `Ra ≥ 0`, if the real part of the growth rate
`σ` is zero, then `σ = 0`: a marginal mode is stationary. -/
theorem eq_zero_of_re_eq_zero (h : RayleighBenardMode a Ra Pr σ W Θ) (hRa : 0 ≤ Ra)
    (hσ : σ.re = 0) : σ = 0 :=
  Complex.ext hσ (h.exchange_of_stabilities hRa)

end RayleighBenardMode

end FluidDynamics.HydrodynamicStability
