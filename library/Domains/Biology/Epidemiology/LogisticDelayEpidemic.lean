/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The logistic delay epidemic equation

Sauer (2025) re-interprets the SIR model: the recovery rate is proportional to the level of
infectiousness a fixed infectious period `τ > 0` earlier. The infected fraction `F` then solves
the logistic delay equation

  `F'(t) = F(t) {β [1 - F(t)] - γ F(t - τ)}`,  `F = Φ` on `[-τ, 0]`,

with infection rate `β > 0` and recovery rate `γ > 0` (Sauer, eqs. (3.1)–(3.2)). With
`F_∞ = β / (β + γ)`, `τ` as unit of time and `f(t) = F(τ t) / F_∞`, it becomes

  `f'(t) = β̃ f(t) {1 - β* f(t) - γ* f(t - 1)}`,  `f = φ` on `[-1, 0]`,

with `β̃ = β τ`, `β* = β / (β + γ)` and `γ* = γ / (β + γ)` (eqs. (3.3)–(3.4)). Writing `f = 1 + ε`,
the deviation solves `ε'(t) + b ε(t) + c ε(t - 1) = v(t)` with `b = β̃ β*`, `c = β̃ γ*` and
`v(t) = -ε(t) [b ε(t) + c ε(t - 1)]` (eq. (5.1)). With `ρ = γ / β`, so that `c = ρ b`, the linear
part has the characteristic function `h(s) = s + b (1 + ρ e^{-s})` (eq. (6.1)).

A solution in each definition below is continuous on the closed half-line where the history
starts, equals the history on its interval, and has at every `t ≥ 0` the right derivative the
equation gives, as in `MathlibExt.Biology.Dynamics.DelayedLogistic.IsSolution`.

## Main definitions

* `IsSolution`: solutions of the unscaled equation (3.1)–(3.2).
* `IsScaledSolution`: solutions of the scaled equation (3.3)–(3.4).
* `IsLinearSolution`: solutions of the forced linear equation (5.3).
* `charFun`: the characteristic function `h` of (6.1).

## Main results

* `isSolution_const`, `isScaledSolution_one`: the endemic equilibria `F = F_∞` and `f = 1`.
* `IsSolution.isScaledSolution`, `IsScaledSolution.isSolution`, `isScaledSolution_iff`: the
  scaling `f(t) = F(τ t) / F_∞` of Section 3.
* `IsScaledSolution.isLinearSolution_deviation`: the deviation `f - 1` solves the linear
  equation forced by `v` (eq. (5.1)).
* `hasDerivAt_cexp_iff_charFun_eq_zero`: `t ↦ e^{s t}` solves the linear homogeneous equation
  iff `h(s) = 0`.
* `charFun_eq_zero_iff`: the real and imaginary parts (6.2)–(6.3) of `h(s) = 0`.
* `hasDerivAt_charFun`, `deriv_charFun_ne_zero`: the zeros of `h` are simple unless
  `ρ b e^{b + 1} = 1`.
* `re_lt_of_charFun_eq_zero`: the zeros of `h` lie in a half-plane `Re s < p`.
* `re_neg_of_charFun_eq_zero`: for `b > 0` and `0 ≤ ρ < 1` (that is, `c < b`) every zero of `h`
  has negative real part.

## References

* N. Sauer, *Epidemics: towards understanding undulation and decay*, Afrika Matematika 36
  (2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133); the equation and section numbers
  cited here are the same in both versions.
-/

@[expose] public section

open Real Set

namespace Domains.Biology.Epidemiology.LogisticDelayEpidemic

/-! ### The equations -/

/-- **Logistic delay epidemic equation.** `F` solves the logistic delay epidemic equation of
Sauer (2025, eqs. (3.1)–(3.2)), `F'(t) = F(t) {β [1 - F(t)] - γ F(t - τ)}`, with history `Φ` on
`[-τ, 0]`: `F = Φ` on `[-τ, 0]`, `F` is continuous on `[-τ, ∞)`, and at every `t ≥ 0` the right
derivative of `F` is `F(t) {β [1 - F(t)] - γ F(t - τ)}`. Here `F` is the infected fraction, `β` the
infection rate, `γ` the recovery rate and `τ` the infectious period; the intended domain is
`β, γ, τ > 0`.

Source: N. Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36
(2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133). -/
structure IsSolution (β γ τ : ℝ) (Φ F : ℝ → ℝ) : Prop where
  eqOn_history : EqOn F Φ (Icc (-τ) 0)
  continuousOn : ContinuousOn F (Ici (-τ))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt F (F t * (β * (1 - F t) - γ * F (t - τ))) (Ici t) t

/-- **Scaled logistic delay epidemic equation.** `f` solves the scaled logistic delay epidemic
equation of Sauer (2025, eqs. (3.3)–(3.4)), `f'(t) = β̃ f(t) {1 - β* f(t) - γ* f(t - 1)}` with
`β̃ = β τ`, `β* = β / (β + γ)` and `γ* = γ / (β + γ)`, and with history `φ` on `[-1, 0]`: `f = φ` on
`[-1, 0]`, `f` is continuous on `[-1, ∞)`, and at every `t ≥ 0` the right derivative of `f` is
given by the equation. Time is measured in units of `τ` and `f` is the infected fraction divided
by `β / (β + γ)`, a scaling of `IsSolution` that `isScaledSolution_iff` proves; the intended
domain is `β, γ, τ > 0`.

Source: N. Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36
(2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133). -/
structure IsScaledSolution (β γ τ : ℝ) (φ f : ℝ → ℝ) : Prop where
  eqOn_history : EqOn f φ (Icc (-1) 0)
  continuousOn : ContinuousOn f (Ici (-1))
  hasDerivWithinAt : ∀ t, 0 ≤ t → HasDerivWithinAt f
    (β * τ * f t * (1 - β / (β + γ) * f t - γ / (β + γ) * f (t - 1))) (Ici t) t

/-- **Linear delay equation with forcing.** `ε` solves the linear delay equation
`ε'(t) + b ε(t) + c ε(t - 1) = v(t)` with forcing `v` and history `φ` on `[-1, 0]` (Sauer 2025,
eq. (5.3)): `ε = φ` on `[-1, 0]`, `ε` is continuous on `[-1, ∞)`, and at every `t ≥ 0` the right
derivative of `ε` is `v(t) - b ε(t) - c ε(t - 1)`. With `v = 0`, `b = β̃ β*` and `c = β̃ γ*` it is
the linearization (5.2) of the scaled equation (`IsScaledSolution`) at its equilibrium `1`: by
`IsScaledSolution.isLinearSolution_deviation`, the deviation `f - 1` of a solution `f` solves it
with `v(t) = -(f(t) - 1) [b (f(t) - 1) + c (f(t - 1) - 1)]`.

Source: N. Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36
(2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133). -/
structure IsLinearSolution (b c : ℝ) (v φ ε : ℝ → ℝ) : Prop where
  eqOn_history : EqOn ε φ (Icc (-1) 0)
  continuousOn : ContinuousOn ε (Ici (-1))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt ε (v t - b * ε t - c * ε (t - 1)) (Ici t) t

/-- **Characteristic function of the linearized logistic delay epidemic equation.** The function
`h(s) = s + b (1 + ρ e^{-s})` of the linear delay equation `ε'(t) + b ε(t) + ρ b ε(t - 1) = 0`
(Sauer 2025, eq. (6.1), with `c = ρ b`). By `hasDerivAt_cexp_iff_charFun_eq_zero`, `t ↦ e^{s t}`
solves that equation on all of `ℝ` exactly when `h(s) = 0`.

Source: N. Sauer, "Epidemics: towards understanding undulation and decay", Afrika Matematika 36
(2025), 100, doi:10.1007/s13370-025-01318-5 (arXiv:2206.03133). -/
noncomputable def charFun (b ρ : ℝ) (s : ℂ) : ℂ :=
  s + b * (1 + ρ * Complex.exp (-s))

/-! ### Equilibria and scaling -/

-- The endemic equilibrium `F = β / (β + γ)` solves the unscaled equation, for every history
-- equal to it (`β + γ ≠ 0`).
theorem isSolution_const {β γ τ : ℝ} (h : β + γ ≠ 0) :
    IsSolution β γ τ (fun _ => β / (β + γ)) (fun _ => β / (β + γ)) where
  eqOn_history _ _ := rfl
  continuousOn := continuousOn_const
  hasDerivWithinAt t _ := by
    convert hasDerivWithinAt_const t (Ici t) (β / (β + γ)) using 1
    field_simp
    ring

-- The equilibrium `f = 1` solves the scaled equation (`β + γ ≠ 0`).
theorem isScaledSolution_one {β γ τ : ℝ} (h : β + γ ≠ 0) :
    IsScaledSolution β γ τ (fun _ => 1) (fun _ => 1) where
  eqOn_history _ _ := rfl
  continuousOn := continuousOn_const
  hasDerivWithinAt t _ := by
    convert hasDerivWithinAt_const t (Ici t) (1 : ℝ) using 1
    field_simp
    ring

-- Scaling (Sauer, Section 3): a solution `F` of the unscaled equation gives the solution
-- `f(t) = F(τ t) / F_∞` of the scaled one, with history `φ(t) = Φ(τ t) / F_∞`,
-- `F_∞ = β / (β + γ)` (`β, γ, τ > 0`).
theorem IsSolution.isScaledSolution {β γ τ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    {Φ F : ℝ → ℝ} (hF : IsSolution β γ τ Φ F) :
    IsScaledSolution β γ τ (fun t => Φ (τ * t) / (β / (β + γ)))
      (fun t => F (τ * t) / (β / (β + γ))) where
  eqOn_history t ht := by
    have h : τ * t ∈ Icc (-τ) 0 :=
      ⟨by nlinarith [ht.1], mul_nonpos_of_nonneg_of_nonpos hτ.le ht.2⟩
    simp only [hF.eqOn_history h]
  continuousOn := by
    have hmaps : MapsTo (fun t => τ * t) (Ici (-1)) (Ici (-τ)) := fun t ht => by
      simp only [mem_Ici] at ht ⊢
      nlinarith
    exact (hF.continuousOn.comp (by fun_prop : Continuous fun t : ℝ => τ * t).continuousOn
      hmaps).div_const _
  hasDerivWithinAt t ht := by
    have hd := hF.hasDerivWithinAt (τ * t) (mul_nonneg hτ.le ht)
    have hlin : HasDerivWithinAt (fun s => τ * s) τ (Ici t) t := by
      simpa using ((hasDerivAt_id t).const_mul τ).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s => F (τ * s))
        (F (τ * t) * (β * (1 - F (τ * t)) - γ * F (τ * t - τ)) * τ) (Ici t) t :=
      hd.comp t hlin fun s (hs : t ≤ s) => mul_le_mul_of_nonneg_left hs hτ.le
    convert hcomp.div_const (β / (β + γ)) using 1
    have hsub : τ * (t - 1) = τ * t - τ := by ring
    rw [hsub]
    field_simp

-- Scaling back: a solution `f` of the scaled equation gives the solution
-- `F(u) = F_∞ f(u / τ)` of the unscaled one, with history `Φ(u) = F_∞ φ(u / τ)` (`β, γ, τ > 0`).
theorem IsScaledSolution.isSolution {β γ τ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    {φ f : ℝ → ℝ} (hf : IsScaledSolution β γ τ φ f) :
    IsSolution β γ τ (fun u => β / (β + γ) * φ (τ⁻¹ * u))
      (fun u => β / (β + γ) * f (τ⁻¹ * u)) where
  eqOn_history u hu := by
    have h : τ⁻¹ * u ∈ Icc (-1) 0 := by
      have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
      refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hτi.le hu.2⟩
      have := mul_le_mul_of_nonneg_left hu.1 hτi.le
      rwa [mul_neg, inv_mul_cancel₀ hτ.ne'] at this
    simp only [hf.eqOn_history h]
  continuousOn := by
    have hmaps : MapsTo (fun u => τ⁻¹ * u) (Ici (-τ)) (Ici (-1)) := fun u hu => by
      simp only [mem_Ici] at hu ⊢
      have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
      have := mul_le_mul_of_nonneg_left hu hτi.le
      rwa [mul_neg, inv_mul_cancel₀ hτ.ne'] at this
    exact continuousOn_const.mul (hf.continuousOn.comp
      (by fun_prop : Continuous fun u : ℝ => τ⁻¹ * u).continuousOn hmaps)
  hasDerivWithinAt u hu := by
    have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
    have hd := hf.hasDerivWithinAt (τ⁻¹ * u) (mul_nonneg hτi.le hu)
    have hlin : HasDerivWithinAt (fun s => τ⁻¹ * s) τ⁻¹ (Ici u) u := by
      simpa using ((hasDerivAt_id u).const_mul τ⁻¹).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s => f (τ⁻¹ * s))
        (β * τ * f (τ⁻¹ * u) * (1 - β / (β + γ) * f (τ⁻¹ * u) - γ / (β + γ) * f (τ⁻¹ * u - 1)) *
          τ⁻¹) (Ici u) u :=
      hd.comp u hlin fun s (hs : u ≤ s) => mul_le_mul_of_nonneg_left hs hτi.le
    convert hcomp.const_mul (β / (β + γ)) using 1
    have hsub : τ⁻¹ * u - 1 = τ⁻¹ * (u - τ) := by field_simp
    rw [hsub]
    field_simp

-- The scaling of Section 3 as an equivalence (`β, γ, τ > 0`).
theorem isScaledSolution_iff {β γ τ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    {Φ F : ℝ → ℝ} :
    IsScaledSolution β γ τ (fun t => Φ (τ * t) / (β / (β + γ)))
        (fun t => F (τ * t) / (β / (β + γ))) ↔ IsSolution β γ τ Φ F := by
  refine ⟨fun h => ?_, fun h => h.isScaledSolution hβ hγ hτ⟩
  have hF : (fun u => β / (β + γ) * (F (τ * (τ⁻¹ * u)) / (β / (β + γ)))) = F := by
    funext u
    rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    field_simp
  have hΦ : (fun u => β / (β + γ) * (Φ (τ * (τ⁻¹ * u)) / (β / (β + γ)))) = Φ := by
    funext u
    rw [← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]
    field_simp
  have := h.isSolution hβ hγ hτ
  rwa [hF, hΦ] at this

/-! ### The deviation from the equilibrium -/

-- The deviation `ε = f - 1` of a solution of the scaled equation solves the linear equation
-- `ε'(t) + b ε(t) + c ε(t - 1) = v(t)`, `b = β̃ β*`, `c = β̃ γ*`, forced by
-- `v(t) = -ε(t) [b ε(t) + c ε(t - 1)]`, with history `φ - 1` (Sauer, eq. (5.1); `β + γ ≠ 0`).
theorem IsScaledSolution.isLinearSolution_deviation {β γ τ : ℝ} (h : β + γ ≠ 0)
    {φ f : ℝ → ℝ} (hf : IsScaledSolution β γ τ φ f) :
    IsLinearSolution (β * τ * (β / (β + γ))) (β * τ * (γ / (β + γ)))
      (fun t => -(f t - 1) *
        (β * τ * (β / (β + γ)) * (f t - 1) + β * τ * (γ / (β + γ)) * (f (t - 1) - 1)))
      (fun t => φ t - 1) (fun t => f t - 1) where
  eqOn_history t ht := by simp only [hf.eqOn_history ht]
  continuousOn := hf.continuousOn.sub continuousOn_const
  hasDerivWithinAt t ht := by
    convert (hf.hasDerivWithinAt t ht).sub_const 1 using 1
    field_simp
    ring

/-! ### The characteristic function -/

-- `t ↦ e^{s t}` solves `ε'(t) = -(b ε(t) + ρ b ε(t - 1))` on all of `ℝ` iff `h(s) = 0`.
theorem hasDerivAt_cexp_iff_charFun_eq_zero {b ρ : ℝ} {s : ℂ} :
    (∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (s * u))
      (-(b * Complex.exp (s * t) + ρ * b * Complex.exp (s * ↑(t - 1)))) t) ↔
      charFun b ρ s = 0 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (s * u))
      (Complex.exp (s * t) * s) t := fun t => by
    simpa using (((hasDerivAt_id (t : ℂ)).const_mul s).comp_ofReal).cexp
  have hsplit : ∀ t : ℝ, Complex.exp (s * ↑(t - 1)) =
      Complex.exp (s * t) * Complex.exp (-s) := fun t => by
    rw [← Complex.exp_add]; push_cast; ring_nf
  constructor
  · intro h
    have := (hd 0).unique (h 0)
    rw [hsplit] at this
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at this
    rw [charFun]
    linear_combination this
  · intro h t
    convert hd t using 1
    rw [hsplit]
    rw [charFun] at h
    linear_combination (-(Complex.exp (s * t))) * h

-- The real and imaginary parts of `h(s) = 0`, with `s = x + i y` and `c = ρ b` (Sauer,
-- eqs. (6.2)–(6.3)): `x + b + c e^{-x} cos y = 0` and `y - c e^{-x} sin y = 0`.
theorem charFun_eq_zero_iff {b ρ : ℝ} {s : ℂ} :
    charFun b ρ s = 0 ↔ s.re + b + ρ * b * exp (-s.re) * cos s.im = 0 ∧
      s.im - ρ * b * exp (-s.re) * sin s.im = 0 := by
  rw [charFun, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_re, Complex.exp_im, Complex.neg_re, Complex.neg_im,
    Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, zero_mul,
    sub_zero, add_zero, zero_add, cos_neg, sin_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

-- The derivative of `h`: `h'(s) = 1 - ρ b e^{-s}`.
theorem hasDerivAt_charFun (b ρ : ℝ) (s : ℂ) :
    HasDerivAt (charFun b ρ) (1 - ρ * b * Complex.exp (-s)) s := by
  have he : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).cexp
  have h := (hasDerivAt_id' s).add (((he.const_mul (ρ : ℂ)).const_add 1).const_mul (b : ℂ))
  change HasDerivAt (fun z : ℂ => z + b * (1 + ρ * Complex.exp (-z))) _ s
  convert h using 1
  ring

-- Simple zeros: a zero of `h` is simple unless `ρ b e^{b + 1} = 1`, that is `B = e^{-1}` with
-- `B = ρ b e^b`; in particular under Sauer's standing assumption (6.5) `B > 1`.
theorem deriv_charFun_ne_zero {b ρ : ℝ} (hB : ρ * b * exp (b + 1) ≠ 1) {s : ℂ}
    (hs : charFun b ρ s = 0) : deriv (charFun b ρ) s ≠ 0 := by
  rw [(hasDerivAt_charFun b ρ s).deriv]
  intro h0
  have he : (ρ : ℂ) * b * Complex.exp (-s) = 1 := by linear_combination -h0
  have hs' : s = -(b + 1) := by
    rw [charFun] at hs
    linear_combination hs - he
  apply hB
  have : ((ρ * b * exp (b + 1) : ℝ) : ℂ) = 1 := by
    rw [← he, hs']
    push_cast
    ring_nf
  exact_mod_cast this

-- The zeros of `h` lie in the half-plane `Re s < |ρ b| + |b| + 1`.
theorem re_lt_of_charFun_eq_zero {b ρ : ℝ} {s : ℂ} (hs : charFun b ρ s = 0) :
    s.re < |ρ * b| + |b| + 1 := by
  obtain ⟨h1, -⟩ := charFun_eq_zero_iff.1 hs
  rcases lt_or_ge s.re 0 with hneg | hnonneg
  · have := abs_nonneg (ρ * b); have := abs_nonneg b; linarith
  · have he : exp (-s.re) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have hbound : -(ρ * b * exp (-s.re) * cos s.im) ≤ |ρ * b| := by
      have : |ρ * b * exp (-s.re) * cos s.im| ≤ |ρ * b| := by
        rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
        calc |ρ * b| * exp (-s.re) * |cos s.im| ≤ |ρ * b| * 1 * 1 := by
              gcongr
              exact abs_cos_le_one _
          _ = |ρ * b| := by ring
      linarith [neg_abs_le (ρ * b * exp (-s.re) * cos s.im)]
    have := neg_abs_le b
    linarith

-- Delay-independent stability: for `b > 0` and `0 ≤ ρ < 1` (that is, `0 ≤ c < b`) every zero of
-- `h` has negative real part.
theorem re_neg_of_charFun_eq_zero {b ρ : ℝ} (hb : 0 < b) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {s : ℂ}
    (hs : charFun b ρ s = 0) : s.re < 0 := by
  obtain ⟨h1, -⟩ := charFun_eq_zero_iff.1 hs
  by_contra hre
  push Not at hre
  have he : exp (-s.re) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hρb : 0 ≤ ρ * b := mul_nonneg hρ hb.le
  have h2 : ρ * b * exp (-s.re) * (-cos s.im) ≤ ρ * b * exp (-s.re) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos s.im]) (by positivity)
  have h3 : ρ * b * exp (-s.re) ≤ ρ * b * 1 := mul_le_mul_of_nonneg_left he hρb
  have h4 : ρ * b < b := by nlinarith
  linarith

end Domains.Biology.Epidemiology.LogisticDelayEpidemic
