/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Sign.Basic
public import MathlibExt.Analysis.ODE.DelayInstability
import Mathlib.Topology.Order.IntermediateValue

/-!
# Growth rate of the fixed-delay infection model

In the delay formulation of the within-host infection model, newly infected cells become
productive after a fixed maturation time `τ`, and infected cells die at rate `d_y`. The exponent of
early growth solves the characteristic equation `R₀ = (1 + r / d_y) e^{r τ}`, where `R₀` is the
basic reproductive ratio. This module states and proves the page's claims about the right-hand side
`g(r) = (1 + r / d_y) e^{r τ}` (`characteristic`), for `d_y > 0` and `τ ≥ 0`:

* `g` is strictly increasing on `r > -d_y` (`strictMonoOn_characteristic`) and takes every positive
  value there (`exists_characteristic_eq`);
* `g(r) ≤ 0` for `r ≤ -d_y` (`characteristic_nonpos`) and `g(0) = 1` (`characteristic_zero`);
* for `R₀ > 0` the equation `g(r) = R₀` has exactly one real root, which lies in `(-d_y, ∞)` and
  has the sign of `R₀ - 1` (`existsUnique_characteristic_eq`).

The page's sentence that early infection grows or decays like `e^{r₀ t}` is read through the
characteristic equation (`isSolution_exp_iff_characteristic_eq`): at the target level `λ / d_x`
and constant infectivity `β`, the function `t ↦ e^{r t}` solves the linearized delay equation
`y'(t) = β (λ / d_x) e^{-d_w τ} y(t - τ) - d_y y(t)`, written with main's point-delay functional
`MathlibExt.Analysis.ODE.DelayInstability.pointDelay`, if and only if
`R₀ = (1 + r / d_y) e^{r τ}`, with `R₀ = λ β e^{-d_w τ} / (d_x d_y)`. No asymptotic statement about
solutions of the nonlinear model is made.

## Main definitions

* `characteristic`: the right-hand side `(1 + r / d_y) e^{r τ}` of the characteristic equation.

## Main results

* `strictMonoOn_characteristic`, `exists_characteristic_eq`, `characteristic_nonpos`,
  `characteristic_zero`: the shape of the right-hand side.
* `existsUnique_characteristic_eq`: the unique real root and its sign.
* `isSolution_exp_iff_characteristic_eq`: exponential solutions of the linearized delay equation.

## Proof

On `r > -d_y` both factors of `g` are positive, the first strictly increasing and the second
nondecreasing since `τ ≥ 0`, so `g` is strictly increasing. It is at most `1 + r / d_y` for
`r ≤ 0` and at least `1 + r / d_y` for `r ≥ 0`, so the intermediate value theorem gives every
positive value. A root of `g = R₀ > 0` cannot lie in `r ≤ -d_y`, so strict monotonicity makes it
unique, and comparing with `g(0) = 1` gives its sign. The exponential solutions come from
`MathlibExt.Analysis.ODE.DelayInstability.isSolution_realExpSolution_iff` and
`pointDelay_realExpSegment`, which reduce them to `r = -d_y + e^{-τ r} K` with
`K = β (λ / d_x) e^{-d_w τ}`; this rearranges to the characteristic equation.

## References

* [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill, *Life
  cycle synchronization is a viral drug resistance mechanism* (Eqs. (3) and (6))][neagu2018life]
  (not read; unverified).
-/

namespace Domains.Biology.PopulationDynamics.FixedDelayInfectionGrowthRate

open Set

@[expose] public section

/-- **The characteristic function of the fixed-delay infection model.** For the death rate `d_y`
of infected cells and the maturation time `τ`, the right-hand side of the characteristic equation
`R₀ = (1 + r / d_y) e^{r τ}` at the exponent `r`. The model has `d_y > 0` and `τ ≥ 0`.

Source: [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill,
*Life cycle synchronization is a viral drug resistance mechanism* (Eq. (6))][neagu2018life]
(not read; unverified). -/
noncomputable def characteristic (dy τ r : ℝ) : ℝ :=
  (1 + r / dy) * Real.exp (r * τ)

end

variable {dy τ : ℝ}

/-- `1 + r / d_y` is positive when `r > -d_y`, for `d_y > 0`. -/
private theorem one_add_div_pos {r : ℝ} (hdy : 0 < dy) (hr : -dy < r) : 0 < 1 + r / dy := by
  have h : 1 + r / dy = (dy + r) / dy := by field_simp
  rw [h]
  exact div_pos (by linarith) hdy

/-- The characteristic function is continuous. -/
private theorem continuous_characteristic (dy τ : ℝ) : Continuous (characteristic dy τ) := by
  unfold characteristic
  fun_prop

/-- **The characteristic function is strictly increasing on `r > -d_y`**, for `d_y > 0` and
`τ ≥ 0`.

Source: [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill,
*Life cycle synchronization is a viral drug resistance mechanism* (Eq. (6))][neagu2018life]
(not read; unverified). -/
public theorem strictMonoOn_characteristic (hdy : 0 < dy) (hτ : 0 ≤ τ) :
    StrictMonoOn (characteristic dy τ) (Ioi (-dy)) := by
  intro x hx y _ hxy
  have hx' : 0 < 1 + x / dy := one_add_div_pos hdy hx
  have hlin : 1 + x / dy < 1 + y / dy := by
    have := div_lt_div_of_pos_right hxy hdy
    linarith
  have hexp : Real.exp (x * τ) ≤ Real.exp (y * τ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hxy.le hτ)
  unfold characteristic
  calc (1 + x / dy) * Real.exp (x * τ) < (1 + y / dy) * Real.exp (x * τ) :=
        mul_lt_mul_of_pos_right hlin (Real.exp_pos _)
    _ ≤ (1 + y / dy) * Real.exp (y * τ) :=
        mul_le_mul_of_nonneg_left hexp (hx'.trans hlin).le

/-- **On `r > -d_y` the characteristic function takes every positive value**, for `d_y > 0` and
`τ ≥ 0`.

Source: [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill,
*Life cycle synchronization is a viral drug resistance mechanism* (Eq. (6))][neagu2018life]
(not read; unverified). -/
public theorem exists_characteristic_eq (hdy : 0 < dy) (hτ : 0 ≤ τ) {R : ℝ} (hR : 0 < R) :
    ∃ r, -dy < r ∧ characteristic dy τ r = R := by
  set s := min R 1 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := by
    have := min_le_right R 1
    linarith
  have hsR : s < R := by
    have := min_le_left R 1
    linarith
  set a := -dy + dy * s with ha
  set b := dy * R with hb
  have ha0 : a < 0 := by nlinarith
  have hb0 : 0 ≤ b := by positivity
  have hga : characteristic dy τ a ≤ R := by
    have h1 : 1 + a / dy = s := by
      rw [ha]
      field_simp
      ring
    have h2 : Real.exp (a * τ) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ha0.le hτ)
    unfold characteristic
    rw [h1]
    nlinarith
  have hgb : R ≤ characteristic dy τ b := by
    have h1 : 1 + b / dy = 1 + R := by
      rw [hb, mul_div_cancel_left₀ R hdy.ne']
    have h2 : 1 ≤ Real.exp (b * τ) := Real.one_le_exp (mul_nonneg hb0 hτ)
    unfold characteristic
    rw [h1]
    nlinarith
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc (ha0.le.trans hb0)
    (continuous_characteristic dy τ).continuousOn ⟨hga, hgb⟩
  refine ⟨r, ?_, hgr⟩
  have : -dy < a := by nlinarith
  exact this.trans_le hr.1

/-- **The characteristic function is nonpositive on `r ≤ -d_y`**, for `d_y > 0` and every real
`τ`.

Source: [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill,
*Life cycle synchronization is a viral drug resistance mechanism* (Eq. (6))][neagu2018life]
(not read; unverified). -/
public theorem characteristic_nonpos (hdy : 0 < dy) (τ : ℝ) {r : ℝ} (hr : r ≤ -dy) :
    characteristic dy τ r ≤ 0 := by
  have h : 1 + r / dy ≤ 0 := by
    have h1 : 1 + r / dy = (dy + r) / dy := by field_simp
    rw [h1]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hdy.le
  exact mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le

/-- **The characteristic function equals `1` at `r = 0`**, for all real `d_y` and `τ`.

Source: [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill,
*Life cycle synchronization is a viral drug resistance mechanism* (Eq. (6))][neagu2018life]
(not read; unverified). -/
public theorem characteristic_zero (dy τ : ℝ) : characteristic dy τ 0 = 1 := by
  simp [characteristic]

/-- **The characteristic equation has a unique real root, with the sign of `R₀ - 1`.** Let
`d_y > 0`, `τ ≥ 0` and `R₀ > 0`; the page leaves the condition `R₀ > 0` implicit (for `R₀ = 0` the
only root is `-d_y`). Then `R₀ = (1 + r / d_y) e^{r τ}` has exactly one real root `r₀`, and
`r₀ > -d_y` and `sign r₀ = sign (R₀ - 1)`.

Source: [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill,
*Life cycle synchronization is a viral drug resistance mechanism* (Eq. (6))][neagu2018life]
(not read; unverified). -/
public theorem existsUnique_characteristic_eq (hdy : 0 < dy) (hτ : 0 ≤ τ) {R₀ : ℝ}
    (hR : 0 < R₀) :
    (∃! r, R₀ = characteristic dy τ r) ∧
      ∀ r, R₀ = characteristic dy τ r → -dy < r ∧ SignType.sign r = SignType.sign (R₀ - 1) := by
  have hmono := strictMonoOn_characteristic hdy hτ
  have hgt (r : ℝ) (h : R₀ = characteristic dy τ r) : -dy < r := by
    by_contra hle
    have := characteristic_nonpos hdy τ (not_lt.1 hle)
    linarith
  have h0 : (0 : ℝ) ∈ Ioi (-dy) := neg_lt_zero.2 hdy
  refine ⟨?_, fun r h ↦ ⟨hgt r h, ?_⟩⟩
  · obtain ⟨r, hr, hgr⟩ := exists_characteristic_eq hdy hτ hR
    refine ⟨r, hgr.symm, fun r' h' ↦ ?_⟩
    exact hmono.injOn (hgt r' h') hr (h'.symm.trans hgr.symm)
  · have hr := hgt r h
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · have := hmono hr h0 hneg
      rw [characteristic_zero, ← h] at this
      rw [sign_neg hneg, sign_neg (by linarith)]
    · rw [characteristic_zero] at h
      simp [h]
    · have := hmono h0 hr hpos
      rw [characteristic_zero, ← h] at this
      rw [sign_pos hpos, sign_pos (by linarith)]

/-- **Exponential solutions of the linearized delay equation.** This is the characteristic-equation
reading of the page's sentence that early infection, before target cells are depleted, grows or
decays like `e^{r₀ t}`. At the target level `λ / d_x` and constant infectivity `β`, the infected
cells follow `y'(t) = β (λ / d_x) e^{-d_w τ} y(t - τ) - d_y y(t)`, written with main's point-delay
functional `MathlibExt.Analysis.ODE.DelayInstability.pointDelay`. The function `t ↦ e^{r t}` solves
this equation at every time `t ≥ 0`, in the sense of
`MathlibExt.Analysis.ODE.DelayInstability.IsSolution` (its values on `[-τ, 0]` are the history),
if and only if `R₀ = (1 + r / d_y) e^{r τ}`, where
`R₀ = λ β e^{-d_w τ} / (d_x d_y)`. The hypotheses are `d_y > 0` and `τ ≥ 0`; `λ, β, d_w, r` are any
reals, and so is `d_x`, with `λ / 0 = 0` when `d_x = 0`. No statement about solutions of the
nonlinear model is made.

Source: [I. A. Neagu, J. Olejarz, M. Freeman, D. I. S. Rosenbloom, M. A. Nowak and A. L. Hill,
*Life cycle synchronization is a viral drug resistance mechanism* (Eqs. (3) and (6))][neagu2018life]
(not read; unverified). -/
public theorem isSolution_exp_iff_characteristic_eq (lam β dx dw r : ℝ) (hdy : 0 < dy)
    (hτ : 0 ≤ τ) :
    MathlibExt.Analysis.ODE.DelayInstability.IsSolution τ
        (MathlibExt.Analysis.ODE.DelayInstability.pointDelay hτ
          ((-dy) • ContinuousLinearMap.id ℝ ℝ)
          ((β * (lam / dx) * Real.exp (-(dw * τ))) • ContinuousLinearMap.id ℝ ℝ))
        (MathlibExt.Analysis.ODE.DelayInstability.realExpSolution r 1) ↔
      lam * β * Real.exp (-(dw * τ)) / (dx * dy) = characteristic dy τ r := by
  set K := β * (lam / dx) * Real.exp (-(dw * τ)) with hKdef
  have hL : MathlibExt.Analysis.ODE.DelayInstability.pointDelay hτ
      ((-dy) • ContinuousLinearMap.id ℝ ℝ) (K • ContinuousLinearMap.id ℝ ℝ)
      (MathlibExt.Analysis.ODE.DelayInstability.realExpSegment τ r 1) =
      -dy + Real.exp (-τ * r) * K := by
    rw [MathlibExt.Analysis.ODE.DelayInstability.pointDelay_realExpSegment]
    simp
  rw [MathlibExt.Analysis.ODE.DelayInstability.isSolution_realExpSolution_iff, hL, smul_eq_mul,
    mul_one]
  have hK : lam * β * Real.exp (-(dw * τ)) / (dx * dy) = K / dy := by
    rw [hKdef]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hEF : Real.exp (r * τ) * Real.exp (-τ * r) = 1 := by
    rw [← Real.exp_add, show r * τ + -τ * r = 0 by ring, Real.exp_zero]
  have hdy' := hdy.ne'
  have e1 : 1 + r / dy = (dy + r) / dy := by rw [add_div, div_self hdy']
  have e2 : (1 + r / dy) * dy = dy + r := by rw [add_mul, one_mul, div_mul_cancel₀ r hdy']
  rw [hK]
  unfold characteristic
  clear_value K
  set E := Real.exp (r * τ) with hE
  set F := Real.exp (-τ * r) with hF
  clear_value E F
  constructor
  · intro h
    rw [e1, ← h, show dy + (-dy + F * K) = F * K by ring,
      show F * K / dy * E = K * (E * F) / dy by ring, hEF, mul_one]
  · intro h
    rw [div_eq_iff hdy'] at h
    have h1 : K = (dy + r) * E := by
      rw [h, ← e2]
      ring
    rw [h1]
    linear_combination (dy + r) * hEF

end Domains.Biology.PopulationDynamics.FixedDelayInfectionGrowthRate
