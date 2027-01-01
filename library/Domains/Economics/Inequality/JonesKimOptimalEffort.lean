/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Inequality.JonesKimEntrepreneurs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal entrepreneurial effort

With affine log income per unit of capital and affine worker value, an entrepreneur's
Hamilton–Jacobi–Bellman equation has a solution affine in time and in log capital.
If the effort prescribed by the first-order condition is positive, it uniquely
maximizes the objective for this solution at every state and time.
-/

@[expose] public section

open Real Set

namespace Domains.Economics.Inequality.JonesKim.Entrepreneurs

variable (M : Entrepreneurs)

/-- The discount rate plus the rates of creative and exogenous destruction. -/
noncomputable def κ : ℝ := M.ρ + M.δ + M.δbar

/-- The effective discount rate is positive. -/
theorem κ_pos : 0 < M.κ :=
  add_pos (add_pos_of_pos_of_nonneg M.ρ_pos M.δ_nonneg) M.δbar_pos

/-- The interior effort formula `Ω - β κ / φ`. The balanced growth path result
assumes this quantity is positive. -/
noncomputable def optimalEffort : ℝ := M.Ω - M.β * M.κ / M.φ

/-- The drift of log capital at the effort given by the interior formula. -/
theorem logDrift_optimalEffort :
    M.logDrift M.optimalEffort = M.φ * (1 - M.τ) - M.β * M.κ - M.σ ^ 2 / 2 := by
  rw [logDrift, optimalEffort, Ω, mul_sub, mul_div_cancel₀ _ M.φ_pos.ne']

/-- The expression maximized in `IsHJBSolution` at capital `x`, time `t` and effort `e`,
for the candidate value function `V`. -/
noncomputable def hjbObjective (V : ℝ → ℝ → ℝ) (x t e : ℝ) : ℝ :=
  log (M.ψ t) + log x + M.β * log (M.Ω - e) + M.φ * e * x * deriv (fun y => V y t) x +
    1 / 2 * M.σ ^ 2 * x ^ 2 * deriv (deriv fun y => V y t) x +
    deriv (fun s => V x s) t + (M.δ + M.δbar) * (M.Vw t - V x t)

/-- The existing `IsHJBSolution` condition written with `hjbObjective`. At positive capital
the three partial derivatives must exist and the maximum over `[0, Ω)` must equal `ρ V`. -/
theorem isHJBSolution_iff_hjbObjective (V : ℝ → ℝ → ℝ) :
    M.IsHJBSolution V ↔ ∀ x, 0 < x → ∀ t,
      DifferentiableAt ℝ (fun y => V y t) x ∧ DifferentiableAt ℝ (deriv fun y => V y t) x ∧
        DifferentiableAt ℝ (fun s => V x s) t ∧
        IsGreatest (M.hjbObjective V x t '' Ico 0 M.Ω) (M.ρ * V x t) :=
  Iff.rfl

private theorem affine_log_derivatives (a b : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    let V := fun y s => a + b * s + log y / M.κ
    HasDerivAt (fun y => V y t) (x⁻¹ / M.κ) x ∧
      HasDerivAt (deriv fun y => V y t) (-(x ^ 2)⁻¹ / M.κ) x ∧
      HasDerivAt (fun s => V x s) b t := by
  intro V
  refine ⟨((hasDerivAt_log hx.ne').div_const _).const_add _, ?_, ?_⟩
  · have hd : deriv (fun y => V y t) = fun y => y⁻¹ / M.κ := by
      funext y
      simp only [V, deriv_const_add, deriv_div_const, deriv_log]
    rw [hd]
    exact (hasDerivAt_inv hx.ne').div_const _
  · simpa only [mul_one] using
      ((((hasDerivAt_id' t).const_mul b).const_add a).add_const (log x / M.κ))

private theorem hjbObjective_affine_log (a b : ℝ) {x : ℝ} (hx : 0 < x) (t e : ℝ) :
    let V := fun y s => a + b * s + log y / M.κ
    M.hjbObjective V x t e =
      log (M.ψ t) + log x + M.β * log (M.Ω - e) + M.logDrift e / M.κ + b +
        (M.δ + M.δbar) * (M.Vw t - V x t) := by
  intro V
  obtain ⟨hx₁, hx₂, ht⟩ := M.affine_log_derivatives a b hx t
  rw [hjbObjective, hx₁.deriv, hx₂.deriv, ht.deriv, logDrift]
  have h₁ : x * (x⁻¹ / M.κ) = 1 / M.κ := by rw [← mul_div_assoc, mul_inv_cancel₀ hx.ne']
  have h₂ : x ^ 2 * (-(x ^ 2)⁻¹ / M.κ) = -1 / M.κ := by
    rw [← mul_div_assoc, mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 hx.ne')]
  rw [mul_assoc (M.φ * e), h₁, mul_assoc (1 / 2 * M.σ ^ 2), h₂]
  ring

private theorem hjbObjective_optimalEffort {u v r s : ℝ}
    (hψ : ∀ t, log (M.ψ t) = u + v * t) (hw : ∀ t, M.Vw t = r + s * t)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    let b := (v + (M.δ + M.δbar) * s) / M.κ
    let a := (u + M.β * log (M.Ω - M.optimalEffort) + M.logDrift M.optimalEffort / M.κ +
      b + (M.δ + M.δbar) * r) / M.κ
    let V := fun y z => a + b * z + log y / M.κ
    M.hjbObjective V x t M.optimalEffort = M.ρ * V x t := by
  intro b a V
  have hV : M.κ * V x t =
      u + M.β * log (M.Ω - M.optimalEffort) + M.logDrift M.optimalEffort / M.κ +
        b + (M.δ + M.δbar) * r + (v + (M.δ + M.δbar) * s) * t + log x := by
    dsimp only [V, a, b]
    rw [mul_add, mul_add, ← mul_assoc M.κ, mul_div_cancel₀ _ M.κ_pos.ne',
      mul_div_cancel₀ _ M.κ_pos.ne', mul_div_cancel₀ _ M.κ_pos.ne']
  have hρ : M.ρ = M.κ - (M.δ + M.δbar) := by unfold κ; ring
  rw [M.hjbObjective_affine_log a b hx, hψ, hw, hρ, sub_mul, hV]
  ring

private theorem optimalEffort_lt : M.optimalEffort < M.Ω :=
  sub_lt_self _ (div_pos (mul_pos M.β_pos M.κ_pos) M.φ_pos)

private theorem effort_strict {e : ℝ} (he : e < M.Ω) (hne : e ≠ M.optimalEffort) :
    M.β * log (M.Ω - e) + M.φ * e / M.κ <
      M.β * log (M.Ω - M.optimalEffort) + M.φ * M.optimalEffort / M.κ := by
  let f := fun y => M.β * log (M.Ω - y) + M.φ * y / M.κ
  have hd (y : ℝ) (hy : y < M.Ω) :
      HasDerivAt f (-M.β / (M.Ω - y) + M.φ / M.κ) y := by
    have hlog := ((hasDerivAt_id' y).const_sub M.Ω).log (sub_pos.mpr hy).ne'
    convert (hlog.const_mul M.β).add (((hasDerivAt_id' y).const_mul M.φ).div_const M.κ)
      using 1
    ring
  have hc : StrictConcaveOn ℝ (Iio M.Ω) f := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Iio _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) ?_
    intro y hy z hz hyz
    have hy' : y < M.Ω := interior_subset hy
    have hz' : z < M.Ω := interior_subset hz
    rw [(hd y hy').deriv, (hd z hz').deriv, neg_div, neg_div]
    exact add_lt_add_left (neg_lt_neg
      (div_lt_div_of_pos_left M.β_pos (sub_pos.mpr hz') (sub_lt_sub_left hyz _))) _
  have hzero : HasDerivAt f 0 M.optimalEffort := by
    have hk := M.κ_pos
    have hb := M.β_pos
    have hp := M.φ_pos
    have h : -M.β / (M.Ω - M.optimalEffort) + M.φ / M.κ = 0 := by
      rw [optimalEffort, sub_sub_cancel]
      field_simp
      ring
    exact h ▸ hd M.optimalEffort M.optimalEffort_lt
  rcases hne.lt_or_gt with h | h
  · exact (slope_pos_iff_of_le h.le).mp (hc.lt_slope_of_hasDerivAt he M.optimalEffort_lt h hzero)
  · exact (slope_neg_iff_of_le h.le).mp (hc.slope_lt_of_hasDerivAt M.optimalEffort_lt he h hzero)

/-- **Optimal entrepreneurial effort.** Suppose that `log (ψ t) = u + v t` and the worker
value is `r + s t` along a balanced growth path. If `Ω - β κ / φ > 0`, this effort lies in
`[0, Ω)`. The value function with the coefficients below solves the entrepreneur's HJB
equation. For every positive capital level and every time, an admissible effort attains
the maximum for this solution if and only if it equals `Ω - β κ / φ`.

Source: C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality",
*Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190>
(published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>),
Section IV.A, Proposition 1 and equation (13) (pp. 1799–1800) (not read; unverified).
The online Appendix D was also not read. -/
theorem isHJBSolution_and_unique_optimalEffort (he : 0 < M.optimalEffort) {u v r s : ℝ}
    (hψ : ∀ t, log (M.ψ t) = u + v * t) (hw : ∀ t, M.Vw t = r + s * t) :
    let b := (v + (M.δ + M.δbar) * s) / M.κ
    let a := (u + M.β * log (M.Ω - M.optimalEffort) + M.logDrift M.optimalEffort / M.κ +
      b + (M.δ + M.δbar) * r) / M.κ
    let V := fun y z => a + b * z + log y / M.κ
    M.optimalEffort ∈ Ico 0 M.Ω ∧ M.IsHJBSolution V ∧
      ∀ x, 0 < x → ∀ t e, e ∈ Ico 0 M.Ω →
        (M.hjbObjective V x t e = M.ρ * V x t ↔ e = M.optimalEffort) := by
  intro b a V
  have hmem : M.optimalEffort ∈ Ico 0 M.Ω := ⟨he.le, M.optimalEffort_lt⟩
  have hmax (x : ℝ) (hx : 0 < x) (t : ℝ) :
      M.hjbObjective V x t M.optimalEffort = M.ρ * V x t :=
    M.hjbObjective_optimalEffort hψ hw hx t
  have hlt (x : ℝ) (hx : 0 < x) (t e : ℝ) (h : e < M.Ω) (hne : e ≠ M.optimalEffort) :
      M.hjbObjective V x t e < M.ρ * V x t := by
    rw [← hmax x hx t, M.hjbObjective_affine_log a b hx, M.hjbObjective_affine_log a b hx,
      logDrift, logDrift, sub_div, sub_div]
    linarith only [M.effort_strict h hne]
  refine ⟨hmem, (M.isHJBSolution_iff_hjbObjective V).mpr ?_, ?_⟩
  · intro x hx t
    obtain ⟨hx₁, hx₂, ht⟩ := M.affine_log_derivatives a b hx t
    refine ⟨hx₁.differentiableAt, hx₂.differentiableAt, ht.differentiableAt,
      ⟨M.optimalEffort, hmem, hmax x hx t⟩, ?_⟩
    rintro _ ⟨e, he', rfl⟩
    by_cases h : e = M.optimalEffort
    · exact h ▸ (hmax x hx t).le
    · exact (hlt x hx t e he'.2 h).le
  · intro x hx t e he'
    constructor
    · exact fun h => by_contra fun hne => (hlt x hx t e he'.2 hne).ne h
    · rintro rfl
      exact hmax x hx t

end Domains.Economics.Inequality.JonesKim.Entrepreneurs
