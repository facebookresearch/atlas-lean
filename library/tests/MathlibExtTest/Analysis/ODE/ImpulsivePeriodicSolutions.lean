/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ImpulsivePeriodicSolutions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Tests for the scalar impulsive equation with periodic impulses

For the linear field `g x = -x`, with flow `φ_t x = x e^{-t}` on `ℝ`, and for `ω > 0` and
`α > -1`: a flow on `[0, ∞)` exists, the explicit function solves the impulsive equation (from
every `X₀`), the solution from `X₀ ≠ 0` is periodic exactly for `α = e^ω - 1`, the solution from
`0` vanishes on `[0, ∞)`, the origin attracts the values at the impulse times on `(-1, 1)` for
`α < e^ω - 1` and repels them for `α > e^ω - 1`, and `φ_t` has derivative `e^{-t}` at every
`x ≠ 0`. For `h x = (1 - x)²` on `[0, 1]`, with forward flow `1 - (1 - x) / (1 + (1 - x) t)`: the
time-`1` map is strictly convex on an interval around `1 / 2` and has derivative `4 / 9` at
`1 / 2`. Also: `x ↦ (1 + α) x` maps `[0, ∞)` into itself for `α > -1`, and for `ω = 0` the
explicit function is `t ↦ φ_t X₀`.
-/

open Set Filter Topology Real
open MathlibExt.Analysis.ODE.ImpulsivePeriodicSolutions

namespace MathlibExtTest.Analysis.ODE.ImpulsivePeriodicSolutionsTest

/-- The map `(t, x) ↦ x e^{-t}`, the flow of `x' = -x` on `ℝ`. -/
private noncomputable def expFlow (t x : ℝ) : ℝ := x * exp (-t)

private lemma lipschitzOnWith_neg (U : Set ℝ) : LipschitzOnWith 1 (fun x : ℝ => -x) U :=
  LipschitzWith.id.neg.lipschitzOnWith

private lemma admissible_univ : IsAdmissibleDomain (fun x : ℝ => -x) univ :=
  isAdmissibleDomain_iff.2 (Or.inl rfl)

private lemma admissible_Ici : IsAdmissibleDomain (fun x : ℝ => -x) (Ici 0) :=
  isAdmissibleDomain_iff.2 (Or.inr ⟨neg_zero, Or.inl rfl⟩)

private lemma isFlowOn_expFlow : IsFlowOn (fun x : ℝ => -x) univ expFlow where
  map_zero x _ := by simp [expFlow]
  mapsTo _ _ _ := trivial
  hasDerivAt x _ t := by
    have := ((hasDerivAt_neg t).exp).const_mul x
    simpa [expFlow, Function.comp_def, mul_comm, mul_left_comm] using this

/-- `x' = -x` has a flow on `[0, ∞)`. -/
example : ∃ φ, IsFlowOn (fun x : ℝ => -x) (Ici 0) φ :=
  exists_isFlowOn admissible_Ici (lipschitzOnWith_neg _)

/-- For `g x = -x` on `ℝ`, `ω > 0` and `α > -1`, the explicit function built from the flow
`x e^{-t}` solves the impulsive equation from every `X₀`. -/
example {ω α X₀ : ℝ} (hω : 0 < ω) (hα : -1 < α) :
    IsImpulsiveSolution (fun x => -x) univ ω α X₀ (impulsiveSolution expFlow ω α X₀) :=
  isImpulsiveSolution_impulsiveSolution admissible_univ isFlowOn_expFlow hω hα (mem_univ X₀)

/-- For `g x = -x`, `ω > 0`, `α > -1` and `X₀ ≠ 0`, the solution from `X₀` is periodic exactly
when `α = e^ω - 1`. -/
example {ω α X₀ : ℝ} (hω : 0 < ω) (hα : -1 < α) (hX₀ : X₀ ≠ 0) :
    (∃ P > 0, ∀ t, 0 ≤ t →
        impulsiveSolution expFlow ω α X₀ (t + P) = impulsiveSolution expFlow ω α X₀ t) ↔
      α = exp ω - 1 := by
  have hne : expFlow ω X₀ ≠ 0 := by simp [expFlow, hX₀, (exp_pos _).ne']
  rw [(periodic_iff_eq_div_sub_one admissible_univ (lipschitzOnWith_neg univ) isFlowOn_expFlow hω
    hα (mem_univ X₀)).1 hne]
  have : X₀ / expFlow ω X₀ = exp ω := by
    simp only [expFlow, exp_neg]
    field_simp
  rw [this]

/-- For `g x = -x`, `ω > 0` and `α > -1`, the solution from `0` vanishes on `[0, ∞)`. -/
example {ω α : ℝ} (hω : 0 < ω) (hα : -1 < α) {t : ℝ} (ht : 0 ≤ t) :
    impulsiveSolution expFlow ω α 0 t = 0 :=
  (periodic_iff_eq_div_sub_one admissible_univ (lipschitzOnWith_neg univ) isFlowOn_expFlow hω hα
    (mem_univ 0)).2.1 (by simp [expFlow]) neg_zero t ht

/-- For `g x = -x`, `ω > 0` and `-1 < α < e^ω - 1`, the origin attracts the values at the
impulse times of the solutions from `(-1, 1)`. -/
example {ω α : ℝ} (hω : 0 < ω) (hα : -1 < α) (hlt : α < exp ω - 1) :
    IsAttractiveOn expFlow ω α 0 (Ioo (-1) 1) := by
  have hc : (1 + α) * exp (-ω) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos ω)]
    linarith
  refine isAttractiveOn_of_sign admissible_univ (lipschitzOnWith_neg univ) isFlowOn_expFlow hω hα
    (subset_univ _) ⟨by norm_num, by norm_num⟩ (fun x hx => ?_) (fun x hx => ?_)
  · have := mul_neg_of_neg_of_pos hx.2 (sub_pos.2 hc)
    simp only [expFlow]
    nlinarith
  · have := mul_pos hx.1 (sub_pos.2 hc)
    simp only [expFlow]
    nlinarith

/-- For `g x = -x`, `ω > 0` and `α > e^ω - 1`, the origin repels the values at the impulse times
of the solutions from `(-1, 1)`. -/
example {ω α : ℝ} (hω : 0 < ω) (hα : -1 < α) (hgt : exp ω - 1 < α) :
    IsRepulsiveOn expFlow ω α 0 (Ioo (-1) 1) := by
  have hc : 1 < (1 + α) * exp (-ω) := by
    rw [exp_neg, ← div_eq_mul_inv, one_lt_div (exp_pos ω)]
    linarith
  refine isRepulsiveOn_of_sign admissible_univ (lipschitzOnWith_neg univ) isFlowOn_expFlow hω hα
    (subset_univ _) ⟨by norm_num, by norm_num⟩ (fun x hx => ?_) (fun x hx => ?_)
  · have := mul_neg_of_neg_of_pos hx.2 (sub_pos.2 hc)
    simp only [expFlow]
    nlinarith
  · have := mul_pos hx.1 (sub_pos.2 hc)
    simp only [expFlow]
    nlinarith

/-- For `h x = -x` and every real `t`, `x ↦ x e^{-t}` has derivative `e^{-t}` at every
`x ≠ 0`. -/
example (t x : ℝ) (hx : x ≠ 0) : HasDerivAt (expFlow t) (exp (-t)) x := by
  have := IsFlowOn.hasDerivAt_apply_of_ne_zero isFlowOn_expFlow LipschitzWith.id.neg
    (neg_ne_zero.2 hx) t
  convert this using 1
  simp only [expFlow]
  field_simp

/-- The map `(t, x) ↦ 1 - (1 - x) / (1 + (1 - x) t)`, a forward flow of `x' = (1 - x)²` on
`[0, 1]`. -/
private noncomputable def sqFlow (t x : ℝ) : ℝ := 1 - (1 - x) / (1 + (1 - x) * t)

private lemma isSemiflowOn_sqFlow :
    IsSemiflowOn (fun x : ℝ => (1 - x) ^ 2) (Icc 0 1) sqFlow where
  map_zero x _ := by simp [sqFlow]
  mem x hx t ht := by
    have hu : 0 ≤ 1 - x := by linarith [hx.2]
    have hd : 0 < 1 + (1 - x) * t := by positivity
    have h1 : (1 - x) / (1 + (1 - x) * t) ≤ 1 - x :=
      div_le_self hu (by nlinarith [mul_nonneg hu ht])
    have h2 : 0 ≤ (1 - x) / (1 + (1 - x) * t) := div_nonneg hu hd.le
    constructor <;> simp only [sqFlow] <;> linarith [hx.1]
  isIntegralCurveOn x hx t ht := by
    have hu : 0 ≤ 1 - x := by linarith [hx.2]
    have ht' : (0 : ℝ) ≤ t := ht
    have hd : 1 + (1 - x) * t ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => 1 + (1 - x) * s) (1 - x) t := by
      simpa using ((hasDerivAt_id' t).const_mul (1 - x)).const_add 1
    have h2 := ((h1.inv hd).const_mul (1 - x)).const_sub 1
    have hfun : (fun s => sqFlow s x) = fun s => 1 - (1 - x) * (1 + (1 - x) * s)⁻¹ := by
      funext s
      simp only [sqFlow, div_eq_mul_inv]
    rw [hfun]
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    simp only [div_eq_mul_inv]
    field_simp
    ring

/-- The time-`1` map of that forward flow is strictly convex on an interval around `1 / 2`. -/
example : ∃ ε > 0, StrictConvexOn ℝ (Icc (1 / 2 - ε) (1 / 2 + ε)) (sqFlow 1) := by
  have hderiv : ∀ y : ℝ, deriv (fun x : ℝ => (1 - x) ^ 2) y = -(2 * (1 - y)) := fun y => by
    have := ((hasDerivAt_id' y).const_sub 1).pow 2
    rw [show (fun x : ℝ => (1 - x) ^ 2) = (fun x : ℝ => 1 - x) ^ 2 from rfl, this.deriv]
    ring
  refine strictConvexOn_of_deriv_lt_deriv_apply (h := fun x : ℝ => (1 - x) ^ 2) (a := 0) (b := 1)
    ((contDiff_const.sub contDiff_id).pow 2).contDiffOn
    (fun x hx => pow_pos (sub_pos.2 hx.2) 2) (by norm_num) isSemiflowOn_sqFlow zero_le_one
    ⟨by norm_num, by norm_num⟩ ?_
  rw [hderiv, hderiv]
  norm_num [sqFlow]

/-- The time-`1` map of that forward flow has derivative `4 / 9` at `1 / 2`. -/
example : HasDerivAt (sqFlow 1) (4 / 9) (1 / 2) := by
  have := IsSemiflowOn.hasDerivAt_apply (h := fun x : ℝ => (1 - x) ^ 2) (a := 0) (b := 1)
    ((contDiff_const.sub contDiff_id).pow 2).contDiffOn
    (fun x hx => pow_pos (sub_pos.2 hx.2) 2) (by norm_num) isSemiflowOn_sqFlow zero_le_one
    (x := 1 / 2) ⟨by norm_num, by norm_num⟩
  convert this using 1
  norm_num [sqFlow]

/-- For `α > -1`, `x ↦ (1 + α) x` maps `[0, ∞)` into itself. -/
example {α x : ℝ} (hα : -1 < α) (hx : x ∈ Ici (0 : ℝ)) : (1 + α) * x ∈ Ici (0 : ℝ) :=
  IsAdmissibleDomain.mul_mem (g := fun x : ℝ => -x) admissible_Ici
    (by linarith) hx

/-- For `ω = 0` the explicit function is `t ↦ φ_t X₀`, for any `φ`, `α` and `X₀`. -/
example (φ : ℝ → ℝ → ℝ) (α X₀ t : ℝ) : impulsiveSolution φ 0 α X₀ t = φ t X₀ := by
  rw [impulsiveSolution_def]
  simp

end MathlibExtTest.Analysis.ODE.ImpulsivePeriodicSolutionsTest
