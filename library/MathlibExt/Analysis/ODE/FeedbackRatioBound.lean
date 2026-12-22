/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.ODE.LyapunovStability

/-!
# A feedback inequality that keeps one quantity at least a multiple of another

Let `m` and `s` be real functions of time with right derivatives `m'` and `s'` within `[0, ∞)`
at every `t ≥ 0`, and let `α ≥ 0` and `ω ≥ 0`. Suppose `s(0) ≥ 0` and, for every `t ≥ 0`,

  `s'(t) ≥ α max(m'(t), 0) - ω (s(t) - α m(t))`.

Then `s(t) ≥ α (1 - e^{-ω t}) m(t)` for every `t ≥ 0`: the function
`g(t) = s(t) - α (1 - e^{-ω t}) m(t)` satisfies `g' ≥ -ω g` and `g(0) = s(0) ≥ 0`. No sign
condition on `m` is needed, and the bound holds even where `m` vanishes, where the ratio
`s / m` that the inequality controls is undefined.

In Bliman's state-feedback design for sterile insect releases, `m` is the wild male population
`M`, `s` is the sterile male population `M_s` with `M_s' = u - δ_s M_s`, and the hypothesis is
the release condition `u ≥ α |M'|_+ + ω α M + (δ_s - ω) M_s`.

## Main results

* `mul_one_sub_exp_mul_le_of_feedback`: `α (1 - e^{-ω t}) m(t) ≤ s(t)` for `t ≥ 0`.
* `exists_forall_mul_le_of_feedback`: if moreover `α > 0`, `ω > 0`, `α' < α` and `m(t) ≥ 0`
  for `t ≥ 0`, then there is `T ≥ 0` with `α' m(t) ≤ s(t)` for every `t ≥ T`.

## References

* P.-A. Bliman, *Basic offspring number and robust feedback design for the biological control
  of vectors by sterile insect release technique*, Proceedings of the 2025 European Control
  Conference (ECC); preprint arXiv:2410.23729v2, Section IV, Eqs. (9) and (12) and the sketch of
  proof of Theorem 3.
-/

@[expose] public section

open Real Set

namespace MathlibExt.Analysis.ODE.FeedbackRatioBound

/-- **A feedback inequality keeps `s` at least `α (1 - e^{-ω t}) m`.** Let `α ≥ 0` and `ω ≥ 0`.
Let `m` and `s` have right derivatives `m' t` and `s' t` within `[0, ∞)` at every `t ≥ 0`, let
`s 0 ≥ 0`, and suppose `α * max (m' t) 0 - ω * (s t - α * m t) ≤ s' t` for every `t ≥ 0`.
Then `α * (1 - exp (-ω * t)) * m t ≤ s t` for every `t ≥ 0`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section IV, Eqs. (9) and (12) and the sketch of proof of
Theorem 3. -/
theorem mul_one_sub_exp_mul_le_of_feedback {m m' s s' : ℝ → ℝ} {α ω : ℝ} (hα : 0 ≤ α)
    (hω : 0 ≤ ω) (hm : ∀ t, 0 ≤ t → HasDerivWithinAt m (m' t) (Ici 0) t)
    (hs : ∀ t, 0 ≤ t → HasDerivWithinAt s (s' t) (Ici 0) t) (hs₀ : 0 ≤ s 0)
    (hfb : ∀ t, 0 ≤ t → α * max (m' t) 0 - ω * (s t - α * m t) ≤ s' t) {t : ℝ}
    (ht : 0 ≤ t) : α * (1 - exp (-ω * t)) * m t ≤ s t := by
  set u : ℝ → ℝ := fun τ => α * (1 - exp (-ω * τ)) * m τ - s τ with hu_def
  set u' : ℝ → ℝ := fun τ =>
    α * (exp (-ω * τ) * ω) * m τ + α * (1 - exp (-ω * τ)) * m' τ - s' τ with hu'_def
  have hderiv : ∀ τ, 0 ≤ τ → HasDerivWithinAt u (u' τ) (Ici 0) τ := by
    intro τ hτ
    have he : HasDerivAt (fun x => exp (-ω * x)) (exp (-ω * τ) * (-ω * 1)) τ :=
      ((hasDerivAt_id' τ).const_mul (-ω)).exp
    have h1 : HasDerivWithinAt (fun x => 1 - exp (-ω * x)) (-(exp (-ω * τ) * (-ω * 1)))
        (Ici 0) τ := he.hasDerivWithinAt.const_sub 1
    have h2 := ((h1.const_mul α).mul (hm τ hτ)).sub (hs τ hτ)
    convert h2 using 1
    simp only [hu'_def]
    ring
  have hbound : ∀ τ, 0 ≤ τ → u' τ ≤ -ω * u τ := by
    intro τ hτ
    have he0 : 0 < exp (-ω * τ) := exp_pos _
    have he1 : exp (-ω * τ) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have key : α * (1 - exp (-ω * τ)) * m' τ ≤ α * max (m' τ) 0 := by
      rcases le_total 0 (m' τ) with h | h
      · rw [max_eq_left h]
        have : 0 ≤ α * exp (-ω * τ) * m' τ := mul_nonneg (mul_nonneg hα he0.le) h
        linarith
      · rw [max_eq_right h]
        have : 0 ≤ α * (1 - exp (-ω * τ)) := mul_nonneg hα (by linarith)
        nlinarith
    have := hfb τ hτ
    simp only [hu'_def, hu_def]
    linarith
  have h := le_exp_mul_of_hasDerivWithinAt_Ici hderiv hbound ht
  have hu0 : u 0 = -s 0 := by simp [hu_def]
  rw [hu0] at h
  have hut : u t ≤ 0 := by nlinarith [exp_pos (-ω * t)]
  simp only [hu_def] at hut
  linarith

/-- **Eventually `s ≥ α' m` for every `α' < α`.** Let `0 < α`, `0 < ω` and `α' < α`. Let `m`
and `s` have right derivatives `m' t` and `s' t` within `[0, ∞)` at every `t ≥ 0`, with
`m t ≥ 0` for `t ≥ 0` and `s 0 ≥ 0`, and suppose
`α * max (m' t) 0 - ω * (s t - α * m t) ≤ s' t` for every `t ≥ 0`. Then there is `T ≥ 0` with
`α' * m t ≤ s t` for every `t ≥ T`.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section IV, Eqs. (6), (9) and (12) and the sketch of proof of
Theorem 3. -/
theorem exists_forall_mul_le_of_feedback {m m' s s' : ℝ → ℝ} {α ω α' : ℝ} (hα : 0 < α)
    (hω : 0 < ω) (hα' : α' < α) (hm : ∀ t, 0 ≤ t → HasDerivWithinAt m (m' t) (Ici 0) t)
    (hs : ∀ t, 0 ≤ t → HasDerivWithinAt s (s' t) (Ici 0) t) (hs₀ : 0 ≤ s 0)
    (hm₀ : ∀ t, 0 ≤ t → 0 ≤ m t)
    (hfb : ∀ t, 0 ≤ t → α * max (m' t) 0 - ω * (s t - α * m t) ≤ s' t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → α' * m t ≤ s t := by
  refine ⟨max 0 (log (α / (α - α')) / ω), le_max_left _ _, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hT : log (α / (α - α')) / ω ≤ t := (le_max_right _ _).trans ht
  have hpos : 0 < α - α' := by linarith
  have h1 : log (α / (α - α')) ≤ t * ω := (div_le_iff₀ hω).1 hT
  have h2 : -ω * t ≤ log ((α - α') / α) := by
    rw [← inv_div, log_inv]
    linarith
  have hexp : exp (-ω * t) ≤ (α - α') / α :=
    calc exp (-ω * t) ≤ exp (log ((α - α') / α)) := exp_le_exp.2 h2
      _ = (α - α') / α := exp_log (div_pos hpos hα)
  have hcoef : α' ≤ α * (1 - exp (-ω * t)) := by
    have := (le_div_iff₀ hα).1 hexp
    linarith
  calc α' * m t ≤ α * (1 - exp (-ω * t)) * m t :=
        mul_le_mul_of_nonneg_right hcoef (hm₀ t ht0)
    _ ≤ s t := mul_one_sub_exp_mul_le_of_feedback hα.le hω.le hm hs hs₀ hfb ht0

end MathlibExt.Analysis.ODE.FeedbackRatioBound
