/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathlibExt.Analysis.Calculus.Hessian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Chords controlled by smooth upper supports

Subtract the quadratic through the endpoint values with second derivative
strictly larger than that of each supplied upper support at contact.
An interior minimum would violate the second derivative test.
-/

namespace MathlibExt.Geometry.TorusCollapse

local notation "∞" => ((⊤ : ENat) : WithTop ENat)
local notation "I" => Set.Icc (0 : ℝ) 1

-- Differentiate a translated quadratic via `HasDerivAt.mul`.
private theorem quadratic_deriv (a b x t : ℝ) :
    HasDerivAt (fun s => a * (x + s) * (x + s) + b * (x + s)) (2 * a * (x + t) + b) t := by
  have h := (hasDerivAt_id' t).const_add x
  exact (((h.const_mul a).mul h).add (h.const_mul b)).congr_deriv (by ring)

private theorem no_minimum {e : ℝ → ℝ} {a b x : ℝ} (he : ContDiff ℝ ∞ e)
    (hmin : IsLocalMin (fun s => e s - (a * (x + s) * (x + s) + b * (x + s))) 0) :
    2 * a ≤ deriv (deriv e) 0 := by
  have h := hmin.deriv_deriv_nonneg (by apply (show ContDiff ℝ ∞ _ by fun_prop).of_le; simp)
  have hd (t : ℝ) := (he.differentiable (by simp) t).hasDerivAt
  have hf : deriv (fun s => e s - (a * (x + s) * (x + s) + b * (x + s))) =
      fun t => deriv e t - (2 * a * (x + t) + b) :=
    funext fun t => ((hd t).sub (quadratic_deriv a b x t)).deriv
  have h₁ := ((contDiff_infty_iff_deriv.mp he).2.differentiable (by simp) 0).hasDerivAt
  have h₂ := ((((hasDerivAt_id' (0 : ℝ)).const_add x).const_mul (2 * a)).add_const b)
  erw [hf, (h₁.sub h₂).deriv] at h
  linarith

/-- Let `f` be continuous on the unit interval with a smooth global upper
support at each interior point (using displacement as parameter) whose
second derivative at contact is strictly less than `2a`. If a function
`E` dominating `f` on the line agrees with it at zero and is differentiable there, the increase
across the interval is at most its derivative plus `a`. The interior
step uses `IsLocalMin.deriv_deriv_nonneg`. -/
public theorem support_chord {f E : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f I)
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ e : ℝ → ℝ, ContDiff ℝ ∞ e ∧
      (∀ s, f (x + s) ≤ e s) ∧ e 0 = f x ∧ deriv (deriv e) 0 < 2 * a)
    (he : DifferentiableAt ℝ E 0) (he₀ : E 0 = f 0) (hu : ∀ s, f s ≤ E s) :
    f 1 ≤ f 0 + deriv E 0 + a := by
  let b := f 1 - f 0 - a
  let q := fun t => a * t * t + b * t
  let g := fun t => f t - q t
  have hg : ContinuousOn g I := hf.sub (by unfold q; fun_prop)
  have h0 : g 0 = f 0 := by simp [g, q]
  have h1 : g 1 = f 0 := by unfold g q b; ring
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hg
  have heq : g x = f 0 := by
    rcases hx.1.eq_or_lt with ha | ha
    · exact ha ▸ h0
    rcases hx.2.eq_or_lt with hb | hb
    · exact hb.symm ▸ h1
    obtain ⟨e, hs, hle, hc, hd⟩ := h x ⟨ha, hb⟩
    have hmin : IsLocalMin (fun s => e s - q (x + s)) 0 := by
      have ht : ∀ᶠ s in nhds (0 : ℝ), x + s ∈ I :=
        (continuous_const.add continuous_id').continuousAt.eventually
          (Icc_mem_nhds (by simpa using ha) (by simpa using hb))
      refine ht.mono fun s hs => ?_
      change e 0 - q (x + 0) ≤ e s - q (x + s)
      rw [hc, add_zero]
      exact (hm hs).trans (sub_le_sub (hle s) le_rfl)
    exact (hd.not_ge (no_minimum hs hmin)).elim
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp he.hasDerivAt).2
  have hb : b ≤ deriv E 0 := by
    have hq : HasDerivAt q b 0 := by simpa [q] using quadratic_deriv a b 0 0
    apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hq).2 ht
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)]
      with s hs hst
    rw [slope_def_field, slope_def_field, he₀, sub_zero]
    have hh : g x ≤ g s := hm ⟨le_of_lt hs, hst⟩
    rw [heq] at hh
    have hq0 : q 0 = 0 := by simp [q]
    unfold g at hh
    exact div_le_div_of_nonneg_right (by linarith [hu s]) (le_of_lt hs)
  unfold b at hb
  linarith

end MathlibExt.Geometry.TorusCollapse
