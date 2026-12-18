/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/NumberTheory/LSeries/AbstractFuncEq.lean` (Mathlib):
Copyright (c) 2024 David Loeffler. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: David Loeffler
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.BinaryThetaCompletedBound

/-!
# Continuity of the completed Epstein zeta function in the form

For fixed `s`, the entire part `Λ₀(w, s)` of the completed Epstein zeta function of
`|m + nw|²/Im w` depends continuously on `w` in the upper half-plane. It is written here as a
function `MetaMathlibExt.binaryThetaΛ₀ w s` defined for all `w`, equal to the `Λ₀` of
`binaryThetaFEPair w` for `Im w > 0`.

## Proof

Dominated convergence for the Mellin integral: `Θ_w(t)` is continuous in `w` by uniform convergence
of its series on compact subsets of the upper half-plane, and the uniform bound
`exists_norm_binaryTheta_sub_one_le` (with `Θ_{w + k} = Θ_w` for integers `k`) dominates the
integrand near any `w₀`.

## Main results

* `MetaMathlibExt.binaryThetaΛ₀` and `MetaMathlibExt.binaryThetaFEPair_Λ₀_eq`.
* `MetaMathlibExt.continuousOn_binaryThetaΛ₀`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Real MeasureTheory Set Filter Topology

/-- **The entire part of the completed Epstein zeta function of a binary form.** For `Im w > 0`
and every `s ∈ ℂ`, `Λ₀(w, s)` is the Mellin transform `∫_0^∞ t^{s-1} f_w(t) dt` of the function
`f_w` with `f_w(t) = Θ_w(t) - 1` for `t > 1`, `f_w(t) = Θ_w(t) - t^{-1}` for `0 < t < 1` and
`f_w(1) = 0`, where `Θ_w(t) = ∑_{(m, n) ∈ ℤ²} e^{-π t Q_w(m, n)}` (`binaryTheta`) is the theta
series of the positive definite form `Q_w(m, n) = |m + nw|² / Im w`. It is the `Λ₀` of
`binaryThetaFEPair w` (`binaryThetaFEPair_Λ₀_eq`), the entire function `Λ(w, s) + 1/s + 1/(1 - s)`,
with `Λ(w, s)` the completed Epstein zeta function of `Q_w`.

The definition is the specialisation of Mathlib's `WeakFEPair.Λ₀` and `WeakFEPair.f_modif` to the
theta function of `Q_w`. It is written for every `w ∈ ℂ` with Lean's totalised `tsum` and `mellin`,
so it has a value for every `w`; for `Im w ≤ 0` this asserts no convergence of the series or of
the integral. -/
noncomputable def binaryThetaΛ₀ (w s : ℂ) : ℂ :=
  mellin ((Ioi 1).indicator (fun x => binaryTheta w x - 1) +
    (Ioo 0 1).indicator (fun x => binaryTheta w x - ((1 : ℂ) * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) • 1)) s

-- For `Im w > 0`, `binaryThetaΛ₀ w` is the `Λ₀` of `binaryThetaFEPair w`.
theorem binaryThetaFEPair_Λ₀_eq {w : ℂ} (hw : 0 < w.im) (s : ℂ) :
    (binaryThetaFEPair w hw).Λ₀ s = binaryThetaΛ₀ w s := rfl

namespace BinaryThetaContinuous

-- The uniform bound for every `Re w`, by periodicity.
lemma exists_norm_binaryTheta_sub_one_le' {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z : ℂ, 0 < z.im → y₀ ≤ z.im → ∀ t : ℝ, 1 ≤ t →
      ‖binaryTheta z t - 1‖ ≤ (1 + 2 * z.im / κ) ^ 2 * Real.exp (-(κ / z.im) * (t - 1)) := by
  obtain ⟨κ, hκ, h⟩ := exists_norm_binaryTheta_sub_one_le hy₀
  refine ⟨κ, hκ, fun z hz hy t ht => ?_⟩
  set k : ℤ := round z.re
  have hθ : binaryTheta z t = binaryTheta (z - k) t := by
    have := BinaryThetaCompleted.binaryTheta_add_intCast (z - k) k t
    rw [sub_add_cancel] at this
    exact this
  have him : (z - k).im = z.im := by simp
  rw [hθ, ← him]
  exact h (z - k) (him ▸ hz) (him ▸ hy) (by simpa using abs_sub_round z.re) t ht

-- `w ↦ Θ_w(t)` is continuous on the upper half-plane, for `t > 0`.
lemma continuousAt_binaryTheta {w₀ : ℂ} (hw₀ : 0 < w₀.im) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun w => binaryTheta w t) w₀ := by
  set y₀ := w₀.im / 2
  have hy₀ : 0 < y₀ := by simp only [y₀]; linarith
  set Y := 2 * w₀.im
  set X := |w₀.re| + 1
  set S : Set ℂ := {w | |w.re| < X ∧ y₀ < w.im ∧ w.im < Y}
  have hSo : IsOpen S :=
    (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).and
      ((isOpen_lt continuous_const continuous_im).and (isOpen_lt continuous_im continuous_const))
  have hw₀S : w₀ ∈ S := ⟨show |w₀.re| < X by simp only [X]; linarith,
    show y₀ < w₀.im by simp only [y₀]; linarith, show w₀.im < Y by simp only [Y]; linarith⟩
  set ρ : ℝ := EisensteinSeries.r ⟨⟨X, y₀⟩, hy₀⟩
  have hρ : 0 < ρ := EisensteinSeries.r_pos _
  set c₀ : ℝ := ρ ^ 2 / (2 * Y)
  have hY : 0 < Y := by simp only [Y]; linarith
  have hc₀ : 0 < c₀ := by positivity
  have hcS : ∀ w (hw : w ∈ S), c₀ ≤ binaryQuadFormConst w (hy₀.trans hw.2.1) := by
    intro w hw
    have hr : ρ ≤ EisensteinSeries.r ⟨w, hy₀.trans hw.2.1⟩ :=
      EisensteinSeries.r_lower_bound_on_verticalStrip _ hy₀ ⟨hw.1.le, hw.2.1.le⟩
    simp only [c₀, binaryQuadFormConst]
    have h1 : ρ ^ 2 ≤ EisensteinSeries.r ⟨w, hy₀.trans hw.2.1⟩ ^ 2 := pow_le_pow_left₀ hρ.le hr 2
    have h2 : 2 * w.im ≤ 2 * Y := by linarith [hw.2.2]
    calc ρ ^ 2 / (2 * Y) ≤ EisensteinSeries.r ⟨w, hy₀.trans hw.2.1⟩ ^ 2 / (2 * Y) := by gcongr
      _ ≤ EisensteinSeries.r ⟨w, hy₀.trans hw.2.1⟩ ^ 2 / (2 * w.im) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith [hw.2.1]) h2
  set u : ℤ × ℤ → ℝ := fun p => Real.exp (-(π * t * c₀) * (p.1 : ℝ) ^ 2) *
    Real.exp (-(π * t * c₀) * (p.2 : ℝ) ^ 2)
  have hu : Summable u := by
    have ha : 0 < π * t * c₀ := by positivity
    exact (summable_exp_neg_mul_sq ha).mul_of_nonneg (summable_exp_neg_mul_sq ha)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hcont : ContinuousOn (fun w => binaryTheta w t) S := by
    refine continuousOn_tsum (fun p => ?_) hu (fun p w hw => ?_)
    · refine (Complex.continuous_ofReal.comp_continuousOn ?_)
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.mul continuousOn_const ?_)
      refine ContinuousOn.div (Complex.continuous_normSq.comp (by fun_prop)).continuousOn
        continuous_im.continuousOn fun w hw => (hy₀.trans hw.2.1).ne'
    · have hw' : 0 < w.im := hy₀.trans hw.2.1
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (exp_neg_binaryQuadForm_le hw' ht.le p).trans ?_
      have hc := hcS w hw
      have hπt : 0 ≤ π * t := by positivity
      have hm := mul_le_mul_of_nonneg_left hc hπt
      simp only [u]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (Real.exp_pos _).le <;> nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
  exact hcont.continuousAt (hSo.mem_nhds hw₀S)

-- The modified theta function on `0 < t < 1`, by the functional equation.
lemma fmod_eq_of_lt_one {w : ℂ} (hw : 0 < w.im) {t : ℝ} (ht : 0 < t) :
    binaryTheta w t - ((1 : ℂ) * ((t ^ (-(1 : ℝ)) : ℝ) : ℂ)) • 1 =
      ((t⁻¹ : ℝ) : ℂ) * (binaryTheta w t⁻¹ - 1) := by
  have hfe := binaryTheta_one_div w (inv_pos.2 ht) hw
  rw [one_div, inv_inv] at hfe
  rw [hfe, Real.rpow_neg_one, smul_eq_mul]
  ring

end BinaryThetaContinuous

open BinaryThetaContinuous in
/-- **Continuity of the completed Epstein zeta function in the form.** For fixed `s`, the entire
part `binaryThetaΛ₀ w s` of the completed Epstein zeta function of `|m + nw|²/Im w` is continuous
in `w` on the upper half-plane; there it equals `(binaryThetaFEPair w hw).Λ₀ s`
(`binaryThetaFEPair_Λ₀_eq`).

Source: dominated convergence for the theta integral of C. L. Siegel, *Lectures on advanced
analytic number theory*, Ch. 1, §5 (p. 41 ff.), with the uniform bound
`exists_norm_binaryTheta_sub_one_le`; recomputed. -/
theorem continuousOn_binaryThetaΛ₀ (s : ℂ) :
    ContinuousOn (fun w => binaryThetaΛ₀ w s) {w : ℂ | 0 < w.im} := by
  intro w₀ hw₀
  have hw₀ : 0 < w₀.im := hw₀
  refine ContinuousAt.continuousWithinAt ?_
  set y₀ := w₀.im / 2
  have hy₀ : 0 < y₀ := by simp only [y₀]; linarith
  set Y := 2 * w₀.im
  have hY : 0 < Y := by simp only [Y]; linarith
  obtain ⟨κ, hκ, hθ⟩ := exists_norm_binaryTheta_sub_one_le' hy₀
  set σ := s.re
  set B : ℝ := (1 + 2 * Y / κ) ^ 2
  set b : ℝ := κ / Y
  have hb : 0 < b := by positivity
  set N : Set ℂ := {w | y₀ < w.im ∧ w.im < Y}
  have hN : N ∈ 𝓝 w₀ :=
    ((isOpen_lt continuous_const continuous_im).and
      (isOpen_lt continuous_im continuous_const)).mem_nhds
      ⟨show y₀ < w₀.im by simp only [y₀]; linarith, show w₀.im < Y by simp only [Y]; linarith⟩
  -- the pointwise bound for `‖Θ_w(u) - 1‖`, `u ≥ 1`, `w ∈ N`
  have hθN : ∀ w ∈ N, ∀ u : ℝ, 1 ≤ u → ‖binaryTheta w u - 1‖ ≤ B * Real.exp (-b * (u - 1)) := by
    intro w hw u hu
    have hwi : 0 < w.im := hy₀.trans hw.1
    refine (hθ w hwi hw.1.le u hu).trans ?_
    have h1 : (1 + 2 * w.im / κ) ^ 2 ≤ B := by
      simp only [B]; gcongr; exact hw.2.le
    have h2 : Real.exp (-(κ / w.im) * (u - 1)) ≤ Real.exp (-b * (u - 1)) := by
      rw [Real.exp_le_exp]
      have : κ / Y ≤ κ / w.im := div_le_div_of_nonneg_left hκ.le hwi hw.2.le
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  -- the dominating function
  set g₁ : ℝ → ℝ := fun t => t ^ (σ - 1) * (B * Real.exp (-b * (t - 1)))
  set g₂ : ℝ → ℝ := fun u => u ^ ((1 - σ) - 1) * (B * Real.exp (-b * (u - 1)))
  set bound : ℝ → ℝ := fun t => (Ioi 1).indicator g₁ t +
    (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • (Ioi 1).indicator g₂ (t ^ (-1 : ℝ))
  have hgint : ∀ q : ℝ, IntegrableOn (fun t : ℝ => t ^ (q - 1) * (B * Real.exp (-b * (t - 1))))
      (Ioi 1) := by
    intro q
    set P := max q 1
    have hP : -1 < P - 1 := by linarith [le_max_right q 1]
    have h0 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hP one_pos hb).mono_set
      (Ioi_subset_Ioi zero_le_one)
    simp only [Real.rpow_one] at h0
    have h0' := h0.const_mul (B * Real.exp b)
    refine Integrable.mono' h0' ?_ ?_
    · exact (ContinuousOn.mul (fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl (by
        have : (1 : ℝ) < t := ht; linarith))).continuousWithinAt)
        (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have hB : 0 ≤ B := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-b * (t - 1)) = Real.exp b * Real.exp (-b * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      have hpow : t ^ (q - 1) ≤ t ^ (P - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [le_max_left q 1])
      calc t ^ (q - 1) * (B * (Real.exp b * Real.exp (-b * t)))
          ≤ t ^ (P - 1) * (B * (Real.exp b * Real.exp (-b * t))) := by gcongr
        _ = B * Real.exp b * (t ^ (P - 1) * Real.exp (-b * t)) := by ring
  have hbound : IntegrableOn bound (Ioi 0) := by
    refine IntegrableOn.add ?_ ?_
    · exact ((integrable_indicator_iff measurableSet_Ioi).2 (hgint σ)).integrableOn
    · exact (integrableOn_Ioi_comp_rpow_iff _ (by norm_num)).2
        ((integrable_indicator_iff measurableSet_Ioi).2 (hgint (1 - σ))).integrableOn
  -- the Mellin integrand
  set F : ℂ → ℝ → ℂ := fun w t => ((t : ℂ) ^ (s - 1)) •
    ((Ioi 1).indicator (fun x => binaryTheta w x - 1) +
      (Ioo 0 1).indicator (fun x => binaryTheta w x - ((1 : ℂ) * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) • 1)) t
  have hF : (fun w => binaryThetaΛ₀ w s) = fun w => ∫ t in Ioi 0, F w t := rfl
  rw [hF]
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound ?_
  · -- measurability
    filter_upwards [hN] with w hw
    have hwi : 0 < w.im := hy₀.trans hw.1
    have hc : ContinuousOn (fun x : ℝ => binaryTheta w x) (Ioi 0) := continuousOn_binaryTheta hwi
    have h1 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1)) (volume.restrict (Ioi 0)) :=
      ContinuousOn.aestronglyMeasurable (fun t ht => (Complex.continuousAt_ofReal_cpow_const
        _ _ (Or.inr (ne_of_gt ht))).continuousWithinAt) measurableSet_Ioi
    have h2 : AEStronglyMeasurable ((Ioi 1).indicator (fun x => binaryTheta w x - 1))
        (volume.restrict (Ioi 0)) :=
      ((hc.sub continuousOn_const).aestronglyMeasurable measurableSet_Ioi).indicator
        measurableSet_Ioi
    have h3 : AEStronglyMeasurable ((Ioo 0 1).indicator
        (fun x => binaryTheta w x - ((1 : ℂ) * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) • 1))
        (volume.restrict (Ioi 0)) := by
      have hc' : ContinuousOn (fun x : ℝ => binaryTheta w x -
          ((1 : ℂ) * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) • 1) (Ioi 0) :=
        hc.sub (ContinuousOn.smul (ContinuousOn.mul continuousOn_const
          (Complex.continuous_ofReal.comp_continuousOn (fun t ht => (Real.continuousAt_rpow_const
            _ _ (Or.inl (ne_of_gt ht))).continuousWithinAt))) continuousOn_const)
      exact (hc'.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioo
    have := h1.smul (h2.add h3)
    exact this
  · -- the bound
    filter_upwards [hN] with w hw
    have hwi : 0 < w.im := hy₀.trans hw.1
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    have hFt : F w t = ((t : ℂ) ^ (s - 1)) •
        ((Ioi 1).indicator (fun x => binaryTheta w x - 1) t +
          (Ioo 0 1).indicator (fun x => binaryTheta w x -
            ((1 : ℂ) * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) • 1) t) := rfl
    have hbt : bound t =
        (Ioi 1).indicator g₁ t + t ^ ((-1 : ℝ) - 1) * (Ioi 1).indicator g₂ (t⁻¹) := by
      simp only [bound, abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one]
    rw [hFt, hbt, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re]
    rcases lt_trichotomy t 1 with h1 | rfl | h1
    · have hti : 1 < t⁻¹ := one_lt_inv₀ ht0 |>.2 h1
      rw [indicator_of_notMem (show t ∉ Ioi 1 from not_lt.2 h1.le),
        indicator_of_mem (show t ∈ Ioo 0 1 from ⟨ht0, h1⟩),
        indicator_of_notMem (show t ∉ Ioi 1 from not_lt.2 h1.le),
        indicator_of_mem (show t⁻¹ ∈ Ioi 1 from hti), zero_add, zero_add,
        fmod_eq_of_lt_one hwi ht0, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.2 ht0).le]
      have hb' := hθN w hw t⁻¹ hti.le
      have e : t ^ (σ - 1) * t⁻¹ = t ^ ((-1 : ℝ) - 1) * t⁻¹ ^ (1 - σ - 1) := by
        rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, ← Real.rpow_neg_one t,
          ← Real.rpow_add ht0, ← Real.rpow_add ht0]
        congr 1; ring
      simp only [g₂]
      rw [← mul_assoc, e, mul_assoc]
      gcongr
    · simp
    · have hti : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      rw [indicator_of_mem (show t ∈ Ioi 1 from h1),
        indicator_of_notMem (show t ∉ Ioo 0 1 from fun h => absurd h.2 (not_lt.2 h1.le)),
        indicator_of_mem (show t ∈ Ioi 1 from h1),
        indicator_of_notMem (show t⁻¹ ∉ Ioi 1 from not_lt.2 hti.le), add_zero, mul_zero,
        add_zero]
      simp only [g₁]
      gcongr
      exact hθN w hw t h1.le
  · -- continuity in `w` for each `t`
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := ht
    have hc := continuousAt_binaryTheta hw₀ ht0
    change ContinuousAt (fun x => ((t : ℂ) ^ (s - 1)) •
      ((Ioi 1).indicator (fun y => binaryTheta x y - 1) t +
        (Ioo 0 1).indicator (fun y => binaryTheta x y -
          ((1 : ℂ) * ((y ^ (-(1 : ℝ)) : ℝ) : ℂ)) • 1) t)) w₀
    refine (continuousAt_const : ContinuousAt (fun _ : ℂ => (t : ℂ) ^ (s - 1)) w₀).smul ?_
    by_cases h1 : t ∈ Ioi 1
    · have h2 : t ∉ Ioo 0 1 := fun h => absurd h.2 (not_lt.2 (le_of_lt h1))
      simp only [indicator_of_mem h1, indicator_of_notMem h2, add_zero]
      exact hc.sub continuousAt_const
    · by_cases h2 : t ∈ Ioo 0 1
      · simp only [indicator_of_notMem h1, indicator_of_mem h2, zero_add]
        exact hc.sub continuousAt_const
      · simp only [indicator_of_notMem h1, indicator_of_notMem h2, add_zero]
        exact continuousAt_const

end MetaMathlibExt
