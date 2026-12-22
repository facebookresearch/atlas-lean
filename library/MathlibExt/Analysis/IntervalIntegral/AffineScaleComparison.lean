/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparing the two ends of a scale integral with affine log-density derivative -/

@[expose] public section

open Set

namespace intervalIntegral

/-- Suppose `g(t) = a (1-t) + b t` on `0 < t < 1`, with real `a,b` and arbitrary endpoint
values. Put `G(y) = exp (-∫₀ʸ g(t) dt)` and `F(z) = (∫₀ᶻ G)/(∫₀¹ G)`. For `0 < x ≤ 1/2`,
the lower terminal interval has more mass than the upper terminal interval of the same length,
`F(x) > 1 - F(1-x)`, if and only if `a + b > 0`.

Sources: Derived here by reflection in the midpoint. For the scale integral see Su, McAvoy,
Wang and Nowak, *Evolutionary dynamics with game transitions*, SI Appendix, Eqs. 47–50,
https://doi.org/10.1073/pnas.1908936116. -/
theorem one_sub_scaleRatio_lt_iff_of_affine {g : ℝ → ℝ} {a b x : ℝ}
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, g t = a * (1 - t) + b * t)
    (hx : 0 < x) (hx' : x ≤ 1 / 2) :
    let G := fun y : ℝ => Real.exp (-(∫ t in (0 : ℝ)..y, g t))
    let F := fun z : ℝ => (∫ y in (0 : ℝ)..z, G y) / ∫ y in (0 : ℝ)..1, G y
    1 - F (1 - x) < F x ↔ 0 < a + b := by
  intro G F
  let H := fun y : ℝ => a * y + (b - a) * y ^ 2 / 2
  let w := fun y : ℝ => Real.exp (-H y)
  have hw : Continuous w := by dsimp [w, H]; fun_prop
  have hw' : Continuous (fun y : ℝ => w (1 - y)) := hw.comp (continuous_const.sub continuous_id)
  have hG (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : G y = w y := by
    have hder (t : ℝ) : HasDerivAt H (a * (1 - t) + b * t) t := by
      dsimp [H]
      convert (((hasDerivAt_id' t).const_mul a).fun_add
        (((hasDerivAt_pow 2 t).const_mul (b - a)).div_const 2)) using 1
      ring
    have hi := integral_eq_sub_of_hasDerivAt (a := 0) (b := y) (fun t _ => hder t)
      ((by fun_prop : Continuous fun t : ℝ => a * (1 - t) + b * t).intervalIntegrable 0 y)
    have hcongr := integral_congr_Ioo_of_le (μ := MeasureTheory.volume) (f := g) hy.1
      (g := fun t => a * (1 - t) + b * t) (fun t ht => hg t ⟨ht.1, ht.2.trans_le hy.2⟩)
    change Real.exp (-(∫ t in (0 : ℝ)..y, g t)) = Real.exp (-H y)
    rw [hcongr, hi]
    simp [H]
  have hi (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (∫ t in (0 : ℝ)..y, G t) = ∫ t in (0 : ℝ)..y, w t := by
    apply integral_congr
    rw [uIcc_of_le hy.1]
    exact fun t ht => hG t ⟨ht.1, ht.2.trans hy.2⟩
  have hZ : 0 < ∫ t in (0 : ℝ)..1, w t :=
    integral_pos zero_lt_one hw.continuousOn (fun t _ => (Real.exp_pos _).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩
  have hadd := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hw.intervalIntegrable 0 (1 - x)) (hw.intervalIntegrable (1 - x) 1)
  have href : (∫ t in (0 : ℝ)..x, w (1 - t)) = ∫ t in 1 - x..1, w t := by
    simpa only [sub_zero] using (integral_comp_sub_left (a := (0 : ℝ)) (b := x) w 1)
  have htail : 1 - (∫ t in (0 : ℝ)..1 - x, w t) / (∫ t in (0 : ℝ)..1, w t) =
      (∫ t in (1 - x)..1, w t) / (∫ t in (0 : ℝ)..1, w t) := by
    apply (eq_div_iff hZ.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hZ.ne']
    linarith only [hadd]
  dsimp only [F]
  rw [hi 1 ⟨zero_le_one, le_rfl⟩, hi x ⟨hx.le, by linarith⟩,
    hi (1 - x) ⟨by linarith, by linarith⟩, htail, div_lt_div_iff_of_pos_right hZ, ← href]
  have hsym (t : ℝ) : H (1 - t) - H t = (1 - 2 * t) * ((a + b) / 2) := by dsimp [H]; ring
  constructor
  · contrapose!
    intro h
    apply integral_mono_on hx.le (hw.intervalIntegrable _ _) (hw'.intervalIntegrable _ _)
    intro t ht
    apply Real.exp_le_exp.mpr
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - 2 * t by linarith [ht.2])
      (show (a + b) / 2 ≤ 0 by linarith)
    linarith [hsym t]
  · intro h
    apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt hx hw'.continuousOn
      hw.continuousOn
    · intro t ht
      apply Real.exp_le_exp.mpr
      have := mul_nonneg (show 0 ≤ 1 - 2 * t by linarith [ht.2]) (half_pos h).le
      linarith [hsym t]
    · refine ⟨0, ⟨le_rfl, hx.le⟩, Real.exp_lt_exp.mpr ?_⟩
      norm_num [H]
      linarith only [h]

end intervalIntegral
