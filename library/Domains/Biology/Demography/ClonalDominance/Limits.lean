/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.ClonalDominance.Shares
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Discounted growth, tail control, and comparison of two clone rates -/

open Filter
open scoped Topology ENNReal

@[expose] public section

namespace Domains.Biology.Demography.ClonalDominance

/-- An age-based exponential limit, after a finite delay `s`, acquires a factor `exp(-a*s)`.

Source: Hyrien and Yanev, [PMC11161549, proof of Proposition 3, first paragraph](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This is the calendar-time shift derived from the exponential product identity. -/
theorem tendsto_delayed_count (Z : ℝ → ℕ) (a s c : ℝ)
    (h : Tendsto (fun t => Real.exp (-(a * t)) * (Z t : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun t => Real.exp (-(a * t)) * (Z (t - s) : ℝ)) atTop
      (𝓝 (c * Real.exp (-(a * s)))) := by
  have hs : Tendsto (fun t : ℝ => t - s) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun r => ⟨r + s, fun t ht => ?_⟩
    linarith
  refine ((h.comp hs).mul_const (Real.exp (-(a * s)))).congr' ?_
  filter_upwards with t
  change Real.exp (-(a * (t - s))) * (Z (t - s) : ℝ) * Real.exp (-(a * s)) = _
  rw [mul_right_comm, ← Real.exp_add]
  congr 2
  ring

/-- An eventually summable majorant of the discounted clone census permits the interchange
of the founder sum and the time limit. Summability of the *limiting* weights alone does
not supply the majorant, or justify this interchange.

Source: Hyrien and Yanev, [PMC11161549, proof of Proposition 3, step for the scaled total](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This sufficient tail condition and its limit theorem are derived here by dominated convergence. -/
theorem tendsto_total_of_dominated (C : Repertoire) (a : ℝ) (w B : ℕ → ℝ)
    (hB : Summable B)
    (hdom : ∀ᶠ t : ℝ in atTop, ∀ k, |Real.exp (-(a * t)) * (count C t k : ℝ)| ≤ B k)
    (hw : ∀ k, Tendsto (fun t => Real.exp (-(a * t)) * (count C t k : ℝ)) atTop (𝓝 (w k))) :
    Tendsto (fun t => Real.exp (-(a * t)) * (total C t : ℝ)) atTop (𝓝 (∑' k, w k)) := by
  have hd := tendsto_tsum_of_dominated_convergence hB hw
    (hdom.mono fun t ht k => by simpa only [Real.norm_eq_abs] using ht k)
  refine hd.congr' (Eventually.of_forall fun t => ?_)
  change (∑' k, Real.exp (-(a * t)) * (count C t k : ℝ)) = _
  rw [tsum_eq_sum (s := Finset.range (C.arrivals t))]
  · rw [← Finset.mul_sum]
    congr 1
    simp [total]
  · intro k hk
    have hn : ¬ k < C.arrivals t := fun h => hk (Finset.mem_range.mpr h)
    simp [count, hn]

/-- A positive total-population limit turns the coordinate limits into limiting clone shares.
The common scaling factor cancels, even at observations after arrival with totalized division.

Source: Hyrien and Yanev, [PMC11161549, Proposition 3, first limit](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The ratio argument is derived separately from the total-population limit. -/
theorem tendsto_share_of_total (C : Repertoire) (a d w : ℝ) (hd : 0 < d) (i : ℕ)
    (htotal : Tendsto (fun t => Real.exp (-(a * t)) * (total C t : ℝ)) atTop (𝓝 d))
    (hclone : Tendsto (fun t => Real.exp (-(a * t)) * (count C t i : ℝ)) atTop (𝓝 w)) :
    Tendsto (fun t => share C t i) atTop (𝓝 (w / d)) := by
  refine (hclone.div htotal hd.ne').congr' (Eventually.of_forall fun t => ?_)
  exact mul_div_mul_left _ _ (Real.exp_pos (-(a * t))).ne'

/-- If a comparison clone has a positive normalized limit at a strictly larger rate,
its calendar abundance is eventually positive and the smaller-rate clone's share and
ratio to the comparison clone's share vanish. No stochastic record theorem is used here.

Source: Hyrien and Yanev, [PMC11161549, §5.3 and final display in the proof of Proposition 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The exponential comparison is proved here with explicit denominator positivity. -/
theorem tendsto_zero_of_larger_growth (C : Repertoire) (i j : ℕ) {a b v w : ℝ}
    (hab : a < b) (hw : 0 < w)
    (hi : Tendsto (fun t => Real.exp (-(a * t)) * (count C t i : ℝ)) atTop (𝓝 v))
    (hj : Tendsto (fun t => Real.exp (-(b * t)) * (count C t j : ℝ)) atTop (𝓝 w)) :
    (∀ᶠ t in atTop, 0 < count C t j) ∧
      Tendsto (fun t => share C t i) atTop (𝓝 0) ∧
      Tendsto (fun t => share C t i / share C t j) atTop (𝓝 0) := by
  have hpos : ∀ᶠ t in atTop, 0 < count C t j := by
    filter_upwards [hj.eventually (eventually_gt_nhds hw)] with t ht
    exact_mod_cast (pos_of_mul_pos_right ht (Real.exp_pos _).le)
  have hl : Tendsto (fun t : ℝ => (a - b) * t) atTop atBot :=
    Filter.Tendsto.neg_mul_atTop (sub_neg.mpr hab) tendsto_const_nhds tendsto_id
  have hl0 := Real.tendsto_exp_atBot.comp hl
  have hlim := (hi.div hj hw.ne').mul hl0
  rw [mul_zero] at hlim
  have hratio : Tendsto (fun t => (count C t i : ℝ) / (count C t j : ℝ)) atTop (𝓝 0) := by
    refine hlim.congr' (Eventually.of_forall fun t => ?_)
    have he : Real.exp (-(a * t)) * Real.exp ((a - b) * t) = Real.exp (-(b * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    change (Real.exp (-(a * t)) * (count C t i : ℝ) /
      (Real.exp (-(b * t)) * (count C t j : ℝ))) * Real.exp ((a - b) * t) = _
    rw [div_mul_eq_mul_div, mul_right_comm, he, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  refine ⟨hpos, ?_, hratio.congr' (hpos.mono fun t ht => (share_ratio C t i j ht).symm)⟩
  exact squeeze_zero' (Eventually.of_forall fun t => by unfold share; positivity)
    (hpos.mono fun t ht => share_le_count_ratio C t i j ht) hratio

end Domains.Biology.Demography.ClonalDominance
