/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Potential on the normalized class for anonymous pricing

Jin, Lu, Qi, Tang and Xiao, *Tight Approximation Ratio of Anonymous Pricing*,
arXiv:1811.00763, Lemma 5. The constant part below the monopoly price uses the affine
revenue segment of Lemma 2.2, not bare regularity. The upper-segment statement uses the
CDF and revenue-quantile correspondence on the support, and includes the endpoint
of bounded support when the CDF there is left-continuous as in the paper.
-/

@[expose] public section

open Set

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-- The potential `log(1 + p (1 - F(p)) / F(p))` of a left CDF `F` at a price `p`, from Lemma 5 of
Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763. Lean's `x / 0 = 0` makes it `0` where `F(p) = 0`. -/
noncomputable def pricingPotential (F : ℝ → ℝ) (p : ℝ) : ℝ :=
  Real.log (1 + p * ((1 - F p) / F p))

/-- If `F(p) > 0`, the quantile `1 - F(p)` lies in `[q, 1]`, `r(1 - F(p)) = p (1 - F(p))`, and
`r(z) = (v q / (1 - q)) (1 - z)` on `[q, 1]`, then the potential at `p` is
`log(1 + v q / (1 - q))`. In Lemma 5 this is the constant part below the monopoly price, where
`q` is the monopoly quantile and the normalized curve is the affine segment of Lemma 2.2. -/
theorem pricingPotential_eq_of_affine_segment {F r : ℝ → ℝ} {v q p : ℝ}
    (hF : 0 < F p) (hqp : q ≤ 1 - F p)
    (hqr : r (1 - F p) = p * (1 - F p))
    (haff : ∀ z ∈ Icc q 1, r z = (v * q / (1 - q)) * (1 - z)) :
    pricingPotential F p = Real.log (1 + v * q / (1 - q)) := by
  have hr := haff (1 - F p) ⟨hqp, by linarith⟩
  rw [hqr, show 1 - (1 - F p) = F p by ring] at hr
  unfold pricingPotential
  rw [← mul_div_assoc, (div_eq_iff hF.ne').2 hr]

/-- Let `v > 0`, `S ⊆ [v, ∞)`, `q < 1`, `F` strictly increasing on `S`, and `r` nondecreasing on
`[0, q]`. If, at every `p ∈ S`, the quantile `1 - F(p)` lies in `[0, q]` and
`r(1 - F(p)) = p (1 - F(p))`, then the potential is strictly decreasing on `S`. In Lemma 5, `S`
is `[v, u]` or `[v, ∞)`. -/
theorem strictAntiOn_pricingPotential_of_monotone_segment {F r : ℝ → ℝ} {S : Set ℝ}
    {v q : ℝ} (hv : 0 < v) (hq : q < 1) (hS : S ⊆ Ici v)
    (hF : StrictMonoOn F S) (hquant : ∀ p ∈ S, 1 - F p ∈ Icc 0 q)
    (hqr : ∀ p ∈ S, r (1 - F p) = p * (1 - F p))
    (hr : MonotoneOn r (Icc 0 q)) : StrictAntiOn (pricingPotential F) S := by
  intro p hp s hs hps
  have hlt := hF hp hs hps
  have hzp := hquant p hp
  have hzs := hquant s hs
  have hFpos : 0 < F p := by linarith [hzp.2]
  have hFpos' : 0 < F s := hFpos.trans hlt
  have hrs := hr hzs hzp (by linarith)
  have hp' := hv.trans_le (hS hp)
  have hpos : 0 < r (1 - F p) := by rw [hqr p hp]; exact mul_pos hp' (by linarith [hzs.1])
  have hs0 : 0 ≤ r (1 - F s) := by
    rw [hqr s hs]
    exact mul_nonneg (hv.trans_le (hS hs)).le hzs.1
  have hdiv : r (1 - F s) / F s < r (1 - F p) / F p :=
    (div_le_div_of_nonneg_right hrs hFpos'.le).trans_lt
      (div_lt_div_of_pos_left hpos hFpos hlt)
  unfold pricingPotential
  rw [← mul_div_assoc, ← mul_div_assoc, ← hqr s hs, ← hqr p hp]
  have h1 : 1 + r (1 - F s) / F s ∈ Ioi (0 : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hs0 hFpos'.le)
  have h2 : 1 + r (1 - F p) / F p ∈ Ioi (0 : ℝ) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hpos.le hFpos.le)
  exact Real.strictMonoOn_log h1 h2 (by linarith)

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
