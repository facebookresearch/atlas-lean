/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass

import MathlibExt.Analysis.SpecialFunctions.ConfluentHypergeometric
import MathlibExt.Probability.Distributions.NegativeBinomialSplitting

/-!
# The hypergeometric clone size law

At size zero, evaluate the clone generating function at zero. At size `k = j + 1`,
expand the factor `(1 - βw)^{-γ}` in the integral for `limitMass` using the negative
binomial law. Integrating each term gives a beta integral with parameters `k + m`
and `γ + 1`, hence the coefficients of `₂F₁(k, γ; 1 + γ + k; β)`.
-/

@[expose] public section

open Real Filter Topology MeasureTheory Set
open Domains.Biology.CancerGenomics.UniversalCloneSize
open Domains.Biology.CancerGenomics.UniversalCloneSizeTendstoRpowMulLimitMass
open MetaMathlibExt.GeneralizedHypergeometric ProbabilityTheory

namespace WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted

-- The beta moment at degree `j + m`, with the factor independent of `m` separated out.
private lemma cloneBetaMoment {γ : ℝ} (hγ : 0 < γ) (j m : ℕ) :
    (∫ w in (0 : ℝ)..1, w ^ (j + m) * (1 - w) ^ γ) =
      Gamma (↑(j + 1 : ℕ)) / (ascPochhammer ℝ (j + 1)).eval (γ + 1) *
        ((ascPochhammer ℝ m).eval (↑(j + 1 : ℕ)) /
          (ascPochhammer ℝ m).eval (1 + γ + ↑(j + 1 : ℕ))) := by
  -- Kummer's integral at zero is the real beta integral.
  have h := integral_exp_mul_rpow_mul_one_sub_rpow
    (a := (↑(j + 1 : ℕ) : ℝ) + m) (c := γ + 1) (by positivity) (by positivity) 0
  rw [show (↑(j + 1 : ℕ) : ℝ) + m - 1 = ↑(j + m : ℕ) by push_cast; ring,
    add_sub_cancel_right, confluentHypergeometric_zero] at h
  simp only [zero_mul, exp_zero, one_mul, mul_one, Real.rpow_natCast] at h
  rw [h, show (↑(j + 1 : ℕ) : ℝ) + m + (γ + 1) = γ + 1 + ↑(j + 1 : ℕ) + m by ring,
    Gamma_add_nat_eq (a := ↑(j + 1 : ℕ)) m (by intros; positivity),
    Gamma_add_nat_eq (a := γ + 1 + ↑(j + 1 : ℕ)) m (by intros; positivity),
    Gamma_add_nat_eq (a := γ + 1) (j + 1) (by intros; positivity), add_comm 1 γ]
  have hG := (Gamma_pos_of_pos (show 0 < γ + 1 by positivity)).ne'
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

private lemma limitMass_eq_hypergeometric {β δ : ℝ} (hδ : 0 < δ) (hβ0 : 0 ≤ β)
    (hβ : β < 1) (j : ℕ) :
    limitMass β δ (j + 1) =
      Gamma (↑(j + 1 : ℕ)) / (ascPochhammer ℝ (j + 1)).eval (δ / (1 - β) + 1) *
        ordinaryHypergeometric (↑(j + 1 : ℕ) : ℝ) (δ / (1 - β))
          (1 + δ / (1 - β) + ↑(j + 1 : ℕ)) β := by
  set γ := δ / (1 - β)
  have hγ := show 0 < γ from div_pos hδ (sub_pos.mpr hβ)
  let c (m : ℕ) := (ascPochhammer ℝ m).eval γ / m.factorial * β ^ m
  have hs (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
      HasSum (fun m => c m * w ^ m) ((1 - β * w) ^ (-γ)) := by
    have hp := sub_pos.mpr hβ
    have hd := sub_pos.mpr ((mul_le_of_le_one_right hβ0 hw.2).trans_lt hβ)
    have h := (hasSum_negBinomialPMF_mul_pow (r := γ) hp (sub_le_self 1 hβ0)
      (show |w| ≤ 1 by rw [abs_of_nonneg hw.1]; exact hw.2)).div_const ((1 - β) ^ γ)
    rw [sub_sub_cancel, Real.div_rpow hp.le hd.le, div_right_comm,
      div_self (rpow_pos_of_pos hp γ).ne', one_div, ← Real.rpow_neg hd.le] at h
    refine h.congr_fun fun m => ?_
    simp only [negBinomialPMF, sub_sub_cancel, c]
    have := (rpow_pos_of_pos hp γ).ne'
    field_simp
  have hc : Summable c := by simpa using (hs 1 (right_mem_Icc.mpr zero_le_one)).summable
  -- Every weight `w^(j+m) (1-w)^γ` is between zero and one, so `c` dominates.
  have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1)
    (F := fun m w => c m * (w ^ (j + m) * (1 - w) ^ γ)) (f := wInt β δ j)
    (fun m _ => c m)
    (fun m => by apply Measurable.aestronglyMeasurable; fun_prop)
    (fun m => Eventually.of_forall fun w hw => by
      rw [uIoc_of_le zero_le_one] at hw
      have hc0 : 0 ≤ c m := mul_nonneg
        (div_nonneg (ascPochhammer_pos m γ hγ).le (by positivity)) (pow_nonneg hβ0 m)
      have hw0 := sub_nonneg.mpr hw.2
      rw [Real.norm_of_nonneg (mul_nonneg hc0
        (mul_nonneg (pow_nonneg hw.1.le _) (Real.rpow_nonneg hw0 _)))]
      refine mul_le_of_le_one_right hc0 ?_
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hw0 _)
        (pow_le_one₀ hw.1.le hw.2)).trans (Real.rpow_le_one hw0 (sub_le_self _ hw.1.le) hγ.le))
    (Eventually.of_forall fun _ _ => hc) intervalIntegrable_const
    (Eventually.of_forall fun w hw => by
      rw [uIoc_of_le zero_le_one] at hw
      have h := (hs w ⟨hw.1.le, hw.2⟩).mul_left (w ^ j * (1 - w) ^ γ)
      rw [mul_assoc] at h
      refine h.congr_fun fun m => ?_
      rw [pow_add]
      ring)
  rw [limitMass_eq_wInt β δ hβ, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← hi.tsum_eq,
    ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [intervalIntegral.integral_const_mul, cloneBetaMoment hγ, smul_eq_mul]
  simp only [c, div_eq_mul_inv]
  ring

/-- **Hypergeometric limit law for exponential-type growth.** Let `n` be a general growth
function with growth exponent `δ = lim_{t → ∞} log n_t / t > 0`, let the death rate satisfy
`0 ≤ β < 1`, and write `γ = δ / (1 - β)`. Then, as `t → ∞`,
`P(Y_t = 0) → 1 - (1 - β) ₂F₁(1, γ; 1 + γ; β)` and, for every `k ≥ 1`,
`P(Y_t = k) → δ Γ(k) / (γ + 1)_k · ₂F₁(k, γ; 1 + γ + k; β)`, where `(x)_k` is the rising
factorial and `P(Y_t = k) = clonePmf n β t k`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Corollary 1. -/
theorem tendsto_clonePmf_hypergeometric {n : ℝ → ℝ} {β δ : ℝ}
    (hn : IsGrowthFunction n) (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ))
    (hδ0 : 0 < δ) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun t => clonePmf n β t 0) atTop
        (𝓝 (1 - (1 - β) * ordinaryHypergeometric (1 : ℝ) (δ / (1 - β)) (1 + δ / (1 - β)) β)) ∧
      ∀ k : ℕ, 1 ≤ k → Tendsto (fun t => clonePmf n β t k) atTop
        (𝓝 (δ * Gamma k / (ascPochhammer ℝ k).eval (δ / (1 - β) + 1) *
          ordinaryHypergeometric (k : ℝ) (δ / (1 - β)) (1 + δ / (1 - β) + k) β)) := by
  constructor
  · have hs : |(0 : ℝ)| < 1 := by simp
    have hξ : xi β 0 = β := by simp [xi]
    have h := (tendsto_cloneGF_of_pos hn hδ hδ0 hβ hs).2 (by rwa [hξ, abs_of_nonneg hβ0])
    rw [hξ] at h
    convert (h.add_const β).congr' _ using 2
    · ring
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [sub_add_cancel, ← (hasSum_clonePmf_mul_pow hn hβ0 hβ ht hs).tsum_eq,
        tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
      simp
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := tendsto_clonePmf_of_pos hn hδ hδ0 hβ0 hβ hk
    rwa [limitMass_eq_hypergeometric hδ0 hβ0 hβ, ← mul_assoc, ← mul_div_assoc] at h

end WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted
