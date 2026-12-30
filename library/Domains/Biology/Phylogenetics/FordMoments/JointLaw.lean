/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordMoments.Moments
import Domains.Biology.Phylogenetics.FordAlphaCherryPitchforkFordAlphaCovSign
import Domains.Biology.Phylogenetics.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint distribution, moments and sign of correlation in the Ford model

At `α = 1/2` the limiting covariance per leaf vanishes. The constant term in the covariance,
rather than its slope, determines the eventual sign in this case.
-/

public section

namespace Domains.Biology.Phylogenetics.FordMoments

open Filter Asymptotics FordAlphaModel
open Domains.Biology.FordAlphaCherryPitchforkFordAlphaCovSign
open Domains.Biology.FordAlphaCherryPitchforkFordAlphaPitchforkVarianceStrictAnti
open scoped Topology

private theorem affine_pos {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n ↦ f n - (a * n + b)) atTop (𝓝 0)) : ∀ᶠ n in atTop, 0 < f n := by
  have hlin : Tendsto (fun n : ℕ ↦ a * n) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_natCast_atTop_atTop
  filter_upwards [hlin.eventually (eventually_gt_atTop (1 - b)),
    h.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)] with n hn he
  linarith

/-- For `0 ≤ α < 1`, both variances are eventually positive. The sign of the correlation
is eventually negative up to and including `α = 1/2`, and positive above `1/2`. -/
theorem correlation_sign {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∀ᶠ n in atTop, 0 < pitchVar α n ∧ 0 < cherryVar α n ∧
      (α ≤ 1 / 2 → countCorr α n < 0) ∧ (1 / 2 < α → 0 < countCorr α n) := by
  have h := hα.2
  have hs : 0 < fordSigSq α := by
    have hk : 0 < 3 - 2 * α := by linarith
    have hl : 0 < 5 - 4 * α := by linarith
    have hq : 0 < 2 - α := by linarith
    unfold fordSigSq
    exact mul_pos (div_pos (sub_pos.mpr h) (mul_pos (pow_pos hk _) hl)) hq
  have hm : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, h.le⟩
  have ht : 0 < fordTauSq α := by
    obtain ⟨anti, _, hz⟩ := ford_alpha_pitchfork_variance_strictAnti
    exact hz ▸ anti hm (Set.right_mem_Icc.mpr zero_le_one) h
  have hdec : Tendsto (decay α) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (1 - α))).comp tendsto_natCast_atTop_atTop
  obtain ⟨_, _, vc, co, va⟩ := moment_bounds hm
  have cpos : ∀ᶠ n in atTop, 0 < cherryVar α n := by
    apply affine_pos (b := -(fordSigSq α * α)) hs
    simpa only [← sub_eq_add_neg, mul_sub] using vc.trans_tendsto hdec
  have apos := affine_pos ht (va.trans_tendsto hdec)
  have cov := co.trans_tendsto hdec
  obtain ⟨neg, zero, pos, _⟩ := ford_alpha_cov_sign
  have sign : ∀ᶠ n in atTop, (α ≤ 1 / 2 → countCov α n < 0) ∧
      (1 / 2 < α → 0 < countCov α n) := by
    rcases lt_trichotomy α (1 / 2) with hlt | heq | hgt
    · have hn := neg α hα.1 hlt
      have hlin : Tendsto (fun n : ℕ ↦ -fordRho α * n) atTop atTop :=
        Tendsto.const_mul_atTop (neg_pos.mpr hn) tendsto_natCast_atTop_atTop
      filter_upwards [hlin.eventually (eventually_gt_atTop (1 - α * fordSigSq α)),
        cov.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hl he
      exact ⟨fun _ ↦ by linarith, fun h' ↦ (hlt.not_ge h'.le).elim⟩
    · have hr : fordRho α = 0 := heq.symm ▸ zero
      have hb : 0 < α * fordSigSq α := mul_pos (by linarith) hs
      filter_upwards [cov.eventually_lt_const hb] with n he
      rw [hr, zero_mul] at he
      exact ⟨fun _ ↦ by linarith, fun h' ↦ (h'.ne heq.symm).elim⟩
    · have hp := pos α hgt h
      have hn : ∀ᶠ n in atTop, 0 < countCov α n := by
        apply affine_pos (b := -(α * fordSigSq α)) hp
        simpa only [sub_eq_add_neg] using cov
      filter_upwards [hn] with n he using ⟨fun h' ↦ (hgt.not_ge h').elim, fun _ ↦ he⟩
  filter_upwards [apos, cpos, sign] with n ha hc hc'
  have hd := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hc)
  exact ⟨ha, hc, fun hle ↦ div_neg_of_neg_of_pos (hc'.1 hle) hd,
    fun hgt ↦ div_pos (hc'.2 hgt) hd⟩

/-- **Joint law of pitchforks and cherries under Ford growth.** Start at the two-leaf
cherry and insert one leaf at a time with weight `1 - α` on pendant edges and `α` on
other edges, including the stem. For `0 ≤ α ≤ 1`, the joint probabilities satisfy the
four-term recursion. The cherry mean has an exact finite product correction. The errors
in both means, both variances and their covariance after subtracting the displayed affine
terms are `O(n^(-2(1-α)))`. At every `α < 1` the two variances are eventually positive,
and the correlation is eventually negative for `α ≤ 1/2` and positive for `α > 1/2`.

Source: Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and
pitchforks for the Ford model", Theoretical Population Biology 149 (2023), 27–38,
<https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850:
Theorem 4.1, Proposition 4.2, Corollary 4.4, Theorems 4.5–4.6 and Corollary 4.7
(Section 4) (not read; unverified). -/
theorem joint_distribution_and_moments (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ n : ℕ, 3 ≤ n → ∀ a c : ℕ, 3 * a ≤ n → 1 ≤ c → 2 * c ≤ n →
      joint α (n + 1) a c =
        (2 * a + α * (n - (a : ℝ) - c - 1)) / (n - α) * joint α n a c +
        (1 - α) * (a + 1 : ℝ) / (n - α) * joint α n (a + 1) (c - 1) +
        (2 - α) * (c - (a : ℝ) + 1) / (n - α) * joint α n (a - 1) c +
        (1 - α) * (n - (a : ℝ) - 2 * c + 2) / (n - α) * joint α n a (c - 1)) ∧
    (∀ n : ℕ, 3 ≤ n → cherryMean α n = fordMu α * n + offset α + cherryCorrection α n) ∧
    (cherryCorrection α =O[atTop] decay α) ∧
    ((fun n ↦ pitchMean α n - (fordNu α * n + offset α)) =O[atTop] decay α) ∧
    ((fun n ↦ cherryVar α n - fordSigSq α * (n - α)) =O[atTop] decay α) ∧
    ((fun n ↦ countCov α n - (fordRho α * n - α * fordSigSq α)) =O[atTop] decay α) ∧
    ((fun n ↦ pitchVar α n - (fordTauSq α * n + pitchOffset α)) =O[atTop] decay α) ∧
    (α < 1 → ∀ᶠ n in atTop, 0 < pitchVar α n ∧ 0 < cherryVar α n ∧
      (α ≤ 1 / 2 → countCorr α n < 0) ∧ (1 / 2 < α → 0 < countCorr α n)) := by
  obtain ⟨hx, hy, hcc, hac, haa⟩ := moment_bounds hα
  refine ⟨?_, fun _ hn ↦ cherry_mean_eq hα hn, hx, hy, hcc, hac, haa,
    fun h ↦ correlation_sign ⟨hα.1, h⟩⟩
  intro n hn a c _ _ _
  exact joint_step hα (n := n) (by omega) a c

end Domains.Biology.Phylogenetics.FordMoments
