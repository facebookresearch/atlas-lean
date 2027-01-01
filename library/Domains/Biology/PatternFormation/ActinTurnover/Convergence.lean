/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.ActinTurnover.Mergers
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric convergence of contrasts under turnover

Normalize the error for `k` sampled labels by `2^k`. Each of the `k(k-1)` ordered
mergers then contributes at most half the previous bound. No moment or symmetry condition
on the initial configuration is needed.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology

namespace Domains.Biology.PatternFormation.ActinTurnover

noncomputable section

variable {N : ℕ} (η : ProbabilityMeasure ℝ) {ι : Type*} [DecidableEq ι]
  {s : Finset ι} (a : ι → ℝ) {e : ι → Fin N}

omit [DecidableEq ι] in
private theorem card_le_population (he : Set.InjOn e s) : s.card ≤ N := by
  rw [← card_image_of_injOn he]
  simpa using card_le_univ (s.image e)

private theorem balance (he : Set.InjOn e s) (hk : 2 ≤ s.card) :
    (N : ℂ) * (N - 1 : ℂ) * mergedTransform N η s a =
      (N - (s.card : ℂ)) * (N - 1 : ℂ) * mergedTransform N η s a +
        ∑ i ∈ s, multiplier N η (a i) *
          ((∑ _ ∈ (s.image e)ᶜ, mergedTransform N η s a) +
            ∑ j ∈ s.erase i, mergedTransform N η (s.erase i) (merge a i j)) := by
  have hs := card_le_population he
  have h := (eq_div_iff (denominator_ne_zero N η a hs hk)).mp (mergedTransform_eq N η a hk)
  simp only [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, card_image_of_injOn he,
    Nat.cast_sub hs, mul_add, sum_add_distrib]
  rw [← h, ← sum_mul]
  unfold denominator
  ring

private theorem step_error (hN : 2 ≤ N) (q : ProbabilityMeasure (Fin N → ℝ))
    (he : Set.InjOn e s) (hk : 2 ≤ s.card) :
    (N : ℂ) * (N - 1 : ℂ) * (transform (step hN η q) s a e - mergedTransform N η s a) =
      (N - (s.card : ℂ)) * (N - 1 : ℂ) * (transform q s a e - mergedTransform N η s a) +
        ∑ i ∈ s, multiplier N η (a i) *
          ((∑ p ∈ (s.image e)ᶜ, (transform q s a (Function.update e i p) -
            mergedTransform N η s a)) +
            ∑ j ∈ s.erase i, (transform q (s.erase i) (merge a i j) e -
              mergedTransform N η (s.erase i) (merge a i j))) := by
  rw [mul_sub, step_transform a η q hN he, balance η a he hk, add_sub_add_comm,
    ← mul_sub, ← sum_sub_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [multiplier, ← mul_sub, add_sub_add_comm, sum_sub_distrib, sum_sub_distrib]

private theorem norm_count {k : ℕ} (h : k ≤ N) : ‖(N : ℂ) - k‖ = (N : ℝ) - k := by
  rw [← Nat.cast_sub h, Complex.norm_natCast, Nat.cast_sub h]

private theorem step_bound (hN : 2 ≤ N) (q : ProbabilityMeasure (Fin N → ℝ))
    (he : Set.InjOn e s) (hk : 2 ≤ s.card) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ l, Set.InjOn l s → ‖transform q s a l - mergedTransform N η s a‖ ≤ B)
    (hd : ∀ i ∈ s, ∀ j ∈ s.erase i, ‖transform q (s.erase i) (merge a i j) e -
      mergedTransform N η (s.erase i) (merge a i j)‖ ≤ B / 2) :
    (N : ℝ) * (N - 1 : ℝ) * ‖transform (step hN η q) s a e - mergedTransform N η s a‖ ≤
      ((N : ℝ) * (N - 1 : ℝ) - 1) * B := by
  have h₁ : 2 ≤ (s.card : ℝ) := by exact_mod_cast hk
  have hs := card_le_population he
  have h₂ : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h₃ : ‖(N : ℂ) - 1‖ = (N : ℝ) - 1 := by
    simpa using norm_count (show 1 ≤ N by omega)
  conv_lhs =>
    rw [← h₃, ← Complex.norm_natCast N, ← norm_mul, ← norm_mul, step_error η a hN q he hk]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_count hs, h₃]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hm e he)
    (mul_nonneg (by linarith) (by linarith)))
    (norm_sum_le_of_le s (n := fun _ => (N - (s.card : ℝ)) * B +
      (s.card - 1 : ℝ) * (B / 2)) ?_)) ?_
  · intro i hi
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_multiplier_le N η _)).trans
      ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · simpa only [sum_const, nsmul_eq_mul, card_compl, card_image_of_injOn he,
        Fintype.card_fin, Nat.cast_sub hs] using
        norm_sum_le_of_le (s.image e)ᶜ (fun p hp => hm _ (injOn_update he i hp))
    · simpa only [sum_const, nsmul_eq_mul, cast_card_erase_of_mem hi] using
        norm_sum_le_of_le (s.erase i) (hd i hi)
  · rw [sum_const, nsmul_eq_mul]
    have h : 2 ≤ (s.card : ℝ) * (s.card - 1 : ℝ) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h hB]

/-- For `N ≥ 2`, a contrast on `k` distinct labels whose coefficients sum to zero has
expected phase within `2^k (1 − 1/(N(N−1)))^t` of the merger recursion after `t` steps,
from every initial configuration law and for any offset distribution. -/
theorem transform_error_le (hN : 2 ≤ N) (q : ProbabilityMeasure (Fin N → ℝ))
    (he : Set.InjOn e s) (ha : ∑ i ∈ s, a i = 0) (t : ℕ) :
    ‖transform (law hN η q t) s a e - mergedTransform N η s a‖ ≤
      2 ^ s.card * (1 - 1 / ((N : ℝ) * (N - 1 : ℝ))) ^ t := by
  have h₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 < (N : ℝ) * (N - 1 : ℝ) := by nlinarith
  have hr : 0 ≤ 1 - 1 / ((N : ℝ) * (N - 1 : ℝ)) := by
    exact sub_nonneg.mpr (div_le_self (by norm_num) hD.le)
  induction t generalizing s a e with
  | zero =>
    rw [pow_zero, mul_one]
    by_cases hs : s.card = 0
    · rw [mergedTransform_small N η a (by omega : s.card ≤ 1)]
      simp [card_eq_zero.mp hs, transform, phase, contrast]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_transform_le _ _ _ _)
      (norm_mergedTransform_le N η s a (card_le_population he))).trans ?_)
    simpa only [pow_one, one_add_one_eq_two] using
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ s.card by omega))
  | succ t ih =>
    by_cases hk : s.card ≤ 1
    · have hz : ∀ i ∈ s, a i = 0 := by
        intro i hi
        rw [← ha, sum_eq_single_of_mem i hi]
        exact fun j hj hne => (hne (card_le_one.mp hk _ hj _ hi)).elim
      have hp (x : Fin N → ℝ) : phase s a e x = 1 := by
        have h : ∑ i ∈ s, a i * x (e i) = 0 := sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
        simp [phase, contrast, h]
      rw [mergedTransform_small N η a hk, transform]
      simp_rw [hp]
      simp only [integral_const, probReal_univ, one_smul, sub_self, norm_zero]
      positivity
    rw [law, Function.iterate_succ_apply']
    apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) * (N - 1 : ℝ) by linarith)
    refine le_trans (step_bound η a hN (law hN η q t) he (by omega) (by positivity)
      (fun l hl => ih a hl ha) ?_) ?_
    · intro i hi j hj
      have h := ih (merge a i j) (he.mono (erase_subset i s)) (by rw [sum_merge a hi hj, ha])
      rw [card_erase_of_mem hi] at h
      convert h using 1
      have hpow : (2 : ℝ) ^ s.card = 2 ^ (s.card - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s.card)]
      rw [hpow]
      ring
    · let d := (N : ℝ) * (N - 1 : ℝ)
      have hd : d ≠ 0 := by unfold d; linarith
      have h : d * (1 - 1 / d) = d - 1 := by rw [mul_sub, mul_one, mul_one_div_cancel hd]
      change (d - 1) * _ ≤ d * (2 ^ s.card * (1 - 1 / d) ^ (t + 1))
      rw [pow_succ, ← mul_assoc (2 ^ s.card : ℝ), mul_left_comm d, h, mul_comm (d - 1)]

/-- For a fixed sample of distinct labels, convergence to the merger transform is
uniform over all zero-sum coefficient vectors, independently of the initial law. -/
theorem tendstoUniformly_transform (hN : 2 ≤ N) (q : ProbabilityMeasure (Fin N → ℝ))
    (he : Set.InjOn e s) {α : Type*} (w : α → ι → ℝ) (hw : ∀ u, ∑ i ∈ s, w u i = 0) :
    TendstoUniformly (fun t u => transform (law hN η q t) s (w u) e)
      (fun u => mergedTransform N η s (w u)) atTop := by
  have h₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 1 < (N : ℝ) * (N - 1 : ℝ) := by nlinarith
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr (div_le_self (by norm_num : (0 : ℝ) ≤ 1) hD.le))
    (sub_lt_self _ (one_div_pos.mpr (by linarith)))
  have hlim := hr.const_mul ((2 : ℝ) ^ s.card)
  rw [mul_zero] at hlim
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with t ht u
  rw [dist_comm, dist_eq_norm]
  exact (transform_error_le η (w u) hN q he (hw u) t).trans_lt ht

end

end Domains.Biology.PatternFormation.ActinTurnover
