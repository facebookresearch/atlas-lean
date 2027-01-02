/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.UnivalentIntegralMeans
import MathlibExt.Analysis.Complex.DiskAutomorphismBounds
import MathlibExt.Analysis.Complex.ConformalArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local first moments of the derivative

Interpolate image area with the weighted small moment after a change of coordinate. The
power of the Taylor index comes from the geometric sum bound on the monomial weight.
-/

public section

open Metric Set MeasureTheory Real
open MathlibExt.Analysis.UnivalentClassSShared

namespace Complex

local notation "σ" => (1 / 144 : ℝ)
local notation "q" => (575 / 576 : ℝ)
local notation "p" => (573 / 1148 : ℝ)

private lemma monomial_weight {x ρ y : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hρ : 0 < ρ)
    (hy : 0 < y) (hd : y * ρ ≤ 4 * (1 - x)) (m : ℕ) :
    x ^ m ≤ 4 ^ q * ((m : ℝ) + 1) ^ (-q) * ρ ^ (-q) * y ^ (-q) := by
  have hsum : ((m : ℝ) + 1) * x ^ m ≤ ∑ i ∈ Finset.range (m + 1), x ^ i := by
    simpa using Finset.sum_le_sum (s := Finset.range (m + 1)) (f := fun _ => x ^ m)
      (g := fun i => x ^ i) fun i hi =>
        pow_le_pow_of_le_one hx hx'.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h := mul_le_mul_of_nonneg_right hsum (sub_pos.mpr hx').le
  rw [geom_sum_mul_neg] at h
  have hb : x ^ m ≤ 4 / (((m : ℝ) + 1) * ρ * y) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hd
      (show 0 ≤ ((m : ℝ) + 1) * x ^ m by positivity), h, pow_nonneg hx (m + 1)]
  refine (Real.self_le_rpow_of_le_one (pow_nonneg hx m) (pow_le_one₀ hx hx'.le)
    (by norm_num : q ≤ 1)).trans
      ((Real.rpow_le_rpow (by positivity) hb (by norm_num : 0 ≤ q)).trans_eq ?_)
  rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hy.le,
    Real.mul_rpow (by positivity) hρ.le, Real.rpow_neg (by positivity : 0 ≤ (m : ℝ) + 1),
    Real.rpow_neg hρ.le, Real.rpow_neg hy.le]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

private lemma local_majorant {x ρ y J A B L : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hρ : 0 < ρ)
    (hy : 0 < y) (hd : y * ρ ≤ 4 * (1 - x)) (hJ : 0 ≤ J) (hj : 1 ≤ 36 * ρ * J)
    (hB : 0 ≤ B) (hBA : B ≤ A) (hL : 0 ≤ L) (m : ℕ) :
    (B * L * J) ^ σ * x ^ m ≤
      (36 ^ (2 - σ) * 4 ^ q * A ^ σ * (ρ ^ p * ((m : ℝ) + 1) ^ (p - 1)) ^ (2 - σ)) *
        (J ^ 2 * (y ^ (-q) * L ^ σ)) := by
  have hJ' : 0 < J := lt_of_le_of_ne hJ (by intro e; rw [← e, mul_zero] at hj; norm_num at hj)
  have hpow : J ^ σ ≤ (36 * ρ) ^ (2 - σ) * J ^ 2 := by
    have h := Real.one_le_rpow hj (by norm_num : 0 ≤ 2 - σ)
    rw [Real.mul_rpow (by positivity) hJ, Real.rpow_sub hJ', Real.rpow_two] at h
    rwa [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at h
  rw [Real.mul_rpow (by positivity) hJ, Real.mul_rpow hB hL]
  have hA := hB.trans hBA
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hB hBA (by norm_num : 0 ≤ σ)) (by positivity)) hpow (by positivity)
    (by positivity)) (monomial_weight hx hx' hρ hy hd m) (by positivity)
      (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 36) hρ.le,
    Real.mul_rpow (by positivity : 0 ≤ ρ ^ p) (by positivity), ← Real.rpow_mul hρ.le,
    ← Real.rpow_mul (by positivity : 0 ≤ (m : ℝ) + 1),
    show p * (2 - σ) = (2 - σ) + -q by norm_num,
    show (p - 1) * (2 - σ) = -q by norm_num, Real.rpow_add hρ]
  ring

private lemma split_at_scale {x w H : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hH : 0 < H) :
    x * w ≤ H⁻¹ * x ^ 2 + H ^ (1 - σ) * (x ^ σ * w) := by
  rcases le_total H x with h|h
  · refine (mul_le_of_le_one_right hx hw1).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [le_inv_mul_iff₀ hH, sq]
    exact mul_le_mul_of_nonneg_right h hx
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hw
    have he : x = x ^ (1 - σ) * x ^ σ := by
      rcases hx.eq_or_lt with e|h'
      · rw [← e, Real.zero_rpow (by norm_num : 1 - σ ≠ 0), zero_mul]
      · rw [← Real.rpow_add h', sub_add_cancel, Real.rpow_one]
    exact he.trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx h (by norm_num : 0 ≤ 1 - σ)) (by positivity))

variable {f : ℂ → ℂ} {a : ℂ} {S : Set ℂ} {A : ℝ}

private lemma weighted_shift_integral (hf : IsNormalizedUnivalent f) (ha : ‖a‖ < 1)
    (hs : IsCompact S) (hS : S ⊆ ball (0 : ℂ) 1) (hd : ∀ z ∈ S, ‖z - a‖ ≤ 4 * (1 - ‖a‖))
    (hA : 0 < A) (hB : (1 - ‖a‖ ^ 2) * ‖deriv f a‖ ≤ A) (m : ℕ) :
    ∫ z in S, ‖deriv f z‖ ^ σ * ‖z‖ ^ m ≤
      (36 ^ (2 - σ) * 4 ^ q * A ^ σ *
        ((1 - ‖a‖) ^ p * ((m : ℝ) + 1) ^ (p - 1)) ^ (2 - σ)) *
          (2 * π * (1 / (1 - (q + 16 * σ ^ 2)))) := by
  obtain ⟨F, hF, he⟩ := diskShift.exists_normalization hf ha
  let d := diskShift a
  let P (z : ℂ) := (1 - ‖z‖) ^ (-q) * ‖deriv F z‖ ^ σ
  have hρ := sub_pos.mpr ha
  have hp : ContinuousOn P (ball (0 : ℂ) 1) := by
    have hw : ContinuousOn (fun z : ℂ => (1 - ‖z‖) ^ (-q)) (ball 0 1) :=
      (continuousOn_const.sub continuous_norm.continuousOn).rpow_const fun z hz =>
        Or.inl (sub_pos.mpr (mem_ball_zero_iff.mp hz)).ne'
    exact hw.mul ((hF.1.deriv isOpen_ball).continuousOn.norm.rpow_const (fun _ _ => Or.inr
      (by norm_num : 0 ≤ σ)))
  have hm : MapsTo d S (ball (0 : ℂ) 1) := (diskShift.mapsTo ha).mono_left hS
  have hc : DifferentiableOn ℂ d (ball 0 1) := diskShift.differentiableOn ha
  have ht := hs.image_of_continuousOn (hc.continuousOn.mono hS)
  have hcomp : ∫ z in d '' S, P z ≤ 2 * π * (1 / (1 - (q + 16 * σ ^ 2))) := by
    rcases (d '' S).eq_empty_or_nonempty with h|h
    · rw [h, setIntegral_empty]
      exact mul_nonneg (by positivity) (by norm_num)
    obtain ⟨x, hx, hmax⟩ := ht.exists_isMaxOn h continuous_norm.continuousOn
    have hr := mem_ball_zero_iff.mp (hm.image_subset hx)
    refine (setIntegral_mono_set ((hp.mono (closedBall_subset_ball hr)).integrableOn_compact
      (isCompact_closedBall _ _)) ?_ ?_).trans
        (integral_weighted_deriv_rpow_le hF (by norm_num : 0 ≤ σ)
          (by norm_num : q + 16 * σ ^ 2 < 1) (norm_nonneg x) hr)
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr
        ((mem_closedBall_zero_iff.mp hz).trans hr.le)) _) (by positivity)
    · exact Filter.Eventually.of_forall (fun z hz => mem_closedBall_zero_iff.mpr (hmax hz))
  rw [integral_image_eq_integral_norm_deriv_sq_mul hs.measurableSet (fun _ hz =>
    hc.differentiableAt (isOpen_ball.mem_nhds (hS hz))) ((diskShift.leftInvOn ha).injOn.mono hS)]
    at hcomp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcomp (by positivity))
  rw [← integral_const_mul]
  have hi := ((hf.1.deriv isOpen_ball).continuousOn.mono hS).norm.rpow_const
    (fun _ _ => Or.inr (by norm_num : 0 ≤ σ))
  have hj := ((hc.deriv isOpen_ball).continuousOn.mono hS).norm.pow 2
  refine setIntegral_mono_on ((hi.mul (continuous_norm.continuousOn.pow m)).integrableOn_compact hs)
    (((hj.mul (hp.comp (hc.continuousOn.mono hS) hm)).const_mul _).integrableOn_compact hs)
    hs.measurableSet ?_
  intro z hz
  have hz1 := mem_ball_zero_iff.mp (hS hz)
  obtain ⟨hj', hd'⟩ := diskShift.local_bounds ha hz1 (hd z hz)
  rw [he z (hS hz)]
  exact local_majorant (norm_nonneg z) hz1 hρ (sub_pos.mpr (mem_ball_zero_iff.mp (hm hz))) hd'
    (norm_nonneg _) hj' (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ha.le))
      (norm_nonneg _)) hB (norm_nonneg _) m

private lemma scale_identity {d : ℝ} (hA : 0 < A) (hd : 0 < d) :
    (A / d) ^ (1 - σ) * (A ^ σ * d ^ (2 - σ)) = A * d := by
  rw [Real.div_rpow hA.le hd.le, Real.rpow_sub hA, Real.rpow_sub hd, Real.rpow_sub hd,
    Real.rpow_one, Real.rpow_one, Real.rpow_two]
  field_simp

/-- Set `p = 573/1148`. There exists a constant `K > 0` with the following property.
Let `f` be a holomorphic injection on the open unit disk with `f(0) = 0` and `f'(0) = 1`.
Suppose `‖a‖ < 1` and `S` is a compact subset of the open unit disk with
`‖z - a‖ ≤ 4(1 - ‖a‖)` for every `z ∈ S`. If `A > 0`, `(1 - ‖a‖²) ‖f'(a)‖ ≤ A`, and
`‖f(z)‖ ≤ A` throughout `S`, then for every natural number `m` the area integral of
`‖f'(z)‖ ‖z‖^m` over `S` is at most `K A (1 - ‖a‖)^p (m + 1)^(p - 1)`. -/
theorem exists_local_deriv_moment_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : ℂ → ℂ}, IsNormalizedUnivalent f → ∀ {a : ℂ}, ‖a‖ < 1 →
      ∀ {S : Set ℂ}, IsCompact S → S ⊆ ball (0 : ℂ) 1 →
      (∀ z ∈ S, ‖z - a‖ ≤ 4 * (1 - ‖a‖)) → ∀ {A : ℝ}, 0 < A →
      (1 - ‖a‖ ^ 2) * ‖deriv f a‖ ≤ A → (∀ z ∈ S, ‖f z‖ ≤ A) → ∀ m : ℕ,
      ∫ z in S, ‖deriv f z‖ * ‖z‖ ^ m ≤
        K * A * ((1 - ‖a‖) ^ p * ((m : ℝ) + 1) ^ (p - 1)) := by
  let B := 2 * π * (1 / (1 - (q + 16 * σ ^ 2)))
  have hB : 0 < B := mul_pos (by positivity) (by norm_num)
  refine ⟨π + 36 ^ (2 - σ) * 4 ^ q * B, by positivity, ?_⟩
  intro f hf a ha S hs hS hd A hA hc hM m
  let d := (1 - ‖a‖) ^ p * ((m : ℝ) + 1) ^ (p - 1)
  have hρ := sub_pos.mpr ha
  have hd' : 0 < d := by unfold d; positivity
  have hv := weighted_shift_integral hf ha hs hS hd hA hc m
  have hu := integral_norm_deriv_sq_le hs.measurableSet
    (fun _ hz => hf.1.differentiableAt (isOpen_ball.mem_nhds (hS hz)))
    (hf.2.1.mono hS) hA.le hM
  have ht := ((hf.1.deriv isOpen_ball).continuousOn.mono hS).norm
  have hw := (continuous_norm (E := ℂ)).continuousOn (s := S) |>.pow m
  have hi := ((ht.pow 2).const_mul (A / d)⁻¹).integrableOn_compact (μ := volume) hs
  have hj := (((ht.rpow_const (fun _ _ => Or.inr (by norm_num : 0 ≤ σ))).mul hw).const_mul
    ((A / d) ^ (1 - σ))).integrableOn_compact (μ := volume) hs
  have h := setIntegral_mono_on ((ht.mul hw).integrableOn_compact (μ := volume) hs)
    (hi.add hj) hs.measurableSet (fun z hz => split_at_scale (norm_nonneg _) (pow_nonneg
      (norm_nonneg z) m) (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp (hS hz)).le)
      (div_pos hA hd'))
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at h hi hj
  rw [integral_add hi hj, integral_const_mul, integral_const_mul] at h
  refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity)))).trans_eq ?_
  change (A / d)⁻¹ * (π * A ^ 2) + (A / d) ^ (1 - σ) *
    (36 ^ (2 - σ) * 4 ^ q * A ^ σ * d ^ (2 - σ) * B) = (π + 36 ^ (2 - σ) * 4 ^ q * B) * A * d
  have he : (A / d)⁻¹ * (π * A ^ 2) = π * A * d := by field_simp
  rw [he]
  linear_combination (36 ^ (2 - σ) * 4 ^ q * B) * scale_identity hA hd'

end Complex
