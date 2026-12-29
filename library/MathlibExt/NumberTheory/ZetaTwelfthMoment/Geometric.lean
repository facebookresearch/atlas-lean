/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.FoldedEnergy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summing the dyadic shells

For `X = r G / 2` with `r ≥ 1`, the row bound grows at most linearly in `r`,
while the length of the frequency range decreases quadratically. Thus a single
geometric series controls the sum of the norms.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Real
open scoped SchwartzMap

/-- The shell scales, starting at half the grid spacing. -/
@[expose] public def scale (G : ℝ) (j : ℕ) : ℝ := 2 ^ j * G / 2

/-- For positive grid spacing `G`, every shell scale is at least `G/2`. -/
public lemma scale_ge {G : ℝ} (hG : 0 < G) (j : ℕ) : G / 2 ≤ scale G j := by
  unfold scale
  gcongr
  exact le_mul_of_one_le_left hG.le (one_le_pow₀ (by norm_num))

private lemma geometric_bound {Q : ℝ} (hQ : 0 ≤ Q) (K : ℕ) (f : ℕ → ℂ)
    (hf : ∀ j ∈ range K, ‖f j‖ ^ 2 ≤ Q / 2 ^ j) : ‖∑ j ∈ range K, f j‖ ^ 2 ≤ 16 * Q := by
  have hsum : ∑ j ∈ range K, (3 / 4 : ℝ) ^ j ≤ 4 := by
    have h := sum_le_hasSum (range K) (fun n _ ↦ by positivity)
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num))
    norm_num at h
    exact h
  have h (j : ℕ) (hj : j ∈ range K) : ‖f j‖ ≤ √Q * (3 / 4) ^ j := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hQ, pow_right_comm]
    refine (hf j hj).trans ?_
    rw [div_eq_mul_one_div, ← one_pow j, ← div_pow]
    gcongr
    norm_num
  have hs := (norm_sum_le _ _).trans (sum_le_sum h)
  rw [← mul_sum] at hs
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (hs.trans (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _))) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hQ]
  ring

private lemma compare_scales {T G D L R r C : ℝ} (hT : 0 < T) (hG : 0 < G) (hD : 0 ≤ D)
    (hL : 0 < L) (hR : 0 ≤ R) (hr : 1 ≤ r) (hC : 0 < C) :
    let X := r * G / 2
    C * (T / X ^ 2) * L ^ 3 * R * (L / G + R * ((X * L + √(X * D)) / T)) ≤
      4 * C * (T / G ^ 2) * L ^ 3 * R * (L / G + R * ((G * L + √(G * D)) / T)) / r := by
  intro X
  have hr0 := zero_lt_one.trans_le hr
  have hx : 0 < X := by unfold X; positivity
  have h1 : X ≤ r * G := by unfold X; linarith [mul_pos hr0 hG]
  have h2 : √(X * D) ≤ r * √(G * D) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right
      (by nlinarith : r ≤ r ^ 2) hG.le)) hD
  have he : L / G + R * ((X * L + √(X * D)) / T) ≤
      r * (L / G + R * ((G * L + √(G * D)) / T)) := by
    rw [mul_add r, mul_left_comm r R, ← mul_div_assoc r (G * L + √(G * D)), mul_add r,
      ← mul_assoc r G]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hr)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right h1 hL.le) h2) hT.le) hR)
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ C * (T / X ^ 2) * L ^ 3 * R)).trans_eq ?_
  unfold X
  field_simp
  ring

/-- Contribution of the modes retained by Poisson summation over the first `K` shells. -/
@[expose] public def mainSum (A : 𝓢(ℝ, ℂ)) (T G : ℝ) (K : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range K, retained A ⌊10 * T / scale G j ^ 2⌋₊ (scale G j) G t

/-- **Energy summed over scales.** For each Schwartz function `A` there exists `C > 0` with
the following property. Let `T ≥ 1`, `G ≥ 2`, `D ≥ 0` and `S ⊆ {0,…,N}`. Suppose the heights
`y + iG` for `i ∈ S` are at least `T/2` and have diameter at most `D`. For any number `K`
of scales, let `L` dominate `1 + log N`, `1 + log (10 T)` and `1 + log (3 * scale G j)`
for every `j < K`. The squared norm of the sum of `mainSum A T G K` over those heights
is at most `C (T/G²) L³ #S (L/G + #S (GL + √(GD))/T)`. -/
public theorem mainSum_energy (A : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T G D L y : ℝ) (N K : ℕ) (S : Finset ℕ),
      1 ≤ T → 2 ≤ G → 0 ≤ D → 1 + log N ≤ L → 1 + log (10 * T) ≤ L →
      (∀ j ∈ range K, 1 + log (3 * scale G j) ≤ L) →
      (∀ i ∈ S, i ≤ N) → (∀ i ∈ S, T / 2 ≤ height y G i) →
      (∀ i ∈ S, ∀ j ∈ S, |height y G j - height y G i| ≤ D) →
      ‖∑ i ∈ S, mainSum A T G K (height y G i)‖ ^ 2 ≤
        C * (T / G ^ 2) * L ^ 3 * S.card * (L / G + S.card * ((G * L + √(G * D)) / T)) := by
  obtain ⟨B, hB, h⟩ := retained_energy A
  refine ⟨64 * B, by positivity, ?_⟩
  intro T G D L y N K S hT hG hD hN hL hk hS ht hd
  have ht0 := zero_lt_one.trans_le hT
  have hg0 : 0 < G := by linarith
  have h1 : 1 ≤ L := by linarith [log_nonneg (show 1 ≤ 10 * T by linarith)]
  have hl0 := zero_lt_one.trans_le h1
  let Q := 4 * B * (T / G ^ 2) * L ^ 3 * S.card *
    (L / G + S.card * ((G * L + √(G * D)) / T))
  unfold mainSum
  rw [sum_comm]
  refine (geometric_bound (show 0 ≤ Q by unfold Q; positivity) K _ ?_).trans_eq ?_
  · intro j hj
    let X := scale G j
    have hX : 1 ≤ X := by linarith [show G / 2 ≤ X from scale_ge hg0 j]
    have hx := zero_lt_one.trans_le hX
    have hG' : G ≤ 2 * X := by linarith [show G / 2 ≤ X from scale_ge hg0 j]
    let M := ⌊10 * T / X ^ 2⌋₊
    have hm : (M : ℝ) ≤ 10 * T / X ^ 2 := Nat.floor_le (by positivity)
    have hlog : 1 + log M ≤ L := by
      rcases M.eq_zero_or_pos with h0 | h0
      · simpa [h0] using h1
      have hle : (M : ℝ) ≤ 10 * T := hm.trans (div_le_self (by positivity) (one_le_pow₀ hX))
      exact (add_le_add_right (log_le_log (by exact_mod_cast h0) hle) 1).trans hL
    exact (h T X G D L y N M S ht0 hX hg0 hG' h1 hN (hk j hj) hlog hm hS ht hd).trans
      (compare_scales ht0 hg0 hD hl0 (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num)) hB)
  · unfold Q
    ring

end MetaMathlibExt.ZetaTwelfthMoment
