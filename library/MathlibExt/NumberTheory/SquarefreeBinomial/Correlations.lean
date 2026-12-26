/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds by pair correlations

Cauchy–Schwarz removes a bounded coefficient in one variable. Expanding
the remaining square leaves a diagonal and pair correlations. We also
apply this to translates of a bounded sequence over an interval.
-/

public section

open Finset
open scoped ComplexConjugate

namespace MathlibExt.NumberTheory.SquarefreeBinomial

private lemma energy (S T : Finset ℕ) (z : ℕ → ℕ → ℂ) :
    ∑ y ∈ S, ‖∑ i ∈ T, z i y‖ ^ 2 =
      ∑ i ∈ T, ∑ j ∈ T, (∑ y ∈ S, z i y * conj (z j y)).re := by
  calc
    _ = ∑ y ∈ S, ∑ i ∈ T, ∑ j ∈ T, (z i y * conj (z j y)).re := by
      refine sum_congr rfl fun y _ => ?_
      simp only [← Complex.re_sum, ← mul_sum, ← sum_mul, ← map_sum, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [Complex.re_sum]

/-- Cauchy–Schwarz for a bilinear sum over finite sets of natural numbers.
The coefficients on `S` have norm at most `B`, the entries of `z` on `T × S`
have norm at most `W`, and the off-diagonal correlations have norm at most
`C ≥ 0`. It suffices to check pairs in increasing order. -/
private theorem correlation_bound (S T : Finset ℕ) (z : ℕ → ℕ → ℂ) (b : ℕ → ℂ)
    {B W C : ℝ} (hC : 0 ≤ C) (hb : ∀ y ∈ S, ‖b y‖ ≤ B)
    (hz : ∀ i ∈ T, ∀ y ∈ S, ‖z i y‖ ≤ W)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i < j → ‖∑ y ∈ S, z i y * conj (z j y)‖ ≤ C) :
    ‖∑ y ∈ S, b y * ∑ i ∈ T, z i y‖ ^ 2 ≤
      (S.card * B ^ 2) * (T.card * (S.card * W ^ 2 + T.card * C)) := by
  have hp (i) (hi : i ∈ T) (j) (hj : j ∈ T) :
      (∑ y ∈ S, z i y * conj (z j y)).re ≤ (if i = j then S.card * W ^ 2 else 0) + C := by
    refine (Complex.re_le_norm _).trans ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [h.ne] using hpair i hi j hj h
    · simp only [ite_true]
      refine le_add_of_le_of_nonneg ?_ hC
      rw [← nsmul_eq_mul, ← sum_const]
      exact norm_sum_le_of_le S (f := fun y => z i y * conj (z i y))
        (n := fun _ => W ^ 2) fun y hy => by
          rw [norm_mul, Complex.norm_conj, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hz i hi y hy) _
    · rw [ite_eq_right h.ne', zero_add, ← Complex.norm_conj, map_sum]
      simpa only [map_mul, starRingEnd_self_apply, mul_comm] using hpair j hj i hi h
  have hE : ∑ y ∈ S, ‖∑ i ∈ T, z i y‖ ^ 2 ≤
      T.card * (S.card * W ^ 2 + T.card * C) := by
    rw [energy, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => (sum_le_sum (hp i hi)).trans ?_
    simp [sum_add_distrib, hi]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq S (fun y => ‖b y‖) (fun y => ‖∑ i ∈ T, z i y‖)).trans ?_
  refine mul_le_mul ?_ hE (by positivity) (by positivity)
  simpa using sum_le_sum (s := S) fun y hy =>
    pow_le_pow_left₀ (norm_nonneg _) (hb y hy) 2

/-- Suppose `S` has at most `2Y` elements, `T` has at most `X` elements,
`0 < Q`, and `Q² ≤ X`. The coefficients on `S` have norm at most `B ≥ 0`
and entries on `T × S` have norm at most `W ≥ 0`. A bound `W² C Y / Q²`
with `C ≥ 0` for correlations of distinct rows gives the bilinear sum
bound `(C+3) B W X Y / Q`. -/
theorem bilinear_bound (S T : Finset ℕ) (z : ℕ → ℕ → ℂ) (b : ℕ → ℂ)
    {B W C X Y Q : ℝ} (hB : 0 ≤ B) (hW : 0 ≤ W) (hC : 0 ≤ C) (hQ : 0 < Q)
    (hs : (S.card : ℝ) ≤ 2 * Y) (ht : (T.card : ℝ) ≤ X) (hq : Q ^ 2 ≤ X)
    (hb : ∀ y ∈ S, ‖b y‖ ≤ B) (hz : ∀ i ∈ T, ∀ y ∈ S, ‖z i y‖ ≤ W)
    (hpair : ∀ i ∈ T, ∀ j ∈ T, i < j →
      ‖∑ y ∈ S, z i y * conj (z j y)‖ ≤ W ^ 2 * C * Y / Q ^ 2) :
    ‖∑ y ∈ S, b y * ∑ i ∈ T, z i y‖ ≤ (C + 3) * B * W * X * Y / Q := by
  have hX : 0 ≤ X := (sq_nonneg Q).trans hq
  have hY : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hd : 2 * Y * W ^ 2 ≤ X * (W ^ 2 * 2 * Y / Q ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < Q ^ 2)]
    convert mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * Y * W ^ 2) using 1
    ring
  apply le_of_sq_le_sq _ (by positivity)
  refine (correlation_bound S T z b (by positivity) hb hz hpair).trans ?_
  calc
    _ ≤ (2 * Y * B ^ 2) * (X * (X * (W ^ 2 * 2 * Y / Q ^ 2) +
        X * (W ^ 2 * C * Y / Q ^ 2))) := by
      gcongr ?_ * B ^ 2 * (?_ * (?_ + ?_ * _))
      exact (mul_le_mul_of_nonneg_right hs (sq_nonneg W)).trans hd
    _ = (2 * (2 + C)) * (B * W * X * Y / Q) ^ 2 := by ring
    _ ≤ (C + 3) ^ 2 * (B * W * X * Y / Q) ^ 2 := by
      gcongr
      nlinarith
    _ = _ := by ring

private lemma translate_error (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (a b : ℕ) {u K : ℕ} (hu : u ≤ K) :
    ‖(∑ t ∈ Ico a b, z t) - ∑ t ∈ Ico a (b - K), z (t + u)‖ ≤ (K : ℝ) := by
  rw [sum_Ico_add' z]
  have h : Ico (a + u) (b - K + u) ⊆ Ico a b := by
    intro i
    simp only [mem_Ico]
    omega
  rw [← sum_sdiff (f := z) h, add_sub_cancel_right]
  refine (norm_sum_le_of_le _ (n := fun _ => (1 : ℝ)) (fun i _ => hz i)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset h, Nat.card_Ico, Nat.card_Ico]
  exact_mod_cast show b - a - (b - K + u - (a + u)) ≤ K by omega

/-- Let `z` be a sequence bounded in norm by one and `[a,b)` an interval
of length at most `2Y`. Suppose `C ≥ 0`, `Q > 0`, `Q² ≤ H`, and `HD ≤ Y/Q`.
For every `0 ≤ i < j < H`, assume the correlation of the translates by
`iD` and `jD` on `[a,b-HD)` has norm at most `C Y/Q²`, even when `D = 0`.
Then the sum of `z` on `[a,b)` has norm at most `(C+4)Y/Q`. -/
theorem spaced_difference_bound (a b H D : ℕ) (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    {Q Y C : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q) (hs : ((b - a : ℕ) : ℝ) ≤ 2 * Y)
    (hq : Q ^ 2 ≤ H) (hk : ((H * D : ℕ) : ℝ) ≤ Y / Q)
    (hpair : ∀ i < H, ∀ j < H, i < j →
      ‖∑ t ∈ Ico a (b - H * D), z (t + i * D) * conj (z (t + j * D))‖ ≤ C * Y / Q ^ 2) :
    ‖∑ t ∈ Ico a b, z t‖ ≤ (C + 4) * Y / Q := by
  let S := Ico a (b - H * D)
  let w (i t : ℕ) := z (t + i * D)
  have hs' : (S.card : ℝ) ≤ 2 * Y := by
    refine le_trans ?_ hs
    rw [show S.card = b - H * D - a from Nat.card_Ico _ _]
    exact_mod_cast Nat.sub_le_sub_right (Nat.sub_le _ _) a
  have hh := bilinear_bound S (range H) w (fun _ => 1) zero_le_one zero_le_one hC hQ
    hs' (by rw [card_range]) hq (by simp) (fun _ _ _ _ => hz _) (by
      intro i hi j hj hij
      simpa using hpair i (mem_range.mp hi) j (mem_range.mp hj) hij)
  simp only [one_mul, mul_one] at hh
  rw [sum_comm] at hh
  have he : ‖∑ i ∈ range H, ((∑ t ∈ Ico a b, z t) - ∑ t ∈ S, w i t)‖ ≤ H * (Y / Q) := by
    rw [← card_range H, ← nsmul_eq_mul, ← sum_const, card_range]
    exact norm_sum_le_of_le _ fun i hi =>
      (translate_error z hz a b (Nat.mul_le_mul_right _ (mem_range.mp hi).le)).trans hk
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at he
  have hp : 0 < (H : ℝ) := (by positivity : 0 < Q ^ 2).trans_le hq
  apply le_of_mul_le_mul_left _ hp
  rw [← Complex.norm_natCast H, ← norm_mul]
  rw [Complex.norm_natCast]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hh).trans (by exact le_of_eq (by ring)))

end MathlibExt.NumberTheory.SquarefreeBinomial
