/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stopping the refinement at the minimum scale

The grid starts with five cells of length `T/2`. Sum the cost of refinement until the
last cell length still above the threshold. Each level costs at most a constant times
`T² L¹⁵`, where `L = 1 + log (512 T)`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Finset Real

variable {T A B C : ℝ}

private lemma grid_data {G : ℝ} {N : ℕ} (hT : 1 ≤ T) (hG : 1 ≤ G)
    (hn : N * G = 5 * T / 2) {i : ℕ} (hi : i < N) :
    i ≤ ⌊64 * T⌋₊ ∧ center T G i ∈ Set.Icc (T / 2) (3 * T) := by
  have hi' : ((i : ℝ) + 1) ≤ N := by exact_mod_cast hi
  have h1 := mul_le_mul_of_nonneg_right hi' (zero_le_one.trans hG)
  have h2 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α := ℝ) i)
  refine ⟨Nat.le_floor (by linarith), ?_⟩
  unfold center height
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i], by linarith⟩

private lemma sum_levels (hT : 1 ≤ T) (hA : 0 < A) (hB : 4 ≤ B)
    (hc : ∀ (G : ℝ) (N : ℕ), B * logScale T ^ 2 ≤ G → G ≤ T → N * G = 5 * T / 2 →
      (bad T A G N).card * G ^ 6 ≤ C * T ^ 2 * logScale T ^ 4)
    (k : ℕ) (hmin : B * logScale T ^ 2 ≤ T / 2 / 2 ^ k) :
    ∑ i ∈ range 5, kept T A (T / 2) i ≤
      ∑ i ∈ range (2 ^ k * 5), kept T A (T / 2 / 2 ^ k) i +
      k * (64 * 4 ^ 5 * A ^ 6 * C * T ^ 2 * logScale T ^ 15) := by
  have hl := one_le_logScale hT
  have hl0 := zero_lt_one.trans_le hl
  have ht0 := zero_lt_one.trans_le hT
  induction k with
  | zero => simp
  | succ k ih =>
    let G := T / 2 / 2 ^ (k + 1)
    let N := 2 ^ k * 5
    have hG : 1 ≤ G := by
      exact le_trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hl)) hmin
    have hg : G ≤ T := (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (by linarith)
    have hn : (↑(2 * N) : ℝ) * G = 5 * T / 2 := by
      unfold G N
      push_cast
      rw [pow_succ]
      field_simp
    have h2 : 2 * G = T / 2 / 2 ^ k := by unfold G; rw [pow_succ]; field_simp
    have hmin' : B * logScale T ^ 2 ≤ T / 2 / 2 ^ k := by
      rw [← h2]
      exact hmin.trans (by linarith)
    have hr := refine_kept hT hA hG N
    rw [h2] at hr
    have hcost : (bad T A G (2 * N)).card * (4 ^ 5 * A ^ 6 * (2 * G) ^ 6 * logScale T ^ 11) ≤
        64 * 4 ^ 5 * A ^ 6 * C * T ^ 2 * logScale T ^ 15 := by
      have h := mul_le_mul_of_nonneg_right (hc G (2 * N) hmin hg hn)
        (by positivity : 0 ≤ 64 * 4 ^ 5 * A ^ 6 * logScale T ^ 11)
      linarith only [h]
    have step := (ih hmin').trans (add_le_add_left hr _)
    rw [show 2 ^ (k + 1) * 5 = 2 * N by unfold N; ring, Nat.cast_succ]
    rw [h2] at hcost
    change _ ≤ ∑ i ∈ range (2 * N), kept T A G i + _
    linarith only [step, hcost]

private lemma full_grid (hT : 1 ≤ T) (hmin : B * logScale T ^ 2 ≤ T / 2)
    (hmax : C * T ^ 2 * logScale T ^ 4 < (T / 2) ^ 6)
    (hc : ∀ (G : ℝ) (N : ℕ), B * logScale T ^ 2 ≤ G → G ≤ T → N * G = 5 * T / 2 →
      (bad T A G N).card * G ^ 6 ≤ C * T ^ 2 * logScale T ^ 4) :
    (∫ t in T / 2..3 * T, ‖polynomial T t‖ ^ 12) = ∑ i ∈ range 5, kept T A (T / 2) i := by
  have hb := hc (T / 2) 5 hmin (by linarith) (by push_cast; ring)
  have hh : ∀ i ∈ range 5, kept T A (T / 2) i = cell T (T / 2) i := by
    intro i hi
    apply ite_eq_right
    intro h
    have hc' : (1 : ℝ) ≤ (bad T A (T / 2) 5).card := by
      exact_mod_cast card_pos.mpr (show (bad T A (T / 2) 5).Nonempty from
        ⟨i, mem_filter.mpr ⟨hi, h⟩⟩)
    exact hmax.not_ge ((le_mul_of_one_le_left (by positivity) hc').trans hb)
  rw [sum_congr rfl hh]
  unfold cell
  have hi (i : ℕ) (_ : i < 5) : IntervalIntegrable (fun x ↦ ‖polynomial T x‖ ^ 12)
      MeasureTheory.volume (edge T (T / 2) i) (edge T (T / 2) (i + 1)) :=
    ((continuous_polynomial T).norm.pow 12).intervalIntegrable _ _
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := edge T (T / 2)) hi]
  congr 1 <;> unfold edge <;> push_cast <;> ring

private lemma last_level (hT : 1 ≤ T) (hB : 4 ≤ B)
    (hm : B * logScale T ^ 2 ≤ T / 2) (hs : (2 * B * logScale T ^ 2) ^ 6 ≤ T) :
    ∃ k : ℕ, B * logScale T ^ 2 ≤ T / 2 / 2 ^ k ∧ (T / 2 / 2 ^ k) ^ 6 ≤ T ∧
      (k : ℝ) ≤ 2 * logScale T ∧ ((2 ^ k * 5 : ℕ) : ℝ) ≤ 5 * T := by
  have hl := one_le_logScale hT
  have ht0 := zero_lt_one.trans_le hT
  have hb : 0 < B := by linarith
  have hl0 := zero_lt_one.trans_le hl
  let d := B * logScale T ^ 2
  have hd : 0 < d := by unfold d; positivity
  have h1 : 1 ≤ d := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hl)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ((one_le_div hd).mpr hm) (by norm_num : (1 : ℝ) < 2)
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hkt : (2 : ℝ) ^ k ≤ T := hk.trans ((div_le_self (by positivity) h1).trans (by linarith))
  rw [le_div_iff₀ hd] at hk
  rw [div_lt_iff₀ hd, pow_succ] at hk'
  refine ⟨k, (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hk), ?_, ?_, ?_⟩
  · apply le_trans _ hs
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hp).mpr (by unfold d at hk'; linarith)) 6
  · have he := log_le_log hp (hkt.trans (show T ≤ 512 * T by linarith))
    rw [log_pow] at he
    have h2 : 1 / 2 ≤ log 2 := by
      convert one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num
    unfold logScale
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]
  · push_cast
    linarith

/-- **Stopping bound for the polynomial.** There are fixed `B ≥ 4`, `C > 0`, `K > 0`
such that, for `T ≥ 1` and `L = 1 + log (512 T)`, if `B L² ≤ T/2`, `(2 B L²)⁶ ≤ T` and
`C T² L⁴ < (T/2)⁶`, then the twelfth moment on `[T/2,3T]` is at most `K T² L¹⁶`. -/
public theorem stopped_moment :
    ∃ B C K : ℝ, 4 ≤ B ∧ 0 < C ∧ 0 < K ∧ ∀ T : ℝ, 1 ≤ T →
      B * logScale T ^ 2 ≤ T / 2 → (2 * B * logScale T ^ 2) ^ 6 ≤ T →
      C * T ^ 2 * logScale T ^ 4 < (T / 2) ^ 6 →
      (∫ t in T / 2..3 * T, ‖polynomial T t‖ ^ 12) ≤ K * T ^ 2 * logScale T ^ 16 := by
  obtain ⟨A, B, C, hA, hB, hC, h⟩ := large_count
  refine ⟨B, C, 5 * 4 ^ 5 * A ^ 6 + 128 * 4 ^ 5 * A ^ 6 * C, hB, hC, by positivity, ?_⟩
  intro T hT hm hs hx
  have ht0 := zero_lt_one.trans_le hT
  have hl := one_le_logScale hT
  have hl0 := zero_lt_one.trans_le hl
  have hb : 1 ≤ B * logScale T ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ hl)
  have hc (G : ℝ) (N : ℕ) (hg : B * logScale T ^ 2 ≤ G) (hG : G ≤ T)
      (hn : N * G = 5 * T / 2) : (bad T A G N).card * G ^ 6 ≤ C * T ^ 2 * logScale T ^ 4 := by
    have hi (i) (him : i ∈ bad T A G N) :=
      grid_data hT (hb.trans hg) hn (mem_range.mp (mem_filter.mp him).1)
    exact h T G (T / 2 + G / 2) _ hT hg hG (fun i him ↦ (hi i him).1)
      (fun i him ↦ (hi i him).2) (fun _ him ↦ (mem_filter.mp him).2)
  obtain ⟨k, hk, hk', hkl, hn⟩ := last_level hT hB hm hs
  rw [full_grid hT hm hx hc]
  refine (sum_levels hT hA hB hc k hk).trans ?_
  have hsum := sum_le_card_nsmul (range (2 ^ k * 5)) _ _
    (fun i _ ↦ kept_le hT (hb.trans hk) hA i)
  rw [card_range, nsmul_eq_mul] at hsum
  apply le_trans (add_le_add_left hsum _)
  calc
    _ ≤ 5 * T * (4 ^ 5 * A ^ 6 * T * logScale T ^ 16) +
        2 * logScale T * (64 * 4 ^ 5 * A ^ 6 * C * T ^ 2 * logScale T ^ 15) := by
      gcongr
      norm_num
    _ = _ := by ring

end MetaMathlibExt.ZetaTwelfthMoment
