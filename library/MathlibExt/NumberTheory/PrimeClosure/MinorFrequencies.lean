/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.SmallBoxes
import MathlibExt.NumberTheory.DuffinSchaeffer.Arithmetic
import Mathlib.Tactic

/-!
# Frequencies away from bounded denominators

Under `Minor l N θ`, for every `ε > 0` the loss is eventually at most `ε` for all rational
approximants at once. The proof bounds Euler's totient from below to control the square root
in the mesh estimate.
-/

open Real Finset Filter

namespace MathlibExt.NumberTheory.PrimeClosure

private theorem totient_growth (q : ℕ) (hq : 0 < q) :
    (q : ℝ) ^ 3 ≤ 16 ^ 16 * (q.totient : ℝ) ^ 4 := by
  let c (p : ℕ) : ℝ := if p < 16 then 16 else 1
  have hc : ∏ p ∈ q.primeFactors, c p ≤ 16 ^ 16 := by
    unfold c
    rw [← prod_filter, prod_const]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have ht : (q.primeFactors.filter (· < 16)) ⊆ range 16 :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card ht
  have hd : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq q.prod_primeFactors_dvd
  have hf (p) (hp : p ∈ q.primeFactors) :
      1 ≤ (c p * p) * (1 - 1 / (p : ℝ)) ^ 4 := by
    have h₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have h₁ : (16 : ℝ) ≤ c p * p := by
      unfold c
      split_ifs with h
      · linarith
      rw [one_mul]
      exact_mod_cast le_of_not_gt h
    have hu : 1 / 2 ≤ 1 - 1 / (p : ℝ) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h₂]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 16 * (1 / 2) ^ 4)
      (mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) hu _) (by norm_num) (by linarith))
  have hh := one_le_prod₀ hf
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hd (by positivity) (by norm_num)) (by positivity))
  rw [MathlibExt.NumberTheory.DuffinSchaeffer.cast_totient_eq_mul_prod]
  convert mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (q : ℝ) ^ 3) using 1 <;> ring

private theorem loss_fourth (N : ℕ) (θ : ℝ) (r : ℚ) :
    loss N θ r ^ 4 * ((r.den : ℝ) * (1 + |θ - r| * N)) ≤ 16 ^ 16 := by
  have hφ : (0 : ℝ) < r.den.totient := by exact_mod_cast Nat.totient_pos.mpr r.pos
  unfold loss
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (by positivity)]
  calc
    _ = (r.den : ℝ) ^ 3 / ((1 + |θ - r| * N) * (r.den.totient : ℝ) ^ 4) := by
      field_simp
    _ ≤ (r.den : ℝ) ^ 3 / (r.den.totient : ℝ) ^ 4 := by
      gcongr
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (totient_growth _ r.pos)

/-- The scaled distance of every fixed positive multiple of the
frequency from the integers tends to infinity along the filter `l`. -/
@[expose] public def Minor {ι : Type*} (l : Filter ι) (N : ι → ℕ) (θ : ι → ℝ) : Prop :=
  ∀ h : ℕ, 0 < h →
    Tendsto (fun i => (N i : ℝ) * ‖((θ i * h : ℝ) : UnitAddCircle)‖) l atTop

/-- At minor frequencies, for each positive tolerance all rational
parts eventually give loss at most that tolerance. -/
public theorem Minor.eventually_loss {ι : Type*} {l : Filter ι} {N : ι → ℕ} {θ : ι → ℝ}
    (h : Minor l N θ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, ∀ r : ℚ, loss (N i) (θ i) r ≤ ε := by
  let A := 16 ^ 16 / ε ^ 4
  have ha : 0 < A := by unfold A; positivity
  have ht : ∀ᶠ i in l, ∀ q ∈ Ioc 0 ⌊A⌋₊,
      A ≤ (N i : ℝ) * ‖((θ i * q : ℝ) : UnitAddCircle)‖ :=
    (eventually_all_finset _).mpr fun q hq => (h q (mem_Ioc.mp hq).1).eventually
      (eventually_ge_atTop A)
  filter_upwards [ht] with i hi r
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hu : A ≤ r.den * (1 + |θ i - r| * N i) := by
    rcases le_total A (r.den : ℝ) with hq | hq
    · exact hq.trans (le_mul_of_one_le_right hd.le (le_add_of_nonneg_right (by positivity)))
    refine (hi r.den (mem_Ioc.mpr ⟨r.pos, Nat.le_floor hq⟩)).trans ?_
    rw [UnitAddCircle.norm_eq]
    refine (mul_le_mul_of_nonneg_left (round_le _ r.num) (by positivity : (0 : ℝ) ≤ N i)).trans ?_
    rw [show θ i * r.den - r.num = (θ i - r) * r.den by rw [Rat.cast_def]; field_simp,
      abs_mul, Nat.abs_cast]
    linarith
  rw [← pow_le_pow_iff_left₀ (by unfold loss; positivity) he.le (by decide : 4 ≠ 0)]
  exact (mul_le_mul_iff_of_pos_right ha).mp
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans
      ((loss_fourth _ _ _).trans (le_of_eq (by unfold A; field_simp))))

end MathlibExt.NumberTheory.PrimeClosure
