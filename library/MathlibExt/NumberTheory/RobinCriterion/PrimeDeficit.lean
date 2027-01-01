/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RobinCriterion.PrimePrefixes

/-!
# The saving at a single prime

For `x > 1` and `p ≥ 2`, the priced prefix is maximized at the last power at
most `x`. For `x ≥ 450` and `√(2x) < p ≤ x/2` only its first term is present.
The geometric tail estimate then gives a uniform saving over the actual gain.
-/

namespace MetaMathlibExt.Robin

/-- The priced prefix of length `Nat.log p ⌊x⌋₊` minus the priced logarithmic
gain at exponent `a`. -/
@[expose] public noncomputable def primeDeficit (x : ℝ) (p a : ℕ) : ℝ :=
  primePrefix p (Nat.log p ⌊x⌋₊) - (Nat.log p ⌊x⌋₊ : ℝ) * (price x * Real.log p) -
    (primeGain p a - (a : ℝ) * (price x * Real.log p))

private theorem adjusted_prefix {p : ℕ} (hp : 2 ≤ p) (a : ℕ) (x : ℝ) :
    primePrefix p a - (a : ℝ) * (price x * Real.log p) =
      ∑ j ∈ Finset.range a, (price ((p : ℝ) ^ (j + 1)) - price x) * Real.log p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hl := Real.log_pos h
  simp only [primePrefix, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [price, Real.log_pow, inv_pow]
  push_cast
  field_simp

/-- For `x > 1` and `p ≥ 2` the deficit is nonnegative at every exponent. -/
public theorem primeDeficit_nonneg {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    0 ≤ primeDeficit x p a := by
  let b := Nat.log p ⌊x⌋₊
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hpow (j : ℕ) : 1 < (p : ℝ) ^ (j + 1) := one_lt_pow₀ hp' (Nat.succ_ne_zero _)
  have hle (j : ℕ) : j < b ↔ (p : ℝ) ^ (j + 1) ≤ x := by
    have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx.le)
    change j + 1 ≤ Nat.log p ⌊x⌋₊ ↔ _
    rw [Nat.le_log_iff_pow_le (show 1 < p by omega) (by omega),
      Nat.le_floor_iff (zero_le_one.trans hx.le), Nat.cast_pow]
  have hl := (Real.log_pos hp').le
  apply sub_nonneg.mpr
  refine le_trans (sub_le_sub_right (sub_nonneg.mp (primePrefix_gap hp a).1) _) ?_
  rw [adjusted_prefix hp, adjusted_prefix hp]
  rcases le_total a b with ha | ha
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ha) fun j hj _ => ?_
    exact mul_nonneg (sub_nonneg.mpr
      (price_antitone (hpow j) hx ((hle j).mp (Finset.mem_range.mp hj)))) hl
  · rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ha) fun j _ hj => ?_
    have h := le_of_not_ge (mt (hle j).mpr (mt Finset.mem_range.mpr hj))
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (price_antitone hx (hpow j) h)) hl)

private theorem charge_bounds {x : ℝ} (hx : 450 ≤ x) {p : ℕ}
    (hl : Real.sqrt (2 * x) < p) (hu : (p : ℝ) ≤ x / 2) :
    (p : ℝ)⁻¹ ^ 2 ≤ price x * Real.log p ∧ price x * Real.log p ≤ (p : ℝ)⁻¹ / 2 := by
  have hx' : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hp : 0 < (p : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hl
  have hp2 := (Real.sqrt_lt (by positivity) hp.le).mp hl
  have hlog := Real.log_pos hx'
  unfold price
  constructor
  · have hlo := Real.log_le_log hx0 (show x ≤ (p : ℝ) ^ 2 by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at hlo
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlo hx0.le,
      mul_le_mul_of_nonneg_right hp2.le (show 0 ≤ Real.log p by linarith)]
  · have hu' := Real.log_le_log hp (show (p : ℝ) ≤ x by linarith)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu' hp.le, mul_le_mul_of_nonneg_right hu hlog.le]

private theorem small_tail {p : ℕ} (hp : 30 < (p : ℝ)) :
    -Real.log (1 - (p : ℝ)⁻¹) ≤ (p : ℝ)⁻¹ + 0.52 * (p : ℝ)⁻¹ ^ 2 := by
  have hp' : 2 ≤ p := by exact_mod_cast (show (2 : ℝ) ≤ p by linarith)
  have h := primePrefix_tail hp' (a := 1) le_rfl
  simp only [primePrefix, Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h
  have hi : (p : ℝ)⁻¹ ≤ 1 / 30 := by
    rw [one_div]
    exact (inv_le_inv₀ (by linarith : 0 < (p : ℝ)) (by norm_num : (0 : ℝ) < 30)).mpr hp.le
  have hq : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1.04 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (p : ℝ)⁻¹)]

/-- For `x ≥ 450` each integer base `√(2x) < p ≤ x/2` saves at least
`0.48/p²` at every exponent. -/
public theorem primeDeficit_lower {x : ℝ} (hx : 450 ≤ x) {p : ℕ}
    (hl : Real.sqrt (2 * x) < p) (hu : (p : ℝ) ≤ x / 2) (a : ℕ) :
    0.48 * (p : ℝ)⁻¹ ^ 2 ≤ primeDeficit x p a := by
  have hx0 : 0 < x := by linarith
  have hp : 30 < (p : ℝ) := lt_of_le_of_lt
    ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)) hl
  have hp' : 1 < (p : ℝ) := by linarith
  have hi := inv_lt_one_of_one_lt₀ hp'
  have h0 := inv_pos.mpr (show 0 < (p : ℝ) by linarith)
  have hb : Nat.log p ⌊x⌋₊ = 1 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ((Nat.floor_lt hx0.le).mpr ?_)
    · rw [pow_one]
      exact Nat.le_floor (by linarith)
    · push_cast
      linarith [(Real.sqrt_lt (by positivity) (by positivity : 0 ≤ (p : ℝ))).mp hl]
  obtain ⟨hlo, hhi⟩ := charge_bounds hx hl hu
  simp only [primeDeficit, hb, primePrefix, Finset.sum_range_one, Nat.cast_zero,
    Nat.cast_one, zero_add, pow_one, div_one, one_mul]
  rcases a with _ | _ | a
  · simp only [primeGain, zero_add, pow_one, sub_self, Nat.cast_zero, zero_mul, sub_zero]
    nlinarith
  · have h := Real.log_le_sub_one_of_pos (sub_pos.mpr
      (pow_lt_one₀ h0.le hi (by norm_num : 2 ≠ 0)))
    unfold primeGain
    linarith [small_tail hp]
  · have h := Real.log_nonpos (sub_nonneg.mpr
      (pow_le_one₀ h0.le hi.le (n := a + 2 + 1))) (sub_le_self _ (by positivity))
    have hmul := mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ≤ ↑(a + 2) by push_cast; linarith [Nat.cast_nonneg (α := ℝ) a])
      ((sq_nonneg _).trans hlo)
    unfold primeGain
    linarith [small_tail hp]

end MetaMathlibExt.Robin
