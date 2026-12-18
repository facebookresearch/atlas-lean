/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# A gap criterion for Liouville digit series

## References

* M. Filaseta, [*Transcendental Number Theory*, §5](https://people.math.sc.edu/filaseta/gradcourses/Math785/Math785Notes5.pdf#page=3),
  MATH 785, Spring 2011, p. 16, passage immediately preceding Theorem 15.
-/

open Filter Finset

/-- **Exponent-gap criterion for a Liouville series.** For an integer $b\ge2$ and strictly
increasing positive integers $a_k$, if $a_{k+1}/a_k$ tends to infinity then
$\sum_{k\ge0} b^{-a_k}$ is a Liouville number, in particular transcendental.

Source: M. Filaseta, [*Transcendental Number Theory*, §5](https://people.math.sc.edu/filaseta/gradcourses/Math785/Math785Notes5.pdf#page=3),
MATH 785, Spring 2011, p. 16, discussion between Corollary 1 and Theorem 15. The argument
there concerns binary series; the arbitrary integer base is derived here. -/
public theorem liouville_of_exponent_gaps {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (ha : StrictMono a)
    (h₀ : 0 < a 0) (hgap : Tendsto (fun k ↦ (a (k + 1) : ℝ) / a k) atTop atTop) :
    Liouville (∑' k, ((b : ℝ)⁻¹) ^ a k) := by
  let r : ℝ := (b : ℝ)⁻¹
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < b := by linarith
  have hr : 0 < r := inv_pos.mpr hbpos
  have hhalf : r ≤ 1 / 2 := by dsimp [r]; rw [inv_eq_one_div]; gcongr
  have hr₁ : r < 1 := by linarith
  have sg := summable_geometric_of_lt_one hr.le hr₁
  have sa : Summable (fun k ↦ r ^ a k) := sg.comp_injective ha.injective
  intro m
  obtain ⟨k, hk⟩ := (hgap.eventually_ge_atTop (m + 2 : ℕ)).exists
  have hak : 0 < a k := lt_of_lt_of_le h₀ (ha.monotone (Nat.zero_le k))
  have hstep : (m + 2) * a k ≤ a (k + 1) := by
    exact_mod_cast (le_div_iff₀ (by exact_mod_cast hak : (0 : ℝ) < a k)).mp hk
  have hlarge : m * a k + 2 ≤ a (k + 1) := by nlinarith only [hak, hstep]
  let P := ∑ i ∈ range (k + 1), b ^ (a k - a i)
  have hpartial : (P : ℝ) / (b : ℝ) ^ a k = ∑ i ∈ range (k + 1), r ^ a i := by
    dsimp [P]; push_cast; rw [sum_div]
    apply sum_congr rfl; intro i hi
    have he := Nat.sub_add_cancel (ha.monotone (by have := mem_range.mp hi; omega : i ≤ k))
    dsimp [r]; rw [inv_pow, div_eq_iff (pow_ne_zero _ hbpos.ne')]
    have e : (b : ℝ) ^ a k = (b : ℝ) ^ (a k - a i) * (b : ℝ) ^ a i := by rw [← pow_add, he]
    rw [e]; field_simp
  let tail := ∑' j, r ^ a (j + (k + 1))
  have st : Summable (fun j ↦ r ^ a (j + (k + 1))) := (summable_nat_add_iff (k + 1)).mpr sa
  have htpos : 0 < tail := st.tsum_pos (fun j ↦ by positivity) 0 (by positivity)
  have ht : tail ≤ r ^ a (k + 1) * (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr.le hr₁, ← tsum_mul_left]
    refine st.tsum_le_tsum (fun j ↦ ?_) (sg.mul_left _)
    rw [← pow_add]; apply pow_le_pow_of_le_one hr.le hr₁.le
    simpa [Nat.add_comm] using ha.add_le_nat j (k + 1)
  have inv_bound : (1 - r)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have ht' : tail < r ^ (m * a k) := by
    calc tail ≤ r ^ a (k + 1) * 2 := ht.trans (mul_le_mul_of_nonneg_left inv_bound (by positivity))
         _ ≤ r ^ (m * a k + 2) * 2 := mul_le_mul_of_nonneg_right
           (pow_le_pow_of_le_one hr.le hr₁.le hlarge) (by norm_num)
         _ < r ^ (m * a k) := by
           rw [pow_add, mul_assoc]; apply mul_lt_of_lt_one_right (by positivity)
           nlinarith [mul_nonneg hr.le (show 0 ≤ 1 / 2 - r by linarith)]
  refine ⟨P, b ^ a k, one_lt_pow₀ (by exact_mod_cast (show 1<b by omega)) hak.ne', ?_, ?_⟩
  all_goals push_cast; rw [← sa.sum_add_tsum_nat_add (k + 1), hpartial]
  · change _ + tail ≠ _; linarith
  · rw [add_sub_cancel_left, abs_of_pos htpos]
    simpa [r, inv_pow, one_div, ← pow_mul, mul_comm] using ht'
