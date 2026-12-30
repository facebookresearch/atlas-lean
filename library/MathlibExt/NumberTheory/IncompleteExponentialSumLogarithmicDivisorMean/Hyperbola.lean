/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.IncompleteExponentialSumLogarithmicDivisorMean.Harmonic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The weighted hyperbola method

A harmonic sum up to a real endpoint contributes its centered fractional part. On the
hyperbola the weights cancel its denominator, leaving an unweighted sum of fractional parts.
-/

open Finset Real Filter

namespace MetaMathlibExt.LogarithmicDivisorMean

local notation "γ" => Real.eulerMascheroniConstant

private lemma harmonic_floor {y : ℝ} (hy : 1 ≤ y) :
    |(harmonic ⌊y⌋₊ : ℝ) - log y - γ + (Int.fract y - 1 / 2) / y| ≤ 1 / (3 * y ^ 2) := by
  let n := ⌊y⌋₊
  have yp : 0 < y := by linarith
  have hn : 1 ≤ n := Nat.floor_pos.mpr hy
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hny : y < n + (1 : ℝ) := Nat.lt_floor_add_one y
  have hfy : Int.fract y + (n : ℝ) = y := by
    have h := Int.fract_add_floor y
    rw [← Int.natCast_floor_eq_floor yp.le, Int.cast_natCast] at h
    exact h
  let v := ((n : ℝ) + 1 / 2) / y
  have hv : 3 / 4 ≤ v := by unfold v; field_simp; linarith
  have vp : 0 < v := by linarith
  have heq : log v = log (n + 1 / 2) - log y := log_div (by positivity) yp.ne'
  have heq' : (Int.fract y - 1 / 2) / y = 1 - v := by unfold v; field_simp; linarith
  have hsq : (1 - v) ^ 2 ≤ 1 / (4 * y ^ 2) := by
    rw [← heq', div_pow]
    have h : (Int.fract y - 1 / 2) ^ 2 ≤ 1 / 4 := by
      nlinarith [Int.fract_nonneg y, Int.fract_lt_one y]
    field_simp
    nlinarith
  have hl : -(1 / (3 * y ^ 2)) ≤ log v + (1 - v) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr vp)
    rw [log_inv] at h
    have h' : v⁻¹ - 1 + v - 1 ≤ 1 / (3 * y ^ 2) := by
      calc
        _ = (1 - v) ^ 2 / v := by field_simp; ring
        _ ≤ (1 / (4 * y ^ 2)) / (3 / 4) := by gcongr
        _ = _ := by ring
    linarith
  obtain ⟨hlow, hupp⟩ := harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo hn
  have he : 7 / (24 * (2 * n + 1) * (2 * n + 3) : ℝ) ≤ 1 / (3 * y ^ 2) := by
    field_simp
    nlinarith [sq_le_sq₀ yp.le (show 0 ≤ (n : ℝ) + 1 by positivity) |>.mpr hny.le]
  rw [heq']
  change |(harmonic n : ℝ) - log y - γ + (1 - v)| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith [log_le_sub_one_of_pos vp]⟩

private lemma sum_by_product (x : ℝ) (hx : 0 ≤ x) (s : Finset (ℕ × ℕ))
    (hs : ∀ p, p ∈ s ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * p.2 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n =
      ∑ p ∈ s, (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ := by
  let f (p : ℕ × ℕ) := (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹
  have hm (p : ℕ × ℕ) (hp : p ∈ s) : p.1 * p.2 ∈ Icc 1 ⌊x⌋₊ := by
    obtain ⟨hi, hj, hx'⟩ := (hs p).mp hp
    rw [mem_Icc, Nat.le_floor_iff hx, Nat.cast_mul]
    exact ⟨Nat.mul_pos hi hj, hx'⟩
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) hm f]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hn, hn'⟩ := mem_Icc.mp hn
  have hs' : s.filter (fun p => p.1 * p.2 = n) = n.divisorsAntidiagonal := by
    ext p
    rw [mem_filter, hs, Nat.mem_divisorsAntidiagonal]
    refine ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨?_, h.1⟩⟩
    have h' : 0 < p.1 * p.2 := h.1.symm ▸ hn
    have hi : 1 ≤ p.1 := Nat.pos_of_ne_zero fun e => by simp [e] at h'
    have hj : 1 ≤ p.2 := Nat.pos_of_ne_zero fun e => by simp [e] at h'
    exact ⟨hi, hj, by rw [← Nat.cast_mul, h.1]; exact (Nat.le_floor_iff hx).mp hn'⟩
  rw [hs']
  calc
    _ = ∑ _i ∈ n.divisorsAntidiagonal, (n : ℝ)⁻¹ := by
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (n : ℝ)⁻¹)]
      simp [div_eq_mul_inv]
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
      dsimp [f]
      rw [← mul_inv, ← Nat.cast_mul, he]

/-- For real `x ≥ 1`, the sum of the divisor counts weighted by `1/n` up to `x` equals
twice the sum of `H_{⌊x/i⌋} / i` over `1 ≤ i ≤ √x` minus the square of `H_{⌊√x⌋}`. -/
public lemma hyperbola {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n =
      2 * (∑ i ∈ Icc 1 ⌊√x⌋₊, (harmonic ⌊x / i⌋₊ : ℝ) / i) -
        (harmonic ⌊√x⌋₊ : ℝ) ^ 2 := by
  have xp : 0 ≤ x := by linarith
  let N := ⌊√x⌋₊
  let S := ((Icc 1 N) ×ˢ (Icc 1 ⌊x⌋₊)).filter (fun p => (p.1 : ℝ) * p.2 ≤ x)
  let T := S.image Prod.swap
  let f (p : ℕ × ℕ) := (p.1 : ℝ)⁻¹ * (p.2 : ℝ)⁻¹
  have memS (p : ℕ × ℕ) : p ∈ S ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * p.2 ≤ x ∧ p.1 ≤ N := by
    simp only [S, mem_filter, mem_product, mem_Icc, Nat.le_floor_iff xp]
    constructor
    · tauto
    · rintro ⟨hi, hj, h, hi'⟩
      have hi'' : (1 : ℝ) ≤ p.1 := by exact_mod_cast hi
      exact ⟨⟨⟨hi, hi'⟩, hj, by nlinarith [Nat.cast_nonneg (α := ℝ) p.2]⟩, h⟩
  have memT (p : ℕ × ℕ) : p ∈ T ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * p.2 ≤ x ∧ p.2 ≤ N := by
    have e : p ∈ T ↔ p.swap ∈ S := by
      constructor
      · intro h
        obtain ⟨q, hq, rfl⟩ := mem_image.mp h
        simpa using hq
      · exact fun h => mem_image.mpr ⟨_, h, Prod.swap_swap _⟩
    rw [e, memS]
    simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (p.2 : ℝ)]
    tauto
  have hU (p : ℕ × ℕ) : p ∈ S ∪ T ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℝ) * p.2 ≤ x := by
    rw [mem_union, memS, memT]
    refine ⟨by tauto, fun ⟨hi, hj, h⟩ => ?_⟩
    by_cases h₁ : p.1 ≤ N
    · exact Or.inl ⟨hi, hj, h, h₁⟩
    refine Or.inr ⟨hi, hj, h, ?_⟩
    by_contra h₂
    have h' : √x * √x < (p.1 : ℝ) * p.2 := by
      have a := Nat.lt_of_floor_lt (lt_of_not_ge h₁)
      have b := Nat.lt_of_floor_lt (lt_of_not_ge h₂)
      exact (mul_le_mul_of_nonneg_right a.le (sqrt_nonneg x)).trans_lt
        (mul_lt_mul_of_pos_left b ((sqrt_nonneg x).trans_lt a))
    nlinarith [sq_sqrt xp]
  have hI : S ∩ T = Icc 1 N ×ˢ Icc 1 N := by
    ext p
    rw [mem_inter, memS, memT, mem_product, mem_Icc, mem_Icc]
    refine ⟨by tauto, fun ⟨⟨hi, hi'⟩, hj, hj'⟩ => ?_⟩
    have h : (p.1 : ℝ) * p.2 ≤ x := by
      exact (mul_le_mul ((Nat.le_floor_iff (sqrt_nonneg x)).mp hi')
        ((Nat.le_floor_iff (sqrt_nonneg x)).mp hj') (by positivity) (sqrt_nonneg x)).trans
          (by rw [← sq, sq_sqrt xp])
    exact ⟨⟨hi, hj, h, hi'⟩, hi, hj, h, hj'⟩
  have hT : ∑ p ∈ T, f p = ∑ p ∈ S, f p := by
    rw [show T = S.image Prod.swap from rfl, sum_image (Prod.swap_injective.injOn)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hS : ∑ p ∈ S, f p = ∑ i ∈ Icc 1 N, (harmonic ⌊x / i⌋₊ : ℝ) / i := by
    have hm (p : ℕ × ℕ) : p ∈ S ↔ p.1 ∈ Icc 1 N ∧ p.2 ∈ Icc 1 ⌊x / p.1⌋₊ := by
      rw [memS, mem_Icc, mem_Icc, Nat.le_floor_iff (show 0 ≤ x / p.1 by positivity)]
      by_cases hp : 1 ≤ p.1
      · rw [le_div_iff₀ (show (0 : ℝ) < p.1 by exact_mod_cast hp), mul_comm (p.2 : ℝ)]
        tauto
      · tauto
    rw [sum_finset_product S (Icc 1 N) (fun i => Icc 1 ⌊x / i⌋₊) hm]
    simp only [f, ← mul_sum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, div_eq_mul_inv, mul_comm]
  have hSq : ∑ p ∈ S ∩ T, f p = (harmonic N : ℝ) ^ 2 := by
    rw [hI, sum_product, sq]
    simp only [f, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      ← mul_sum, ← sum_mul]
  rw [sum_by_product x xp _ hU]
  change ∑ p ∈ S ∪ T, f p = _
  rw [eq_sub_iff_add_eq, ← hSq, sum_union_inter, hT, hS, two_mul]

private lemma strip_error {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : (n : ℝ) ^ 2 ≤ x) :
    |x * (∑ i ∈ Icc 1 n, (harmonic ⌊x / i⌋₊ : ℝ) / i) -
      (x * (log x + γ) * (harmonic n : ℝ) - x * (∑ i ∈ Icc 1 n, log i / i)) +
      ∑ i ∈ Icc 1 n, (Int.fract (x / i) - 1 / 2)| ≤ 1 / 3 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  have xp : 0 < x := by nlinarith
  rw [harmonic_eq_sum_Icc (n := n), Rat.cast_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ Icc 1 n, 1 / (3 * (n : ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi, hi'⟩ := mem_Icc.mp hi
      have ip : (0 : ℝ) < i := by exact_mod_cast hi
      have hin : (i : ℝ) ≤ n := by exact_mod_cast hi'
      have hy : 1 ≤ x / i := (le_div_iff₀ ip).mpr (by nlinarith)
      rw [Rat.cast_inv, Rat.cast_natCast]
      calc
        _ = |x / i| * |(harmonic ⌊x / i⌋₊ : ℝ) - log (x / i) - γ +
            (Int.fract (x / i) - 1 / 2) / (x / i)| := by
          rw [← abs_mul, log_div xp.ne' ip.ne']
          congr 1
          field_simp
          ring
        _ ≤ x / i * (1 / (3 * (x / i) ^ 2)) := by
          rw [abs_of_pos (by positivity : 0 < x / i)]
          exact mul_le_mul_of_nonneg_left (harmonic_floor hy) (by positivity)
        _ ≤ _ := by field_simp; nlinarith
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; field_simp

private lemma quadratic_error {x n r z b : ℝ} (hn : 2 ≤ n) (hx : 0 ≤ x)
    (hxn : x ≤ (n + 1) ^ 2) (hr : r ≤ 0.58 / n) (hz : 0 ≤ z) (hzr : z ≤ 4 * r)
    (hb : b ∈ Set.Icc 0 (1 / (5 * n ^ 2))) :
    |x * (-z ^ 2 / 2 + 2 * z * r - r ^ 2 - 2 * b)| ≤ 1.68 := by
  have hn' : 0 < n := by linarith
  have h₁ : r ^ 2 ≤ (0.58 / n) ^ 2 := by gcongr; linarith
  have h₂ : |-(z ^ 2) / 2 + 2 * z * r - r ^ 2 - 2 * b| ≤
      (0.58 / n) ^ 2 + 2 * (1 / (5 * n ^ 2)) := by
    obtain ⟨hbl, hbu⟩ := hb
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left hzr hz],
      by nlinarith [sq_nonneg (z - 2 * r)]⟩
  rw [abs_mul, abs_of_nonneg hx]
  refine (mul_le_mul hxn h₂ (abs_nonneg _) (sq_nonneg _)).trans ?_
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n + 2 by linarith)]

/-- There is a `C ∈ [0.33, 0.74]` such that `∑_{k=1}^n log k / k - (log n)² / 2` tends to
`(γ² - C) / 2`. For `x ≥ 4`, the absolute error in approximating the sum of the divisor counts
weighted by `1/n` up to `x` by `(log x)² / 2 + 2γ log x + C`, multiplied by `x`, is at most
twice the absolute value of the sum of `fract (x / i) - 1/2` over `1 ≤ i ≤ √x` plus `2.35`. -/
public theorem exists_divisor_mean_error :
    ∃ C : ℝ, Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, log k / k) - log n ^ 2 / 2)
        atTop (nhds ((γ ^ 2 - C) / 2)) ∧ C ∈ Set.Icc 0.33 0.74 ∧
      ∀ x : ℝ, 4 ≤ x →
        x * |(∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) / n) -
          (log x ^ 2 / 2 + 2 * γ * log x + C)| ≤
            2 * |∑ i ∈ Icc 1 ⌊√x⌋₊, (Int.fract (x / i) - 1 / 2)| + 2.35 := by
  obtain ⟨g, hg, hb⟩ := exists_log_sum_remainder
  refine ⟨γ ^ 2 - 2 * g, by convert hg using 2; ring, ?_, ?_⟩
  · have hg' := hb 1 le_rfl
    norm_num [Set.mem_Icc] at hg'
    obtain ⟨hl, hu⟩ := eulerMascheroniConstant_mem_Ioo_decimal
    constructor <;> nlinarith
  intro x hx
  have xp : 0 < x := by linarith
  let n := ⌊√x⌋₊
  have hn : 2 ≤ n := (Nat.le_floor_iff (sqrt_nonneg x)).mpr
    (le_sqrt_of_sq_le (by norm_num; linarith))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have np : (0 : ℝ) < n := by linarith
  have hnx : (n : ℝ) ^ 2 ≤ x := (le_sqrt np.le xp.le).mp (Nat.floor_le (sqrt_nonneg x))
  have hxn : x ≤ ((n : ℝ) + 1) ^ 2 :=
    (sqrt_le_iff.mp (Nat.lt_floor_add_one (√x)).le).2
  have hs := strip_error (show 1 ≤ n by omega) hnx
  obtain ⟨hl, hu, -⟩ := harmonic_error (show 1 ≤ n by omega)
  have hz := log_le_log (by positivity) hnx
  have hz' := log_le_log xp hxn
  rw [log_pow] at hz hz'
  norm_num at hz hz'
  have hq := quadratic_error (z := log x - 2 * log n) hn' xp.le hxn hu
    (by linarith) (by linarith) (hb n (by omega))
  rw [hyperbola (by linarith)]
  conv_lhs => lhs; rw [← abs_of_pos xp]
  rw [← abs_mul]
  let a := ∑ i ∈ Icc 1 n, (Int.fract (x / i) - 1 / 2)
  have ha := abs_le.mp (le_refl |a|)
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  obtain ⟨hq₁, hq₂⟩ := abs_le.mp hq
  change |x * (2 * (∑ i ∈ Icc 1 n, (harmonic ⌊x / i⌋₊ : ℝ) / i) -
    (harmonic n : ℝ) ^ 2 - (log x ^ 2 / 2 + 2 * γ * log x + (γ ^ 2 - 2 * g)))| ≤ 2 * |a| + 2.35
  dsimp [a] at ha ⊢
  exact abs_le.mpr ⟨by linarith only [hs₁, hq₁, ha.2], by linarith only [hs₂, hq₂, ha.1]⟩

end MetaMathlibExt.LogarithmicDivisorMean
