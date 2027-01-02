/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SplitPrimes
import MathlibExt.NumberTheory.BoundedTernary.Unweighted
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Counting split indices

In `many_indices`, take `n ≥ 4`, `t = √n`, `P ≥ 10`, `1 + 40 log n ≤ P` and `H = ⌊t P²⁰⌋`.
Assume the divisor counts through `H` are at most `P` and every primitive sign character
of level at most `4n` satisfies `L(1) ≥ 1/P`. In the character case, cutting the character
variable at `⌊t P¹⁰⌋` bounds the error by half the main term. The resulting count is at
least `t P¹⁶` split indices through `H`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Real Finset

/-- Positive indices up to `H` at which the primes of odd order away from
`2n` split. -/
@[expose] public noncomputable def indices (n H : ℕ) : Finset ℕ := by
  classical
  exact {m ∈ Icc 1 H | SplitIndex n m}

variable {n H Y : ℕ} {t P : ℝ} {ψ : SignCharacter}

private lemma sum_le_card (h : ∀ m, 0 < m → ψ.coeff m ≠ 0 → SplitIndex n m)
    (hd : ∀ m : ℕ, m ≤ H → (m.divisors.card : ℝ) ≤ P) :
    ∑ m ∈ Icc 1 H, ψ.coeff m ≤ (indices n H).card * P := by
  classical
  have he : ∑ m ∈ Icc 1 H, ψ.coeff m = ∑ m ∈ indices n H, ψ.coeff m := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    by_contra he
    exact hm' (mem_filter.mpr ⟨hm, h m (mem_Icc.mp hm).1 he⟩)
  rw [he]
  simpa using sum_le_sum (s := indices n H) fun m hm =>
    (ψ.coeff_le m).trans (hd m (mem_Icc.mp (mem_filter.mp hm).1).2)

private lemma error_control {Q : ℝ} (ht : 1 ≤ t) (hp : 10 ≤ P) (hq : Q ≤ t * P ^ 2)
    (hY : Y ≤ t * P ^ 10) (hY' : t * P ^ 10 ≤ 2 * Y)
    (hH : t * P ^ 20 ≤ 2 * H) :
    (Y + 4 * Q * (H : ℝ) / Y) * P ≤ (H : ℝ) / 2 := by
  have ht' : 0 < t := by linarith
  have hp' : 1 ≤ P := by linarith
  have hy : 0 < (Y : ℝ) := by linarith [show 0 < t * P ^ 10 by positivity]
  have h₁ : 4 * (Y : ℝ) * P ≤ H := by
    have h : 8 * t * P ^ 10 * P ≤ t * P ^ 20 :=
      calc
        _ ≤ P * t * P ^ 10 * P := by gcongr; linarith
        _ = t * P ^ 12 := by ring
        _ ≤ _ := by gcongr; norm_num
    linarith [mul_le_mul_of_nonneg_right hY (by linarith : 0 ≤ P)]
  have h₂ : 16 * Q * P ≤ Y := by
    have h : 32 * (t * P ^ 2) * P ≤ t * P ^ 10 :=
      calc
        _ ≤ P ^ 2 * (t * P ^ 2) * P := by gcongr; nlinarith
        _ = t * P ^ 5 := by ring
        _ ≤ _ := by gcongr; norm_num
    linarith [mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ P)]
  rw [add_mul, div_mul_eq_mul_div]
  have h₃ : 4 * Q * (H : ℝ) * P / Y ≤ H / 4 := by
    rw [div_le_iff₀ hy]
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) H)]
  linarith

private lemma character_size (hn : 4 ≤ n) (ht : t = √n)
    (hp : 10 ≤ P) (hl : 1 + 40 * log n ≤ P) (hq : ψ.q ≤ 4 * n) :
    √ψ.q * (1 + log ψ.q) ≤ t * P ^ 2 := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq' : 0 < (ψ.q : ℝ) := Nat.cast_pos.mpr ψ.pos
  have h : (ψ.q : ℝ) ≤ 4 * n := by exact_mod_cast hq
  have h' : (1 : ℝ) ≤ ψ.q := by exact_mod_cast ψ.pos
  have ht' : 0 ≤ t := ht.symm ▸ sqrt_nonneg _
  have h₁ : √ψ.q ≤ 2 * t := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [show t ^ 2 = n by rw [ht, sq_sqrt (by positivity)]]⟩
  have h₂ : 1 + log ψ.q ≤ P := by
    have hg := Real.log_le_log hq' (by nlinarith : (ψ.q : ℝ) ≤ (n : ℝ) ^ 2)
    rw [log_pow] at hg
    push_cast at hg
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ n)]
  have := Real.log_nonneg h'
  calc
    _ ≤ 2 * t * P := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ t * P)]

/-- For `x ≥ 1`, twice the natural floor is at least `x`. -/
public lemma le_two_floor {x : ℝ} (h : 1 ≤ x) : x ≤ 2 * ⌊x⌋₊ := by
  have h' := (Nat.cast_le (α := ℝ)).mpr (Nat.le_floor (by simpa using h : ((1 : ℕ) : ℝ) ≤ x))
  push_cast at h'
  linarith [Nat.lt_floor_add_one x]

/-- Let `n ≥ 4`, `t = √n`, `P ≥ 10`, `1 + 40 log n ≤ P`, and `H = ⌊tP²⁰⌋`.
If all divisor counts up to `H` are at most `P` and the L-values at one of all
primitive sign characters of level at most `4n` are at least `1/P`, then at least
`t P¹⁶` positive indices through `H` satisfy `SplitIndex n`. -/
public theorem many_indices (hn : 4 ≤ n) (ht : t = √n)
    (hp : 10 ≤ P) (hl : 1 + 40 * log n ≤ P) (hH : H = ⌊t * P ^ 20⌋₊)
    (hd : ∀ m : ℕ, m ≤ H → (m.divisors.card : ℝ) ≤ P)
    (hL : ∀ ψ : SignCharacter, ψ.χ.IsPrimitive → ψ.q ≤ 4 * n → P⁻¹ ≤ ψ.L 1) :
    t * P ^ 16 ≤ (indices n H).card := by
  classical
  have ht₁ : 1 ≤ t := by rw [ht, one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  have hp₁ : 1 ≤ P := by linarith
  have hh : t * P ^ 20 ≤ 2 * H := by rw [hH]; exact le_two_floor (one_le_mul_of_one_le_of_one_le
    ht₁ (one_le_pow₀ hp₁))
  rcases exists_split_character (by omega : 0 < n) with hall | ⟨ψ, hψ, hq, h⟩
  · have hI : indices n H = Icc 1 H := filter_eq_self.mpr (fun i _ => hall i)
    rw [hI, Nat.card_Icc, Nat.add_sub_cancel]
    have he : 2 * t * P ^ 16 ≤ t * P ^ 20 :=
      calc
        _ ≤ P * t * P ^ 16 := by gcongr; linarith
        _ = t * P ^ 17 := by ring
        _ ≤ _ := by gcongr; norm_num
    linarith
  let Y := ⌊t * P ^ 10⌋₊
  have hy : 0 < Y := Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le ht₁ (one_le_pow₀ hp₁))
  have hy₀ : (Y : ℝ) ≤ t * P ^ 10 := Nat.floor_le (by positivity)
  have hy' : Y ≤ H := by rw [hH]; unfold Y; gcongr; norm_num
  have h₁ := (neg_le_abs _).trans (ψ.summatory_error
    (ψ.bounded_of_primitive hψ) hy hy')
  have h₂ := error_control ht₁ hp (character_size hn ht hp hl hq) hy₀
    (le_two_floor (one_le_mul_of_one_le_of_one_le ht₁ (one_le_pow₀ hp₁))) hh
  have h₃ : 1 ≤ ψ.L 1 * P := by
    rw [← inv_le_iff_one_le_mul₀ (by linarith : 0 < P)]
    exact hL ψ hψ hq
  have hc := sum_le_card h hd
  have h₄ : (H : ℝ) ≤ 2 * (indices n H).card * P ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ P),
      mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) H),
      mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ P)]
  have h₅ : 4 * P ^ 2 * (t * P ^ 16) ≤ t * P ^ 20 :=
    calc
      _ ≤ P ^ 2 * P ^ 2 * (t * P ^ 16) := by gcongr; nlinarith
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * P ^ 2)
  linarith

end MathlibExt.NumberTheory.BoundedTernary
