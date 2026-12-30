/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumTwoErrorLarge
public import MathlibExt.NumberTheory.ModularInverseProductMeanOddCharacterTwistedWeightedSumFourthMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import MathlibExt.NumberTheory.ModularInverseProductMeanOddCharacterWeightedSumFourthMoment
import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence

/-!
# Mean square of the error in the modular product sum of two factors

The character transform of the error `S_2(n, m) - n ^ 2 * φ(n) / 4` is the square of the weighted
sum `∑ a, a * χ a` at the odd characters `χ` and zero at the even ones. By Parseval's identity the
sum of the squared errors is therefore the fourth moment of those weighted sums divided by `φ(n)`,
and the untwisted case of the Xu–Zhang moment evaluates it.
-/

namespace MetaMathlibExt

open Complex Finset

section Transform

variable {n : ℕ} [NeZero n]

/-- A sum over the numbers in `[1, n]` coprime to `n` is a sum over the units modulo `n`. -/
private lemma sum_coprime_eq_sum_units {M : Type*} [AddCommMonoid M] (hn : 1 < n) (f : ℕ → M) :
    ∑ m ∈ Icc 1 n with Nat.Coprime m n, f m = ∑ u : (ZMod n)ˣ, f (u : ZMod n).val := by
  let : Fact (1 < n) := ⟨hn⟩
  symm
  refine sum_bij (fun u _ => (u : ZMod n).val) (fun u _ => ?_)
    (fun u _ v _ h => Units.ext (ZMod.val_injective n h)) (fun m hm => ?_) fun _ _ => rfl
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ZMod.val_pos.mpr u.ne_zero, (ZMod.val_lt _).le⟩,
      ZMod.val_coe_unit_coprime u⟩
  · obtain ⟨hm, hc⟩ := mem_filter.mp hm
    have hlt : m < n := (mem_Icc.mp hm).2.lt_of_ne fun h => by
      rw [h, Nat.coprime_self] at hc
      omega
    exact ⟨ZMod.unitOfCoprime m hc, mem_univ _, by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hlt]⟩

/-- The weighted sum of a character, as a sum over the units. -/
private lemma weighted_sum_eq_sum_units (hn : 1 < n) (χ : DirichletCharacter ℂ n) :
    ∑ a ∈ Icc 1 n, (a : ℂ) * χ a = ∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) * χ u := by
  rw [← sum_filter_of_ne (p := fun a => a.Coprime n), sum_coprime_eq_sum_units hn]
  · simp_rw [ZMod.natCast_zmod_val]
  · intro a _ ha
    by_contra h
    exact ha (by rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime a n).mp h), mul_zero])

/-- The character transform of `S_2(n, m)` is the square of the weighted sum of the character. -/
private lemma sum_modularProductSum_mul_char (hn : 1 < n) (χ : DirichletCharacter ℂ n) :
    ∑ u : (ZMod n)ˣ, (modularProductSum 2 n (u : ZMod n).val : ℂ) * χ u =
      (∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) * χ u) ^ 2 := by
  simp_rw [modularProductSum_units n hn, Nat.cast_sum, Nat.cast_mul, pow_two, sum_mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight u)]
  refine sum_congr rfl fun v _ => ?_
  rw [Equiv.coe_mulRight, mul_inv_cancel_right, Units.val_mul, map_mul]
  ring

/-- The substitution of `-u` for `u` in the weighted sum of a character. -/
private lemma weighted_sum_reflect (hn : 1 < n) (χ : DirichletCharacter ℂ n) :
    ∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) * χ u =
      χ (-1) * (n * ∑ u : (ZMod n)ˣ, χ u - ∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) * χ u) := by
  let : Fact (1 < n) := ⟨hn⟩
  rw [mul_sum _ _ (n : ℂ), ← sum_sub_distrib, mul_sum, ← Equiv.sum_comp (Equiv.neg (ZMod n)ˣ)]
  refine sum_congr rfl fun u _ => ?_
  let : NeZero (u : ZMod n) := ⟨u.ne_zero⟩
  rw [Equiv.neg_apply, Units.val_neg, ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le,
    neg_eq_neg_one_mul, map_mul]
  ring

open Classical in
/-- The character transform of the error in `S_2(n, m)` is the square of the weighted sum at an odd
character and zero at an even one. -/
private lemma sum_error_mul_char (hn : 1 < n) (χ : DirichletCharacter ℂ n) :
    ∑ u : (ZMod n)ˣ, (((modularProductSum 2 n (u : ZMod n).val : ℝ) -
        (n : ℝ) ^ 2 * n.totient / 4 : ℝ) : ℂ) * χ u =
      if χ.Odd then (∑ a ∈ Icc 1 n, (a : ℂ) * χ a) ^ 2 else 0 := by
  have hσ : (∑ u : (ZMod n)ˣ, χ u) ^ 2 = n.totient * ∑ u : (ZMod n)ˣ, χ u := by
    have h (u : (ZMod n)ˣ) : ∑ v : (ZMod n)ˣ, χ (u * v) = ∑ v : (ZMod n)ˣ, χ v :=
      Equiv.sum_comp (Equiv.mulLeft u) fun v => χ v
    simp_rw [pow_two, sum_mul_sum, ← map_mul, h]
    simp [ZMod.card_units_eq_totient]
  have h := weighted_sum_reflect hn χ
  push_cast
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_modularProductSum_mul_char hn,
    weighted_sum_eq_sum_units hn]
  split_ifs with ho
  · rw [show χ (-1) = -1 from ho] at h
    linear_combination -(n * n.totient / 4 : ℂ) * h
  · rw [show χ (-1) = 1 from χ.even_or_odd.resolve_right ho] at h
    linear_combination (2 * ∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) * χ u +
      n * ∑ u : (ZMod n)ˣ, χ u) / 4 * h + (n : ℂ) ^ 2 / 4 * hσ

open Classical in
/-- By Parseval's identity, `φ(n)` times the sum of the squared errors in `S_2(n, m)` is the fourth
moment of the weighted sums of the odd characters. -/
private lemma totient_mul_sum_sq_error (hn : 1 < n) :
    (n.totient : ℝ) * ∑ m ∈ Icc 1 n with Nat.Coprime m n,
        ((modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4) ^ 2 =
      ∑ χ : DirichletCharacter ℂ n with χ.Odd, ‖∑ a ∈ Icc 1 n, (a : ℂ) * χ a‖ ^ 4 := by
  have h := character_parseval fun u : (ZMod n)ˣ =>
    (((modularProductSum 2 n (u : ZMod n).val : ℝ) - (n : ℝ) ^ 2 * n.totient / 4 : ℝ) : ℂ)
  simp_rw [sum_error_mul_char hn, norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [sum_coprime_eq_sum_units hn, ← h, sum_filter]
  refine sum_congr rfl fun χ _ => ?_
  split_ifs
  · rw [norm_pow, ← pow_mul]
  · simp

end Transform

/-- For every `ε > 0`, each `n ≥ 3` is at most a constant times `n ^ ε * φ(n)`. -/
private lemma exists_le_mul_rpow_mul_totient {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → (n : ℝ) ≤ C * (n : ℝ) ^ ε * n.totient := by
  obtain ⟨⟨c, hc, hφ⟩, -⟩ := totient_div_gg_and_sigma_div_ll_log_log
  refine ⟨1 / (c * ε), fun n hn => ?_⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 1 < Real.log n :=
    (Real.lt_log_iff_exp_lt hn0).mpr (Real.exp_one_lt_three.trans_le hn3)
  have hloglog : Real.log (Real.log n) ≤ (n : ℝ) ^ ε / ε :=
    (Real.log_le_self (by linarith)).trans (Real.log_le_rpow_div hn0.le hε)
  have h := (div_le_iff₀ (Real.log_pos hlog)).mp (hφ n hn)
  calc
    (n : ℝ) = n / c * c := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ n / c * (n.totient / n * ((n : ℝ) ^ ε / ε)) := by
      gcongr
      exact h.trans (by gcongr)
    _ = _ := by field_simp

/-- **Mean square of the error in the modular product sum $S_2(n, m)$.** Let $\varphi$ be Euler's
totient function, $S_2(n, m)$ the modular product sum and $C_n$ the Xu–Zhang constant of $n$.
For every real $\varepsilon > 0$ there is a real constant $C$ such that for every odd natural
number $n \ge 3$,

$$\left| \sum_{1 \le m \le n,\ \gcd(m, n) = 1}
\left( S_2(n, m) - \frac{n^2 \varphi(n)}{4} \right)^2 -
\frac{5 C_n}{144} \bigl(n \varphi(n)\bigr)^3 \right| \le C n^{5 + \varepsilon}.$$

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 4. -/
public theorem modularProductSum_two_mean_square {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → Odd n →
      |(∑ m ∈ Icc 1 n with Nat.Coprime m n,
            ((modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4) ^ 2) -
          5 * xuZhangConstant n / 144 * ((n : ℝ) * n.totient) ^ 3| ≤
        C * (n : ℝ) ^ (5 + ε) := by
  obtain ⟨K, hK⟩ := odd_character_twisted_weighted_sum_fourth_moment 0 (half_pos hε)
  obtain ⟨D, hD⟩ := exists_le_mul_rpow_mul_totient (half_pos hε)
  refine ⟨K * D, fun n hn ho => ?_⟩
  let : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have h := hK n hn ho
  simp only [pow_zero, map_one, one_mul, ← ofReal_sum, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    ← totient_mul_sum_sq_error (by omega : 1 < n)] at h
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (by positivity)
  refine le_of_mul_le_mul_left ?_ hφ
  calc
    _ = |n.totient * ((∑ m ∈ Icc 1 n with Nat.Coprime m n,
            ((modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4) ^ 2) -
          5 * xuZhangConstant n / 144 * ((n : ℝ) * n.totient) ^ 3)| := by
      rw [abs_mul, abs_of_pos hφ]
    _ ≤ K * (n : ℝ) ^ (6 + ε / 2) := by
      convert h using 2
      push_cast
      ring
    _ = K * (n : ℝ) ^ (5 + ε / 2) * n := by
      rw [mul_assoc, ← Real.rpow_add_one hn0.ne']
      ring_nf
    _ ≤ K * (n : ℝ) ^ (5 + ε / 2) * (D * (n : ℝ) ^ (ε / 2) * n.totient) := by
      gcongr
      exact hD n hn
    _ = _ := by
      rw [show 5 + ε = 5 + ε / 2 + ε / 2 by ring, Real.rpow_add hn0 (5 + ε / 2)]
      ring

end MetaMathlibExt
