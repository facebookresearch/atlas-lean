/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumTwoErrorLarge
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathlibExt.NumberTheory.ModularInverseProductMeanOddCharacterWeightedSumFourthMoment
import MathlibExt.NumberTheory.ModularProductEstimate

/-!
# Modular product sums at odd moduli

For `k ≥ 4` and odd `n ≥ 3`, the fourth moment of the odd characters sharpens the error
estimate for the modular product sum at every residue coprime to `n`.

## References

* [O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular Inverse*
  (Theorem 2, p. 2)][bordellesToth2024modularInverse].
-/

namespace MetaMathlibExt

open Complex Finset

private noncomputable def firstMoment {n : ℕ} (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ a ∈ Icc 1 n, (a : ℂ) * χ a

-- The forward character transform turns products of k entries into powers.
private lemma transform_product_sum {n : ℕ} [NeZero n] (k : ℕ) (χ : DirichletCharacter ℂ n) :
    ∑ x : ZMod n, (modularProductSum k n x.val : ℂ) * χ x = firstMoment χ ^ k := by
  classical
  unfold modularProductSum firstMoment
  simp only [Nat.cast_sum, sum_mul, sum_filter]
  rw [sum_comm, ← Fin.prod_const, prod_univ_sum (fun _ : Fin k => Icc 1 n)
    (fun _ a => (a : ℂ) * χ a)]
  refine sum_congr rfl fun a _ => ?_
  let b := ∏ j, a j
  have condition (x : ZMod n) : b ≡ x.val [MOD n] ↔ (b : ZMod n) = x := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp only [prod_mul_distrib, ← map_prod, ← Nat.cast_prod, Nat.cast_ite, Nat.cast_zero, ite_mul,
    zero_mul]
  change (∑ x : ZMod n, if (∀ j, (a j).Coprime n) ∧ b ≡ x.val [MOD n] then
      (b : ℂ) * χ x else 0) = (b : ℂ) * χ b
  by_cases h : ∀ j, (a j).Coprime n
  · simp_rw [and_iff_right h, condition]
    simp
  · have hnu : ¬IsUnit (b : ZMod n) := by
      simpa [b, ZMod.isUnit_iff_coprime, Nat.coprime_prod_left_iff] using h
    simp [h, χ.map_nonunit hnu]

-- Pairing a residue with its negative evaluates every even coefficient at once.
private lemma even_moment {n : ℕ} [NeZero n] (hn : 2 ≤ n) {χ : DirichletCharacter ℂ n}
    (he : χ.Even) : firstMoment χ = (n : ℂ) / 2 * ∑ x, χ x := by
  let f (x : ZMod n) := (x.val : ℂ) * χ x
  have hz := χ.map_zero' (by omega : n ≠ 1)
  have hm : firstMoment χ = ∑ x, f x := by
    unfold firstMoment
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega : 1 ≤ n + 1), sum_range_succ]
    simp only [ZMod.natCast_self, hz, mul_zero, add_zero, sum_range_one, Nat.cast_zero, sub_zero]
    symm
    exact sum_nbij' ZMod.val (fun a : ℕ => (a : ZMod n)) (fun x _ => mem_range.mpr x.val_lt)
      (fun _ _ => mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
      (fun _ ha => ZMod.val_cast_of_lt (mem_range.mp ha)) (fun x _ => by simp [f])
  have pair (x : ZMod n) : f x + f (-x) = n * χ x := by
    by_cases hx : x = 0
    · simp [hx, f, hz]
    let hx' : NeZero x := ⟨hx⟩
    simp only [f, he.eval_neg, ZMod.val_neg_of_ne_zero, Nat.cast_sub x.val_lt.le]
    ring
  rw [hm]
  have hs := congrArg (fun g : ZMod n → ℂ => ∑ x, g x) (funext pair)
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hr := Equiv.sum_comp (Equiv.neg (ZMod n)) f
  change (∑ x, f (-x)) = _ at hr
  rw [hr] at hs
  linear_combination hs / 2

private noncomputable def productError (k n m : ℕ) : ℝ :=
  (modularProductSum k n m : ℝ) - (n : ℝ) ^ k * (n.totient : ℝ) ^ (k - 1) / 2 ^ k

-- Subtracting the main term removes the principal character; the other even moments vanish.
open Classical in
private lemma transform_error {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 0 < k)
    (χ : DirichletCharacter ℂ n) :
    ∑ x : ZMod n, (productError k n x.val : ℂ) * χ x = if χ.Odd then firstMoment χ ^ k else 0 := by
  simp only [productError, ofReal_sub, ofReal_natCast, ofReal_div, ofReal_mul, ofReal_pow,
    ofReal_ofNat, sub_mul, sum_sub_distrib, ← mul_sum, transform_product_sum]
  by_cases h : χ = 1
  · subst χ
    have he := (DirichletCharacter.even_one : (1 : DirichletCharacter ℂ n).Even)
    rw [ite_eq_right he.not_odd, even_moment hn he, MulChar.sum_one_eq_card_units,
      ZMod.card_units_eq_totient]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp only [Nat.add_one_sub_one, mul_pow, div_pow, pow_succ (n.totient : ℂ)]
    ring
  · rw [MulChar.sum_eq_zero_of_ne_one h, mul_zero, sub_zero]
    split_ifs with ho
    · rfl
    · rw [even_moment hn (χ.even_or_odd.resolve_right ho), MulChar.sum_eq_zero_of_ne_one h,
        mul_zero, zero_pow hk.ne']

open Classical in
private lemma error_le_odd_moments {n k m : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 0 < k)
    (hm : m.Coprime n) : (n.totient : ℝ) * |productError k n m| ≤
      ∑ χ : DirichletCharacter ℂ n with χ.Odd, ‖firstMoment χ‖ ^ k := by
  let u := (m : ZMod n)
  let g (x : ZMod n) : ℂ := productError k n x.val
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime _ _).mpr hm
  have hg : g u = (productError k n m : ℂ) := by
    have hs : modularProductSum k n u.val = modularProductSum k n m := by
      unfold modularProductSum
      apply sum_congr _ (fun _ _ => rfl)
      ext a
      rw [mem_filter, mem_filter]
      simp only [u, Nat.ModEq, ZMod.val_natCast, Nat.mod_mod]
    simp only [g, productError, hs]
  have inv : (∑ χ : DirichletCharacter ℂ n with χ.Odd, χ u⁻¹ * firstMoment χ ^ k) =
      (n.totient : ℂ) * g u := calc
    _ = ∑ χ : DirichletCharacter ℂ n, χ u⁻¹ * ∑ x, g x * χ x := by
      simp only [g, transform_error hn hk, mul_ite, mul_zero, sum_filter]
    _ = ∑ x, g x * ∑ χ : DirichletCharacter ℂ n, χ u⁻¹ * χ x := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun χ _ => mul_left_comm ..
    _ = _ := by
      simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      simp [mul_comm]
  calc
    _ = ‖(n.totient : ℂ) * g u‖ := by
      rw [hg, norm_mul, Complex.norm_natCast, norm_real, Real.norm_eq_abs]
    _ ≤ ∑ χ : DirichletCharacter ℂ n with χ.Odd, ‖χ u⁻¹ * firstMoment χ ^ k‖ :=
      inv ▸ norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun χ _ => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

/-- **Estimate for the modular product sum $S_k(n, m)$ at odd moduli.** Let $\varphi$ be Euler's
totient function and $S_k(n, m)$ the modular product sum. For every natural number $k \ge 4$
there is a real constant $C_k$ such that for every odd natural number $n \ge 3$ and every natural
number $m$ with $\gcd(m, n) = 1$,

$$\left| S_k(n, m) - \frac{n^k \varphi(n)^{k-1}}{2^k} \right| \le
C_k \, n^{3(k-2)/2} \varphi(n)^3 (\log n)^{k-4} (\log \log n)^2.$$

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 2. -/
public theorem modularProductSum_odd_estimate {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℝ, ∀ n m : ℕ, 3 ≤ n → Odd n → Nat.Coprime m n →
      |(modularProductSum k n m : ℝ) - (n : ℝ) ^ k * (n.totient : ℝ) ^ (k - 1) / 2 ^ k| ≤
        C * (n : ℝ) ^ ((3 * ((k : ℝ) - 2)) / 2) * (n.totient : ℝ) ^ 3 *
          Real.log n ^ (k - 4) * Real.log (Real.log n) ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := odd_character_weighted_sum_fourth_moment
  let r := k - 4
  let A := 2 * Real.sqrt 3
  refine ⟨A ^ r * C, fun n m hn ho hm => ?_⟩
  let hn₀ : NeZero n := ⟨by omega⟩
  let B := A * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log n
  have hB : 0 ≤ B := by dsimp [B, A]; positivity
  have hkr : r + 4 = k := Nat.sub_add_cancel hk
  have hpow : (n : ℝ) ^ (3 * ((k : ℝ) - 2) / 2) =
      (n : ℝ) ^ 3 * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ r := by
    have hcast : (r : ℝ) + 4 = k := by exact_mod_cast hkr
    rw [show 3 * ((k : ℝ) - 2) / 2 = 3 + (3 / 2) * r by linarith,
      Real.rpow_add (by positivity), Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n.totient by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n))
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ n with χ.Odd, ‖firstMoment χ‖ ^ k :=
      error_le_odd_moments (by omega) (by omega) hm
    _ ≤ ∑ χ : DirichletCharacter ℂ n with χ.Odd, B ^ r * ‖firstMoment χ‖ ^ 4 := by
      refine sum_le_sum fun χ hχ => ?_
      rw [← hkr, pow_add]
      have hoχ : χ.Odd := (mem_filter.mp hχ).2
      have hne : χ ≠ 1 := fun he => χ.not_even_and_odd ⟨he ▸ DirichletCharacter.even_one, hoχ⟩
      have hb : ‖firstMoment χ‖ ≤ B := norm_sum_mul_dirichletCharacter_le (by omega) hne
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb r) (by positivity)
    _ ≤ B ^ r * (C * (n : ℝ) ^ 3 * (n.totient : ℝ) ^ 4 * Real.log (Real.log n) ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hC n hn ho) (pow_nonneg hB r)
    _ = _ := by
      rw [hpow]
      simp only [B, mul_pow]
      change _ = (n.totient : ℝ) * (_ * Real.log n ^ r * _)
      ring

end MetaMathlibExt
