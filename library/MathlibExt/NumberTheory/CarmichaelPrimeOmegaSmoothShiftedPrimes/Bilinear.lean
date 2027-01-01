/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelPrimeOmegaSmoothShiftedPrimes.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Bilinear discrepancy in the residue class one

Inversion permutes the whole field. Its graph includes `(0,0)`, which is not on the
hyperbola `mn = 1`. We account for this pair separately before applying Cauchy–Schwarz.
-/

open Finset Real

namespace MetaMathlibExt.SmoothShiftedPrimes

noncomputable section

/-- The indicator of `n ≡ 1` modulo `p`, minus `1/p` with real division. -/
@[expose] public def delta (p n : ℕ) : ℝ := (if (n : ZMod p) = 1 then 1 else 0) - 1 / (p : ℝ)

/-- The sum of `log p * delta p n` over the finite set of moduli `S`. -/
@[expose] public def errorWeight (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, log p * delta p n

/-- The bilinear sum of `c m * d n * H (m * n)` for `1 ≤ m ≤ M` and `1 ≤ n ≤ N`. -/
@[expose] public def box (M N : ℕ) (c d H : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Ioc 0 M, ∑ n ∈ Ioc 0 N, c m * d n * H (m * n)

private lemma inv_graph {p : ℕ} [Fact p.Prime] (M N : ℕ) (c d : ℕ → ℝ) :
    box M N c d (delta p) =
      (∑ r : ZMod p, (mass p M c r - (∑ m ∈ Ioc 0 M, c m) / p) *
        (mass p N d r⁻¹ - (∑ n ∈ Ioc 0 N, d n) / p)) - mass p M c 0 * mass p N d 0 := by
  have h (r : ZMod p) :
      (∑ m ∈ (Ioc 0 M).filter (fun m : ℕ ↦ (m : ZMod p) = r),
        ∑ n ∈ Ioc 0 N, c m * d n * (if ((m * n : ℕ) : ZMod p) = 1 then 1 else 0)) =
      mass p M c r * mass p N d r⁻¹ - (if r = 0 then mass p M c 0 * mass p N d 0 else 0) := by
    by_cases hr : r = 0
    · subst r
      rw [inv_zero, ite_eq_left rfl, sub_self]
      refine sum_eq_zero fun m hm ↦ sum_eq_zero fun n _ ↦ ?_
      simp [(mem_filter.mp hm).2]
    rw [ite_eq_right hr, sub_zero, mass, sum_mul]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mass, sum_filter, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    have he : r * (n : ZMod p) = 1 ↔ (n : ZMod p) = r⁻¹ := by
      rw [eq_comm, ← inv_mul_eq_iff_eq_mul₀ hr, mul_one, eq_comm]
    simp only [Nat.cast_mul, (mem_filter.mp hm).2, he]
    split <;> simp
  have hmain := congrArg (fun f : ZMod p → ℝ ↦ ∑ r, f r) (funext h)
  rw [sum_fiberwise, sum_sub_distrib] at hmain
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at hmain
  have hi : (∑ r : ZMod p, mass p N d r⁻¹) = ∑ n ∈ Ioc 0 N, d n :=
    (Equiv.sum_comp (Equiv.inv (ZMod p)) (mass p N d)).trans (sum_mass p N d)
  unfold box delta
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, sum_mass, hi]
  rw [hmain]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
  ring

private lemma zero_mass {p M : ℕ} [NeZero p] (c : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ m ∈ Ioc 0 M, |c m| ≤ C) : |mass p M c 0| ≤ M / (p : ℝ) * C := by
  simp only [mass, ZMod.natCast_eq_zero_iff]
  refine (abs_sum_le_sum_abs ..).trans <| (sum_le_sum fun m hm ↦ hc m (mem_filter.mp hm).1).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
  exact mul_le_mul_of_nonneg_right (Nat.cast_div_le ..) hC

private lemma box_delta_le {p M N : ℕ} (hp : p.Prime) (c d : ℕ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ m ∈ Ioc 0 M, |c m| ≤ 1) (hd : ∀ n ∈ Ioc 0 N, |d n| ≤ L) :
    |box M N c d (delta p)| ≤ √(variance p M c) * √(variance p N d) +
      M * (N : ℝ) * L / (p : ℝ) ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [inv_graph, variance_eq, variance_eq]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs ..).trans ?_
    simp only [abs_mul]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [sq_abs]
    rw [show (∑ r : ZMod p, (mass p N d r⁻¹ - (∑ n ∈ Ioc 0 N, d n) / p) ^ 2) =
        ∑ r, (mass p N d r - (∑ n ∈ Ioc 0 N, d n) / p) ^ 2 from
      Equiv.sum_comp (Equiv.inv (ZMod p)) (fun r ↦ (mass p N d r - (∑ n ∈ Ioc 0 N, d n) / p) ^ 2)]
  · rw [abs_mul]
    refine (mul_le_mul (zero_mass c zero_le_one hc) (zero_mass d hL hd)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    ring

private lemma variance_nonneg (p M : ℕ) (c : ℕ → ℝ) : 0 ≤ variance p M c := by
  unfold variance
  split <;> positivity

private lemma norm_sq_le (M : ℕ) (c : ℕ → ℝ) {C : ℝ} (hc : ∀ m ∈ Ioc 0 M, |c m| ≤ C) :
    ∑ m ∈ Ioc 0 M, c m ^ 2 ≤ M * C ^ 2 := by
  refine (sum_le_sum fun m hm ↦ sq_le_sq.mpr ((hc m hm).trans (le_abs_self _))).trans_eq ?_
  simp

/-- If `Q ≥ 1` and every element of a finite set `S` is a prime in the real interval `[P, Q]`,
then the cardinality of `S` is at most `Q`. -/
public lemma card_le {S : Finset ℕ} {P Q : ℝ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ P ≤ p ∧ (p : ℝ) ≤ Q) (hQ : 1 ≤ Q) : (S.card : ℝ) ≤ Q := by
  have hs : S ⊆ Ioc 0 ⌊Q⌋₊ := fun p hp ↦
    mem_Ioc.mpr ⟨(hS _ hp).1.pos, Nat.le_floor (hS _ hp).2.2⟩
  simpa using (Nat.cast_le.mpr (card_le_card hs) : (S.card : ℝ) ≤ _).trans
    (by simpa using Nat.floor_le (zero_le_one.trans hQ))

/-- Let `S` consist of primes in `[P,Q]` with `P > 0`, `Q ≥ 1` and `log Q ≤ L`.
If `M,N ≤ Q²`, `MN ≤ X`, and the coefficients on the two positive prefixes are bounded
in absolute value by `1` and `L` respectively, the bilinear sum with kernel `errorWeight S`
has absolute value at most `(4 Q² √X / P + Q X / P²) L²`. -/
public lemma box_le {S : Finset ℕ} {P Q X L : ℝ} {M N : ℕ} {c d : ℕ → ℝ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ P ≤ p ∧ (p : ℝ) ≤ Q) (hP : 0 < P) (hQ : 1 ≤ Q)
    (hL : log Q ≤ L) (hM : (M : ℝ) ≤ Q ^ 2) (hN : (N : ℝ) ≤ Q ^ 2)
    (hMN : (M : ℝ) * N ≤ X) (hc : ∀ m ∈ Ioc 0 M, |c m| ≤ 1)
    (hd : ∀ n ∈ Ioc 0 N, |d n| ≤ L) :
    |box M N c d (errorWeight S)| ≤ (4 * Q ^ 2 / P * √X + Q * X / P ^ 2) * L ^ 2 := by
  have h₀ := (log_nonneg hQ).trans hL
  have hx : 0 ≤ X := le_trans (by positivity) hMN
  have hq := zero_le_one.trans hQ
  have hsum : box M N c d (errorWeight S) = ∑ p ∈ S, log p * box M N c d (delta p) := by
    simp only [box, errorWeight, mul_sum]
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun n _ ↦ by ring
  have hbound : ∀ p ∈ S, |log p * box M N c d (delta p)| ≤
      L * (√(variance p M c) * √(variance p N d) + X * L / P ^ 2) := by
    intro p hp
    obtain ⟨hpr, hpP, hpQ⟩ := hS _ hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
    rw [abs_mul, abs_of_nonneg (log_nonneg hp1)]
    refine mul_le_mul ((log_le_log (by positivity) hpQ).trans hL)
      ((box_delta_le hpr c d h₀ hc hd).trans (add_le_add le_rfl ?_)) (abs_nonneg _) h₀
    gcongr
  rw [hsum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hbound).trans ?_)
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hcs := Real.sum_sqrt_mul_sqrt_le S (fun p ↦ variance_nonneg p M c)
    (fun p ↦ variance_nonneg p N d)
  have hcm := (variance_le S P Q M c hS hP hQ hM).trans
    (mul_le_mul_of_nonneg_left (norm_sq_le M c hc) (by positivity))
  have hdn := (variance_le S P Q N d hS hP hQ hN).trans
    (mul_le_mul_of_nonneg_left (norm_sq_le N d hd) (by positivity))
  have hprod : √(∑ p ∈ S, variance p M c) * √(∑ p ∈ S, variance p N d) ≤
      4 * Q ^ 2 / P * √X * L := by
    rw [← Real.sqrt_mul (sum_nonneg fun p _ ↦ variance_nonneg p M c), Real.sqrt_le_iff]
    refine ⟨by positivity, (mul_le_mul hcm hdn (sum_nonneg fun p _ ↦ variance_nonneg p N d)
      (by positivity)).trans ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hx]
    convert mul_le_mul_of_nonneg_left hMN (show 0 ≤ (4 * Q ^ 2 / P) ^ 2 * L ^ 2 by positivity)
      using 1 <;> ring
  refine (mul_le_mul_of_nonneg_left (add_le_add (hcs.trans hprod)
    (mul_le_mul_of_nonneg_right (card_le hS hQ) (by positivity))) h₀).trans_eq ?_
  ring

end

end MetaMathlibExt.SmoothShiftedPrimes
