/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RothAuxiliary

import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic

/-!
# Exceptional positions below half the length

The scaled root divided by a power of ten approximates a fixed real algebraic
number. A denominator dividing a power of ten admits one of three distributions
of a total divisibility weight of 2/3 between the primes two and five.
-/

noncomputable section

open Finset MathlibExt.NumberTheory.RothAuxiliary

namespace MathlibExt.NumberTheory.NearRepdigit

private lemma split_weight {X Y d : ℕ} (hd : 0 < d) (h : X * Y = d) :
    ∃ k : Fin 3, d ^ k.val ≤ X ^ 3 ∧ d ^ (2 - k.val) ≤ Y ^ 3 := by
  have he : X ^ 3 * Y ^ 3 = d ^ 3 := by rw [← mul_pow, h]
  have hx : 0 < X := Nat.pos_of_mul_pos_right (h.symm ▸ hd)
  have hy : 0 < Y := Nat.pos_of_mul_pos_left (h.symm ▸ hd)
  by_cases ht : d ^ 2 ≤ X ^ 3
  · exact ⟨2, ht, by simpa using Nat.one_le_pow 3 Y hy⟩
  have ht' : d ≤ Y ^ 3 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < d ^ 2)
    rw [← pow_succ, ← he]
    exact Nat.mul_le_mul_right _ (le_of_not_ge ht)
  by_cases ht'' : d ≤ X ^ 3
  · exact ⟨1, by simpa, by simpa⟩
  refine ⟨0, by simpa using Nat.one_le_pow 3 X hx, ?_⟩
  change d ^ 2 ≤ Y ^ 3
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← pow_succ', ← he]
  exact Nat.mul_le_mul_right _ (le_of_not_ge ht'')

private lemma third_weight {d X k : ℕ} (h : d ^ k ≤ X ^ 3) :
    (d : ℝ) ^ ((k : ℝ) / 3) ≤ X := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show (k : ℝ) / 3 * (↑(3 : ℕ) : ℝ) = k by
    push_cast; ring, Real.rpow_natCast]
  exact_mod_cast h

/-- Apply `finite_of_divisible_approximations` to real algebraic α with exponent
17/12 and reduced denominator dividing some power of ten. -/
private lemma finite_decimal_approximations {α : ℝ} (hα : IsAlgebraic ℚ α) :
    Set.Finite {q : ℚ | |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ (17 / 12 : ℝ) ∧
      ∃ t : ℕ, q.den ∣ 10 ^ t} := by
  let p : Fin 2 → ℕ := ![2, 5]
  let ν (k : Fin 3) : Fin 2 → ℝ := ![(k.val : ℝ) / 3, ((2 - k.val : ℕ) : ℝ) / 3]
  have hs (k : Fin 3) : ∑ i, ((0 : ℝ) + ν k i) = 2 / 3 := by
    rw [Fin.sum_univ_two]
    simp [ν, Nat.cast_sub (by omega : k.val ≤ 2)]
    ring
  have hf (k : Fin 3) := finite_of_divisible_approximations α hα (1 / 12)
    (by norm_num) (by norm_num) univ p (fun _ ↦ 0) (ν k) (fun _ _ ↦ le_rfl)
    (by intro i _; fin_cases i <;> dsimp [ν] <;> positivity) (by rw [hs]; norm_num)
  apply (Set.finite_iUnion hf).subset
  rintro q ⟨he, t, ht⟩
  rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow] at ht
  obtain ⟨X, Y, hx, hy, hd⟩ := Nat.dvd_mul.mp ht
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨b, _, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hy
  obtain ⟨k, h₁, h₂⟩ := split_weight q.den_pos hd
  refine Set.mem_iUnion.mpr ⟨k, ?_, (fun _ ↦ 0), ![a, b], ?_, ?_, ?_⟩
  · rw [hs, show (2 : ℝ) + 1 / 12 - 2 / 3 = 17 / 12 by norm_num]
    exact he
  · simp
  · simpa [Fin.prod_univ_two, p] using dvd_of_eq hd
  · intro i _
    refine ⟨by simp, ?_⟩
    fin_cases i
    · simpa [ν, p] using third_weight h₁
    · simpa [ν, p] using third_weight h₂

private lemma good_approximation {α K : ℝ} {q : ℚ} {t u : ℕ} (hd : q.den ∣ 10 ^ t)
    (hu : 3 * t ≤ 2 * u) (hk : K ^ 12 < (10 : ℝ) ^ t)
    (he : |α - (q : ℝ)| * 10 ^ u ≤ K) :
    |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ (17 / 12 : ℝ) := by
  have hq : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [lt_div_iff₀ (by positivity)]
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 12 ≠ 0)).mp
  rw [one_pow, mul_pow, ← Real.rpow_mul_natCast hq.le,
    show (17 / 12 : ℝ) * (↑(12 : ℕ) : ℝ) = (↑(17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (10 : ℝ) ^ t)
  rw [one_mul, mul_assoc]
  apply lt_of_le_of_lt _ hk
  apply le_trans _ (pow_le_pow_left₀ (by positivity) he 12)
  rw [mul_pow, ← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hq' : (q.den : ℝ) ≤ 10 ^ t := by exact_mod_cast Nat.le_of_dvd (by positivity) hd
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le hq' 17) (by positivity))
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

-- Finiteness of approximants bounds the scaling exponent only when the
-- error is nonzero. This is where the excluded exact equality matters.
private lemma bounded_scale {α : ℝ} (hα : IsAlgebraic ℚ α) (K : ℝ) :
    ∃ T : ℕ, ∀ (q : ℚ) (t u : ℕ), q.den ∣ 10 ^ t → 3 * t ≤ 2 * u →
      0 < |α - (q : ℝ)| → |α - (q : ℝ)| * 10 ^ u ≤ K → t < T := by
  obtain ⟨M, hM⟩ := ((finite_decimal_approximations hα).image
    (fun q : ℚ ↦ K / |α - (q : ℝ)|)).bddAbove
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (max (K ^ 12) M) (by norm_num : (1 : ℝ) < 10)
  refine ⟨T, ?_⟩
  intro q t u hd hu hq he
  by_contra! ht
  have hpow := hT.trans_le (pow_le_pow_right₀ (by norm_num) ht)
  have hg := good_approximation hd hu ((le_max_left _ _).trans_lt hpow) he
  have hq' : K / |α - (q : ℝ)| ≤ M := hM ⟨q, ⟨hg, t, hd⟩, rfl⟩
  have hle : (10 : ℝ) ^ u ≤ K / |α - (q : ℝ)| :=
    (le_div_iff₀ hq).mpr (by rwa [mul_comm])
  exact ((le_max_right _ _).trans_lt hpow).not_ge
    ((pow_le_pow_right₀ (by norm_num) (by omega : t ≤ u)).trans (hle.trans hq'))

private lemma root_error {α q : ℝ} {l : ℕ} (ha : 1 ≤ α) (hq : 0 ≤ q) (hl : 0 < l) :
    |α - q| ≤ |q ^ l - α ^ l| := by
  let S := ∑ i ∈ range l, q ^ i * α ^ (l - 1 - i)
  have ha' : 0 < α := zero_lt_one.trans_le ha
  have hs : 1 ≤ S := by
    apply le_trans _ (single_le_sum (f := fun i ↦ q ^ i * α ^ (l - 1 - i))
      (fun _ _ ↦ by positivity) (mem_range.mpr hl))
    simpa using one_le_pow₀ (n := l - 1) ha
  rw [← geom_sum₂_mul, abs_mul, abs_sub_comm]
  exact le_mul_of_one_le_left (abs_nonneg _) (hs.trans (le_abs_self S))

private lemma nonzero_correction {c d : ℕ} (hc : 0 < c) (hd : d < 10) (n : ℕ) :
    9 * ((d : ℝ) - c) * 10 ^ n - c ≠ 0 := by
  have hp : (1 : ℝ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
  rcases le_or_gt d c with h | h
  · have h' : (d : ℝ) ≤ c := by exact_mod_cast h
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (zero_le_one.trans hp)
    exact ne_of_lt (by linarith)
  · have h' : (c : ℝ) + 1 ≤ d := by exact_mod_cast h
    have hc' : (c : ℝ) < 9 := by exact_mod_cast (by omega : c < 9)
    have hle := mul_le_mul_of_nonneg_right (show 1 ≤ (d : ℝ) - c by linarith)
      (zero_le_one.trans hp)
    exact ne_of_gt (by linarith)

private lemma error_bound {l c d m n x t s : ℕ} {α : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hd : d < 10) (hn : n ≤ m) (hm : m = l * t + s)
    (ha : 1 ≤ α) (ha' : α ^ l = 9 ^ (l - 1) * c * 10 ^ s)
    (he : 9 * (x : ℤ) ^ l + c = c * 10 ^ m + 9 * ((d : ℤ) - c) * 10 ^ n) :
    let q : ℚ := 9 * x / 10 ^ t
    0 < |α - (q : ℝ)| ∧ |α - (q : ℝ)| * 10 ^ (m - n) ≤
      9 ^ (l - 1) * (9 * |(d : ℝ) - c| + c) * 10 ^ s := by
  intro q
  have hq : (q : ℝ) = 9 * x / (10 : ℝ) ^ t := by simp [q]
  have he' : 9 * (x : ℝ) ^ l + c = c * 10 ^ m + 9 * ((d : ℝ) - c) * 10 ^ n := by
    exact_mod_cast he
  have heq : ((q : ℝ) ^ l - α ^ l) * 10 ^ m =
      9 ^ (l - 1) * (9 * ((d : ℝ) - c) * 10 ^ n - c) * 10 ^ s := by
    have hpow : (10 : ℝ) ^ m = (10 ^ t) ^ l * 10 ^ s := by
      rw [hm, pow_add, mul_comm l, pow_mul]
    have h9 : (9 : ℝ) ^ l = 9 * 9 ^ (l - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hl]
    rw [hq, ha', div_pow, mul_pow, h9, sub_mul, hpow, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    rw [hpow] at he'
    linear_combination 9 ^ (l - 1) * (10 : ℝ) ^ s * he'
  constructor
  · apply abs_pos.mpr
    intro heq'
    rw [sub_eq_zero.mp heq', sub_self, zero_mul] at heq
    exact (mul_ne_zero (mul_ne_zero (by positivity) (nonzero_correction hc hd n))
      (by positivity)) heq.symm
  have hle : |9 * ((d : ℝ) - c) * 10 ^ n - c| ≤ (9 * |(d : ℝ) - c| + c) * 10 ^ n := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9),
      abs_of_pos (by positivity : (0 : ℝ) < 10 ^ n), abs_of_nonneg (show (0 : ℝ) ≤ c by positivity),
      add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 10 ^ n)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
  apply (mul_le_mul_of_nonneg_right (root_error ha (show 0 ≤ (q : ℝ) by rw [hq]; positivity) hl)
    (by positivity : 0 ≤ (10 : ℝ) ^ m)).trans
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 10 ^ m), ← abs_mul, heq,
    abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 9 ^ (l - 1)),
    abs_of_pos (by positivity : (0 : ℝ) < 10 ^ s)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ (9 : ℝ) ^ (l - 1))) (by positivity : 0 ≤ (10 : ℝ) ^ s)).trans
  exact le_of_eq (by ring)

private lemma finite_remainder {l c d : ℕ} (hl : 3 ≤ l) (hc : 0 < c) (hd : d < 10)
    (s : Fin l) :
    Set.Finite {x : ℕ | ∃ m n : ℕ, m % l = s.val ∧ n + n < m ∧ x ^ l < 10 ^ m ∧
      9 * (x : ℤ) ^ l + c = c * 10 ^ m + 9 * ((d : ℤ) - c) * 10 ^ n} := by
  let A := 9 ^ (l - 1) * c * 10 ^ s.val
  let α := (A : ℝ) ^ (l : ℝ)⁻¹
  have hl' : 0 < l := by omega
  have ha : 1 ≤ α := Real.one_le_rpow (by exact_mod_cast
    (show 0 < A by unfold A; positivity)) (by positivity)
  have ha' : α ^ l = (A : ℝ) := Real.rpow_inv_natCast_pow (by positivity) hl'.ne'
  have halg : IsAlgebraic ℚ α := IsAlgebraic.of_pow hl' (ha'.symm ▸ isAlgebraic_natCast A)
  let K := (9 : ℝ) ^ (l - 1) * (9 * |(d : ℝ) - c| + c) * 10 ^ s.val
  obtain ⟨T, hT⟩ := bounded_scale halg K
  apply (Set.finite_Iio (10 ^ (l * T + s.val))).subset
  rintro x ⟨m, n, hs, hn, hx, he⟩
  let t := m / l
  have hm : m = l * t + s.val := by rw [← hs, Nat.div_add_mod]
  have hu : 3 * t ≤ 2 * (m - n) := by
    have ht := Nat.mul_le_mul_right t hl
    omega
  let q : ℚ := 9 * x / 10 ^ t
  have hden : q.den ∣ 10 ^ t := by
    have h := Rat.den_dvd (9 * x) (10 ^ t)
    rw [Rat.divInt_eq_div] at h
    push_cast at h
    unfold q
    exact_mod_cast h
  have hα : α ^ l = 9 ^ (l - 1) * c * 10 ^ s.val := by rw [ha']; unfold A; push_cast; rfl
  obtain ⟨hpos, hle⟩ := error_bound hl' hc hd (by omega : n ≤ m) hm ha hα he
  have ht := hT q t (m - n) hden hu hpos hle
  have hm' : m ≤ l * T + s.val := by rw [hm]; exact Nat.add_le_add_right (by gcongr) _
  exact ((Nat.le_self_pow hl'.ne' x).trans_lt hx).trans_le
    (Nat.pow_le_pow_right (by decide) hm')

/-- For l ≥ 3, positive natural c and digit d < 10, only finitely many natural
roots x satisfy 9x^l + c = c·10^m + 9(d − c)10^n with 2n < m and x^l < 10^m
for some m and n. The difference d − c is taken in the integers. -/
public theorem finite_small_positions {l c d : ℕ} (hl : 3 ≤ l) (hc : 0 < c) (hd : d < 10) :
    Set.Finite {x : ℕ | ∃ m n : ℕ, n + n < m ∧ x ^ l < 10 ^ m ∧
      9 * (x : ℤ) ^ l + c = c * 10 ^ m + 9 * ((d : ℤ) - c) * 10 ^ n} := by
  apply (Set.finite_iUnion (finite_remainder hl hc hd)).subset
  rintro x ⟨m, n, hn, hx, he⟩
  exact Set.mem_iUnion.mpr ⟨⟨m % l, Nat.mod_lt _ (by omega)⟩, m, n, rfl, hn, hx, he⟩

end MathlibExt.NumberTheory.NearRepdigit
