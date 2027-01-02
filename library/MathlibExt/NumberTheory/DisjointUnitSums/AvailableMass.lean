/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.HarmonicMass
import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Resolution.Valuations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Harmonic mass remaining after the exclusions

For `N, Y > 0` and each prime at most `N`, take the first power above
`Y`. If `N < (Y+1)²`, the sets of positive multiples of these powers up to
`N` are disjoint. Their counts bound the sum of the reciprocals of the
powers by two. When also `N < (Y+1)(X+1)`, each such multiple uses a
cofactor at most `X`.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted
  renaming unitFractionSum → weight
open Finset
open scoped Pointwise

variable {N Y X n p : ℕ} {R : Finset ℕ}

private def firstPower (Y p : ℕ) := p ^ (p.log Y + 1)

/-- For prime `p`, the power at exponent `p.log Y + 1` exceeds `Y` by
`Nat.lt_pow_succ_log_self`. -/
private theorem first_gt (Y : ℕ) (hp : p.Prime) : Y < firstPower Y p :=
  Nat.lt_pow_succ_log_self hp.one_lt Y

private theorem count_multiples (hn : N < (Y + 1) ^ 2) :
    ∑ p ∈ N.primesLE, N / firstPower Y p ≤ N := by
  let M (p : ℕ) := (Icc 1 (N / firstPower Y p)).image (firstPower Y p * ·)
  have mem {p x} (hp : p ∈ N.primesLE) (hx : x ∈ M p) :
      (0 < x ∧ x ≤ N) ∧ firstPower Y p ∣ x := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨hk₀, hk⟩ := mem_Icc.mp hk
    have hq := (Nat.zero_le Y).trans_lt (first_gt Y (Nat.prime_of_mem_primesLE hp))
    exact ⟨⟨Nat.mul_pos hq hk₀, (Nat.mul_le_mul_left _ hk).trans (Nat.mul_div_le _ _)⟩,
      dvd_mul_right _ _⟩
  have hd : (↑N.primesLE : Set ℕ).PairwiseDisjoint M := by
    intro p hp q hq he
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨⟨hx₀, hxN⟩, hd⟩ := mem hp hx
    have h₁ := Nat.prime_of_mem_primesLE hp
    have h₂ := Nat.prime_of_mem_primesLE hq
    have hc : (firstPower Y p).Coprime (firstPower Y q) :=
      ((Nat.coprime_primes h₁ h₂).mpr he).pow _ _
    have hu := (Nat.le_of_dvd hx₀ (hc.mul_dvd_of_dvd_of_dvd hd (mem hq hx').2)).trans hxN
    rw [sq] at hn
    exact hn.not_ge ((Nat.mul_le_mul (first_gt Y h₁) (first_gt Y h₂)).trans hu)
  have hs : N.primesLE.biUnion M ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
    exact mem_Icc.mpr (mem hp hx).1
  have hc := card_le_card hs
  rw [card_biUnion hd] at hc
  have hcard (p) (hp : p ∈ N.primesLE) : (M p).card = N / firstPower Y p := by
    have h := (Nat.zero_le Y).trans_lt (first_gt Y (Nat.prime_of_mem_primesLE hp))
    simp [M, card_image_of_injective _ (mul_right_injective₀ h.ne')]
  simpa using (le_trans (sum_congr rfl hcard).symm.le hc)

private theorem power_weight (hN : 0 < N) (hn : N < (Y + 1) ^ 2) :
    weight (N.primesLE.image (firstPower Y)) ≤ 2 := by
  have hp : N.primesLE.card ≤ N := by
    simpa using card_le_card (show N.primesLE ⊆ Icc 1 N from fun p h =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos, Nat.le_of_mem_primesLE h⟩)
  simp only [weight, one_div]
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hN)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ N.primesLE, ((N / firstPower Y p + 1 : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have h := (Nat.zero_le Y).trans_lt (first_gt Y (Nat.prime_of_mem_primesLE hp))
      rw [← div_eq_mul_inv, div_le_iff₀' (by positivity)]
      exact_mod_cast (Nat.lt_mul_div_succ N h).le
    _ ≤ _ := by
      rw [← Nat.cast_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      exact_mod_cast (show (∑ p ∈ N.primesLE, N / firstPower Y p) + N.primesLE.card ≤ N * 2 by
        have := count_multiples hn
        omega)

/-- The positive integers at most `N` and strictly above `X` with no divisor in `R` and with every
prime power divisor, including exponent zero, at most `Y`. -/
def stock (R : Finset ℕ) (X Y N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun n => X < n ∧ Free R n ∧ Smooth Y n

/-- By `Finset.mem_filter` and `Finset.mem_Icc`, the stock consists of the integers in
`[1, N]` above `X`, free of divisors in `R`, whose prime power divisors (including
exponent zero) are at most `Y`. -/
theorem mem_stock : n ∈ stock R X Y N ↔
    (1 ≤ n ∧ n ≤ N) ∧ X < n ∧ Free R n ∧ Smooth Y n := by
  classical
  rw [stock, mem_filter, mem_Icc]

private theorem bad_power (hy : 0 < Y) (hxy : N < (Y + 1) * (X + 1))
    (h : n ∈ Icc 1 N) (hs : ¬Smooth Y n) :
    n ∈ N.primesLE.image (firstPower Y) * Icc 1 X := by
  unfold Smooth at hs
  push Not at hs
  obtain ⟨p, a, hp, hd, ha⟩ := hs
  have hpa : p.log Y < a := lt_of_not_ge (mt (Nat.le_log_iff_pow_le hp.one_lt hy.ne').mp ha.not_ge)
  have hd' : firstPower Y p ∣ n := (pow_dvd_pow p hpa).trans hd
  obtain ⟨hn, hN⟩ := mem_Icc.mp h
  have hpN : p ∈ N.primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd hn ((dvd_pow_self p (by omega : a ≠ 0)).trans hd)).trans hN, hp⟩
  obtain ⟨k, rfl⟩ := hd'
  have hk : k ≤ X := by
    by_contra! hh
    exact hxy.not_ge ((Nat.mul_le_mul (first_gt Y hp) hh).trans hN)
  exact mul_mem_mul (mem_image_of_mem _ hpN) (mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hn, hk⟩)

/-- Suppose `N, Y > 0`, `N < (Y+1)²`, and `N < (Y+1)(X+1)`.
From the positive integers up to `N` remove those at most `X`, multiples
of elements of `R`, and multiples of prime powers above `Y`. The harmonic
mass lost is at most three times the harmonic number at `X` plus the
reciprocal sum of `R` (with `1/0 = 0`) times the harmonic number at `N`. -/
theorem stock_bound (R : Finset ℕ) (hN : 0 < N) (hy : 0 < Y) (hn : N < (Y + 1) ^ 2)
    (hxy : N < (Y + 1) * (X + 1)) :
    (harmonic N : ℝ) ≤ weight (stock R X Y N) + 3 * harmonic X + weight R * harmonic N := by
  let F := (Icc 1 N).filter fun n => ¬Free R n
  let A := N.primesLE.image (firstPower Y)
  have hF : weight F ≤ weight R * harmonic N := by
    apply weight_multiples (filter_subset _ _)
    intro n hn
    have h := (mem_filter.mp hn).2
    unfold Free at h
    push Not at h
    exact h
  have hs : Icc 1 N ⊆ stock R X Y N ∪ Icc 1 X ∪ (A * Icc 1 X) ∪ F := by
    intro n hn
    by_cases hf : Free R n
    · refine mem_union_left _ ?_
      by_cases h : Smooth Y n
      · refine mem_union_left _ ?_
        rcases lt_or_ge X n with hx | hx
        · exact mem_union_left _ (mem_stock.mpr ⟨mem_Icc.mp hn, hx, hf, h⟩)
        exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, hx⟩)
      exact mem_union_right _ (bad_power hy hxy hn h)
    exact mem_union_right _ (mem_filter.mpr ⟨hn, hf⟩)
  have combine (S U : Finset ℕ) : weight (S ∪ U) ≤ weight S + weight U := by
    simpa [weight, DuffinSchaeffer.SecondMoment.recipSum] using
      DuffinSchaeffer.SecondMoment.recipSum_union_le 0 S U
  have h : weight (Icc 1 N) ≤ weight (stock R X Y N ∪ Icc 1 X ∪ (A * Icc 1 X)) + weight F :=
    (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / n) hs
      (fun _ _ _ => by positivity)).trans (combine _ _)
  have h' := (weight_mul_le A (Icc 1 X)).trans
    (mul_le_mul_of_nonneg_right (power_weight hN hn) (by unfold weight; positivity))
  have hi (m : ℕ) : weight (Icc 1 m) = harmonic m := by
    simp [weight, harmonic_eq_sum_Icc, one_div]
  rw [← hi N, ← hi X] at *
  linarith only [h, h', hF, combine (stock R X Y N) (Icc 1 X),
    combine (stock R X Y N ∪ Icc 1 X) (A * Icc 1 X)]

end MathlibExt.NumberTheory.DisjointUnitSums
