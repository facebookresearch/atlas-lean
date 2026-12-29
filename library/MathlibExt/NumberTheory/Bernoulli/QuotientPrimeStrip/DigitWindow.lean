/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ArcBounds
public import MathlibExt.NumberTheory.Bernoulli.DerivativeDenominator

/-!
# Two digits and the far tail

A prime between the square root of `n` (excluded) and `n` (included)
gives two digits. The digit-sum inequality is a closed lower bound
on the fractional part of `n/p`. The quotient determines a passing
prime, which bounds the contribution from primes above the strip.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset

open ArithmeticFunction MetaMathlibExt

/-- By `Nat.primeFactors_prod`, the prime factors of the large part
are exactly the primes `√n < p ≤ n` satisfying the digit-sum inequality. -/
theorem largePart_primeFactors (n : ℕ) :
    (bernoulliDiffDenominatorLargePart n).primeFactors =
      (range (n + 1)).filter fun p => p.Prime ∧ n < p ^ 2 ∧ p ≤ (p.digits n).sum := by
  unfold bernoulliDiffDenominatorLargePart
  exact Nat.primeFactors_prod (fun p h => (mem_filter.mp h).2.1)

variable {n p : ℕ}

/-- Subtract the natural quotient `n / p`, divided by `p` in the reals,
from one. In the two-digit range this uses the second digit. -/
def threshold (n p : ℕ) : ℝ := 1 - (n / p : ℕ) / (p : ℝ)

private lemma threshold_le_iff (n : ℕ) (hp : 0 < p) :
    threshold n p ≤ Int.fract ((n : ℝ) / p) ↔ p ≤ n % p + n / p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [threshold, Int.fract_div_natCast_eq_div_natCast_mod,
    sub_le_iff_le_add, ← add_div, le_div_iff₀ hp', one_mul]
  norm_cast

/-- On primes with `p ≤ n < p²`, the digit test is equivalent to
the fractional part reaching the threshold, including equality.
Use `Nat.digits_def'` and `Nat.digits_of_lt` to split the digits and
`Int.fract_div_natCast_eq_div_natCast_mod` to read the first digit. -/
theorem digit_test (h : p.Prime) (hpn : p ≤ n) (hs : n < p ^ 2) :
    p ≤ (p.digits n).sum ↔ threshold n p ≤ Int.fract ((n : ℝ) / p) := by
  have hq := (Nat.div_lt_iff_lt_mul h.pos).mpr (by simpa [sq] using hs : n < p * p)
  rw [Nat.digits_def' h.one_lt (h.pos.trans_le hpn), Nat.digits_of_lt _ _
    (Nat.div_pos hpn h.pos).ne' hq, List.sum_cons, List.sum_singleton, threshold_le_iff n h.pos]

/-- For each prime factor `p` of the large part at `n`, natural division recovers `p` from
the quotient `n / p` by `n / (n / p + 1) + 1 = p`. -/
theorem quotient_hit (hp : p ∈ (bernoulliDiffDenominatorLargePart n).primeFactors) :
    n / (n / p + 1) + 1 = p := by
  rw [largePart_primeFactors] at hp
  obtain ⟨hn, h, hs, hh⟩ := mem_filter.mp hp
  have hpn := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [digit_test h hpn hs, threshold_le_iff n h.pos] at hh
  have he := Nat.mod_add_div n p
  have h₀ := Nat.mod_lt n h.pos
  have hu : n / (n / p + 1) < p := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  have hl : k ≤ n / (n / p + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  omega

/-- The natural numbers above the natural floor of `X` and at most
that of `X L²`. For `X ≥ 0` this is the integer interval `(X,X L²]`. -/
def window (X L : ℝ) := Ioc ⌊X⌋₊ ⌊X * L ^ 2⌋₊

/-- Primes in a finite set that satisfy the fractional-part test. -/
def hits (n : ℕ) (s : Finset ℕ) :=
  (s.filter Nat.Prime).filter (fun p => threshold n p ≤ Int.fract ((n : ℝ) / p))

variable {X L : ℝ} {R : ℕ}

/-- With nonnegative lower endpoint, `window` satisfies both strip bounds. -/
theorem window_strip (hx : 0 ≤ X) (L : ℝ) : Strip X L (window X L) := by
  refine ⟨by unfold window; rw [coe_Ioc]; infer_instance, ?_⟩
  intro p hp
  rw [window, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by positivity)] at hp
  exact hp

private lemma in_window (a : Scale X L R) (hn : X ^ 2 = n) (hp : p ∈ window X L) :
    p ≤ n ∧ n < p ^ 2 := by
  have hl : 1 ≤ L := by linarith [a.low]
  have hx := hl.trans (a.le_width.trans a.width_le)
  have hX : 0 ≤ X := by linarith
  have hL := (pow_le_pow_right₀ hl (by decide : 2 ≤ 200)).trans a.power_le
  obtain ⟨h₁, h₂⟩ := (window_strip hX L).bounds p hp
  have he : (p : ℝ) ≤ n := h₂.trans (by rw [← hn, sq X]; gcongr)
  have ht : (n : ℝ) < (p : ℝ) ^ 2 := by rw [← hn]; gcongr
  exact_mod_cast And.intro he ht

private lemma hits_eq (a : Scale X L R) (hn : X ^ 2 = n) :
    hits n (window X L) = (bernoulliDiffDenominatorLargePart n).primeFactors ∩ window X L := by
  rw [largePart_primeFactors]
  ext p
  by_cases hp : p ∈ window X L
  · obtain ⟨h₁, h₂⟩ := in_window a hn hp
    by_cases h : p.Prime
    · simp [hits, hp, h, digit_test h h₁ h₂, h₂, Nat.lt_succ_of_le h₁]
    simp [hits, h]
  simp [hits, hp]

/-- For `X² = n` under the scale assumptions the number of distinct
factors omitted by the strip is at most `X/L²`. The injection maps
each omitted prime to its positive quotient. -/
theorem Scale.omitted (a : Scale X L R) (hn : X ^ 2 = n) :
    |(cardDistinctFactors (bernoulliDiffDenominatorLargePart n) : ℝ) -
      (hits n (window X L)).card| ≤ X / L ^ 2 := by
  have hl : 0 < L := by linarith [a.low]
  have hx := hl.trans_le (a.le_width.trans a.width_le)
  let good := (bernoulliDiffDenominatorLargePart n).primeFactors
  have hsub : hits n (window X L) ⊆ good := by rw [hits_eq a hn]; exact inter_subset_left
  let v := good \ hits n (window X L)
  have hm : Set.MapsTo (fun p => n / p) (v : Set ℕ) (Icc 1 ⌊X / L ^ 2⌋₊ : Finset ℕ) := by
    intro p hp
    obtain ⟨hsel, hnot⟩ := mem_sdiff.mp hp
    rw [hits_eq a hn, mem_inter] at hnot
    have hfilter := hsel
    unfold good at hfilter
    rw [largePart_primeFactors] at hfilter
    obtain ⟨hpn, hprime, hs, _⟩ := mem_filter.mp hfilter
    have h₁ := Nat.le_of_lt_succ (mem_range.mp hpn)
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
    have hX : X < (p : ℝ) := (sq_lt_sq₀ hx.le hp₀.le).mp (by rw [hn]; exact_mod_cast hs)
    have he : X * L ^ 2 < p := lt_of_not_ge fun h =>
      hnot ⟨hsel, mem_Ioc.mpr ⟨(Nat.floor_lt hx.le).mpr hX, Nat.le_floor h⟩⟩
    refine mem_Icc.mpr ⟨Nat.div_pos h₁ hprime.pos, Nat.le_floor ?_⟩
    have hdiv : (p : ℝ) * (n / p : ℕ) ≤ n := by exact_mod_cast Nat.mul_div_le n p
    rw [← hn] at hdiv
    apply le_of_mul_le_mul_left _ hp₀
    refine hdiv.trans ?_
    calc
      X ^ 2 = X * L ^ 2 * (X / L ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  have hi : Set.InjOn (fun p => n / p) (v : Set ℕ) := by
    intro p hp q hq he
    have h₁ := quotient_hit (mem_sdiff.mp hp).1
    have h₂ := quotient_hit (mem_sdiff.mp hq).1
    rw [← h₁, ← h₂, show n / p = n / q from he]
  have hcard := card_le_card_of_injOn _ hm hi
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hs : (v.card : ℝ) + (hits n (window X L)).card = good.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  rw [cardDistinctFactors_eq_card_primeFactors]
  change |(good.card : ℝ) - _| ≤ _
  rw [← hs, add_sub_cancel_right, abs_of_nonneg (by positivity)]
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))


/-- Under the scale assumptions with `X² = n`, the digit threshold
lies strictly between zero and one at every integer in the strip. -/
theorem Scale.threshold_mem (a : Scale X L R) (hn : X ^ 2 = n) (hp : p ∈ window X L) :
    threshold n p ∈ Set.Ioo 0 1 := by
  obtain ⟨h₁, h₂⟩ := in_window a hn hp
  have h₀ : 0 < p := (Nat.zero_le _).trans_lt (mem_Ioc.mp hp).1
  have h₃ : n / p < p := (Nat.div_lt_iff_lt_mul h₀).mpr (by simpa [sq] using h₂)
  have h₄ : 0 < n / p := Nat.div_pos h₁ h₀
  have hp₀ : 0 < (p : ℝ) := by exact_mod_cast h₀
  unfold threshold
  exact ⟨sub_pos.mpr ((div_lt_one hp₀).mpr (by exact_mod_cast h₃)),
    sub_lt_self _ (by positivity)⟩

end MathlibExt.NumberTheory.QuotientPrimeStrip
