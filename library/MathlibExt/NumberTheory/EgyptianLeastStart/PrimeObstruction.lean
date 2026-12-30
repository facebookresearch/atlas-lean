/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EgyptianLeastStart.OddDescent
public import MathlibExt.NumberTheory.EgyptianLeastStart.CommonMultiple

/-!
# A necessary condition at a prime first denominator

For a finite set with least element a prime `p`, maximum at most `N`, and reciprocal
sum one, clear the multiples of `p` separately from the other terms. The cleared
contribution of the multiples is a positive integer divisible by `p` and at most
`h * lcm(1,…,h)` for `h = ⌊N/p⌋`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.EgyptianLeastStart

open Finset

variable {p D N : ℕ} {s : Finset ℕ}

private lemma cleared_dvd (hp : p.Prime) (he : ∑ n ∈ s, (1 : ℚ) / n = 1)
    (hd : ∀ n ∈ s, p ∣ n → n ∣ p * D) :
    p ∣ ∑ n ∈ s with p ∣ n, p * D / n := by
  let a := s.filter fun n => p ∣ n
  let b := s.filter fun n => ¬p ∣ n
  let B := ∏ n ∈ b, n
  have hB : ¬p ∣ B := by
    intro h
    obtain ⟨n, hn, hpn⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    exact (mem_filter.mp hn).2 hpn
  have ha := clear_sum (s := a) (M := p * D) fun n hn =>
    hd n (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have hb := clear_sum (s := b) (M := B) fun n hn => dvd_prod_of_mem id hn
  rw [← Nat.cast_sum, Int.cast_natCast] at ha hb
  have hsum : (∑ n ∈ a, (1 : ℚ) / n) + ∑ n ∈ b, (1 : ℚ) / n = 1 :=
    (sum_filter_add_sum_filter_not s (fun n => p ∣ n) _).trans he
  have hnat : B * (∑ n ∈ a, p * D / n) + (p * D) * (∑ n ∈ b, B / n) = B * (p * D) := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_add, Nat.cast_mul B, Nat.cast_mul (p * D), Nat.cast_mul B, ← ha, ← hb,
      ← mul_assoc, ← mul_assoc, mul_comm (↑(p * D) : ℚ) (B : ℚ), ← mul_add, hsum, mul_one]
  apply (hp.dvd_mul.mp (show p ∣ B * (∑ n ∈ a, p * D / n) from ?_)).resolve_left hB
  rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right p D) (∑ n ∈ b, B / n)), hnat]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- If a prime `p` is the least member of a finite set of denominators at most `N`
with reciprocal sum one, then `p ≤ h * lcm(1,…,h)` for `h = ⌊N/p⌋`. The count of
possible multiples uses `Nat.Ioc_filter_dvd_card_eq_div`. -/
theorem prime_obstruction (hp : p.Prime) (hps : p ∈ s)
    (hs : ∀ n ∈ s, p ≤ n ∧ n ≤ N) (he : ∑ n ∈ s, (1 : ℚ) / n = 1) :
    p ≤ N / p * Nat.lcmUpto (N / p) := by
  let D := Nat.lcmUpto (N / p)
  let a := s.filter fun n => p ∣ n
  have hd (n : ℕ) (hn : n ∈ s) (hpn : p ∣ n) : n ∣ p * D := by
    obtain ⟨m, rfl⟩ := hpn
    have hm := (hs _ hn).1
    have hm' : 0 < m := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [mul_zero] at hm
      exact hp.pos.not_ge hm)
    have hle : m ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr
      ((mul_comm _ _).trans_le (hs _ hn).2)
    exact mul_dvd_mul_left _ (dvd_lcmUpto hm' hle)
  have hcard : #a ≤ N / p := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_le_card fun n hn => ?_
    obtain ⟨h, hd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos.trans_le (hs n h).1, (hs n h).2⟩, hd⟩
  have hpos : 0 < ∑ n ∈ a, p * D / n := by
    refine sum_pos ?_ ⟨p, mem_filter.mpr ⟨hps, dvd_refl _⟩⟩
    intro n hn
    obtain ⟨h, hpn⟩ := mem_filter.mp hn
    exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hp.pos (Nat.lcmUpto_pos _)) (hd n h hpn))
      (hp.pos.trans_le (hs n h).1)
  calc
    p ≤ ∑ n ∈ a, p * D / n := Nat.le_of_dvd hpos (cleared_dvd hp he hd)
    _ ≤ #a • D := by
      refine sum_le_card_nsmul _ _ _ fun n hn => ?_
      have h := Nat.div_le_div_left (a := p * D) (hs n (mem_filter.mp hn).1).1 hp.pos
      rwa [Nat.mul_div_cancel_left _ hp.pos] at h
    _ ≤ _ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard

end MathlibExt.NumberTheory.EgyptianLeastStart
