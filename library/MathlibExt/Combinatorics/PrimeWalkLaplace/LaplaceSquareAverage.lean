/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Nat.Totient
import MathlibExt.Data.Finset.PeriodicCount
import MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues.Sieve
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Tactic

/-!
# Additive characters on squares of units

For every positive modulus, differencing on the multiples of a divisor bounds the quadratic
sum there by the square root of twice the modulus, when the coefficient is a unit.
Inclusion-exclusion then gives a uniform decay estimate for the average over units.
-/

open Finset
open scoped ComplexConjugate

namespace MathlibExt.Combinatorics.PrimeWalk

variable {q d : ℕ} [NeZero q]

private def multiples (q : ℕ) [NeZero q] (d : ℕ) : Finset (ZMod q) :=
  univ.filter fun x => d ∣ x.val

private lemma sum_translate (hd : d ∣ q) {x : ZMod q} (hx : x ∈ multiples q d)
    (f : ZMod q → ℂ) :
    ∑ y ∈ multiples q d, f (y + x) = ∑ y ∈ multiples q d, f y := by
  apply sum_equiv (Equiv.addRight x) _ (fun _ _ => rfl)
  intro y
  change _ ↔ y + x ∈ _
  simp only [multiples, mem_filter, mem_univ, true_and, ZMod.val_add, Nat.dvd_mod_iff hd] at hx ⊢
  exact Nat.dvd_add_iff_left hx

private lemma norm_sq_shift (hd : d ∣ q) (f : ZMod q → ℂ) :
    ‖∑ x ∈ multiples q d, f x‖ ^ 2 =
      ‖∑ h ∈ multiples q d, ∑ y ∈ multiples q d, f (y + h) * conj (f y)‖ := by
  rw [sum_comm]
  have H (y : ZMod q) (hy : y ∈ multiples q d) :
      ∑ h ∈ multiples q d, f (y + h) * conj (f y) =
        (∑ x ∈ multiples q d, f x) * conj (f y) := by
    simp_rw [add_comm y, ← sum_mul, sum_translate hd hy]
  rw [sum_congr rfl H, ← mul_sum, ← map_sum, norm_mul, Complex.norm_conj, sq]

private lemma shift_vanishes (hd : d ∣ q) {a h : ZMod q} (ha : IsUnit a)
    (hh : ¬q ∣ 2 * d * h.val) :
    ∑ y ∈ multiples q d, ZMod.stdAddChar (a * (y + h) ^ 2) *
      conj (ZMod.stdAddChar (a * y ^ 2)) = 0 := by
  let f (y : ZMod q) := ZMod.stdAddChar (a * (y + h) ^ 2) *
    conj (ZMod.stdAddChar (a * y ^ 2))
  have step (y : ZMod q) : f (y + d) = ZMod.stdAddChar (a * (2 * (d : ZMod q) * h)) * f y := by
    simp only [f, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hd' : (d : ZMod q) ∈ multiples q d := by
    simp [multiples, ZMod.val_natCast, Nat.dvd_mod_iff hd]
  have e := sum_translate hd hd' f
  simp_rw [step, ← mul_sum] at e
  by_contra ne
  have he := (mul_eq_right₀ ne).mp e
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at he
  have hz := ha.mul_right_eq_zero.mp (ZMod.injective_stdAddChar he)
  exact hh ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rwa [ZMod.natCast_zmod_val]))

private lemma card_shifts (hd : d ∣ q) :
    #{h ∈ multiples q d | q ∣ 2 * d * h.val} ≤ 2 * d := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  apply le_trans _ (card_range (2 * d)).le
  apply card_le_card_of_injOn (fun h : ZMod q => 2 * d * h.val / q)
  · intro h _
    rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul (NeZero.pos q)]
    exact Nat.mul_lt_mul_of_pos_left h.val_lt (by omega)
  intro x hx y hy e
  have he : 2 * d * x.val / q = 2 * d * y.val / q := e
  apply ZMod.val_injective q
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * d)
  rw [← Nat.div_mul_cancel (mem_filter.mp hx).2, he, Nat.div_mul_cancel (mem_filter.mp hy).2]

/-- For a divisor `d` of the positive modulus `q`, there are at most `q / d` multiples
of `d` among the residues, by `Finset.card_filter_multiples`. -/
private lemma card_multiples (hd : d ∣ q) : #(multiples q d) * d ≤ q := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  rw [← Nat.le_div_iff_mul_le hp]
  calc
    _ ≤ #{x ∈ range (d * (q / d)) | d ∣ x} := by
      rw [Nat.mul_div_cancel' hd]
      apply card_le_card_of_injOn ZMod.val
      · exact fun x hx => mem_filter.mpr ⟨mem_range.mpr x.val_lt, (mem_filter.mp hx).2⟩
      exact (ZMod.val_injective q).injOn
    _ = _ := by
      rw [card_filter_multiples d _ hp _ (fun _ h => h)]
      simp

/-- For a positive modulus `q`, a divisor `d` of `q`, and a unit coefficient `a` modulo `q`,
the complete quadratic sum over multiples of `d` modulo `q` has norm at most `√(2q)`. -/
public theorem norm_sum_squares_multiples_le (hd : d ∣ q) {a : ZMod q} (ha : IsUnit a) :
    ‖∑ x : ZMod q with d ∣ x.val, ZMod.stdAddChar (a * x ^ 2)‖ ≤ Real.sqrt (2 * q) := by
  let s := multiples q d
  let t := s.filter fun h => q ∣ 2 * d * h.val
  let f (y : ZMod q) := ZMod.stdAddChar (a * y ^ 2)
  let g (h : ZMod q) := ∑ y ∈ s, f (y + h) * conj (f y)
  have e : ∑ h ∈ t, g h = ∑ h ∈ s, g h := by
    refine sum_subset (filter_subset _ _) fun h hs ht => shift_vanishes hd ha ?_
    exact fun hb => ht (mem_filter.mpr ⟨hs, hb⟩)
  apply Real.le_sqrt_of_sq_le
  change ‖∑ x ∈ multiples q d, f x‖ ^ 2 ≤ _
  rw [norm_sq_shift hd f]
  change ‖∑ h ∈ s, g h‖ ≤ _
  rw [← e]
  calc
    _ ≤ ∑ _h ∈ t, (#s : ℝ) := by
      apply norm_sum_le_of_le
      intro h _
      simpa [f, norm_mul, AddChar.norm_apply] using
        (norm_sum_le s fun y => f (y + h) * conj (f y))
    _ ≤ 2 * q := by
      rw [sum_const, nsmul_eq_mul]
      have hn : #t * #s ≤ 2 * q := by
        calc
          _ ≤ 2 * d * #s := Nat.mul_le_mul_right _ (card_shifts hd)
          _ = 2 * (#s * d) := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_left _ (card_multiples hd)
      exact_mod_cast hn

private lemma sum_unit_expansion (f : ZMod q → ℂ) :
    ∑ u : (ZMod q)ˣ, f u =
      ∑ s ∈ q.primeFactors.powerset, (-1 : ℤ) ^ #s • ∑ x ∈ s.inf (multiples q), f x := by
  rw [← inclusion_exclusion_sum_inf_compl]
  have h (x : ZMod q) :
      x ∈ q.primeFactors.inf (fun p => (multiples q p)ᶜ) ↔ x.val.Coprime q := by
    simp only [mem_inf, mem_compl, multiples, mem_filter, mem_univ, true_and]
    rw [← not_iff_not, Nat.Prime.not_coprime_iff_dvd]
    push Not
    simp only [Nat.mem_primeFactors, NeZero.ne q, ne_eq, not_false_eq_true, and_true]
    aesop
  refine sum_bij (fun u _ => u.val) (fun u _ => (h _).mpr (ZMod.val_coe_unit_coprime u))
    (fun _ _ _ _ e => Units.ext e) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨ZMod.unitOfCoprime x.val ((h x).mp hx), mem_univ _, ZMod.natCast_zmod_val x⟩

private lemma sum_units_bound {a : ZMod q} (ha : IsUnit a) :
    ‖∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) ^ 2)‖ ≤
      2 ^ #q.primeFactors * Real.sqrt (2 * q) := by
  rw [sum_unit_expansion (fun x => ZMod.stdAddChar (a * x ^ 2))]
  have h (s : Finset ℕ) (hs : s ∈ q.primeFactors.powerset) :
      ‖(-1 : ℤ) ^ #s • ∑ x ∈ s.inf (multiples q), ZMod.stdAddChar (a * x ^ 2)‖ ≤
        Real.sqrt (2 * q) := by
    have hp (p : ℕ) (h : p ∈ s) := Nat.mem_primeFactors.mp (mem_powerset.mp hs h)
    have hprod (n : ℕ) := prod_primes_dvd (s := s) n (fun p h => (hp p h).1.prime)
    have he : s.inf (multiples q) = multiples q (∏ p ∈ s, p) := by
      ext x
      simp only [mem_inf, multiples, mem_filter, mem_univ, true_and]
      exact ⟨hprod _, fun hh p h => (dvd_prod_of_mem id h).trans hh⟩
    rw [norm_zsmul ℂ, he]
    simpa [multiples] using norm_sum_squares_multiples_le (hprod q fun p h => (hp p h).2.1) ha
  simpa [card_powerset] using norm_sum_le_of_le _ h

/-- For any positive modulus `q` and any unit `a` modulo `q`, the mean of the standard
additive character at `a u²` over units `u` is bounded in norm by
`256⁶ √2 q^(-1/4)`. The factor counting subsets of the prime divisors is controlled by
`MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues.two_pow_card_primeFactors_le`. -/
public theorem norm_unit_square_average_le {a : ZMod q} (ha : IsUnit a) :
    ‖(∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) ^ 2)) / (q.totient : ℂ)‖ ≤
      256 ^ 6 * Real.sqrt 2 * (q : ℝ) ^ (-(1 / 4) : ℝ) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hp : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa [one_div] using h
  have h := MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues.two_pow_card_primeFactors_le
    (NeZero.ne q) (Real.sqrt_nonneg _) (Real.sq_sqrt hq.le).ge
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ ht, hp]
  refine (sum_units_bound ha).trans ((mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_)
  have hpow : Real.sqrt (Real.sqrt q) * Real.sqrt q = (q : ℝ) ^ (-(1 / 4) : ℝ) * q := by
    simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    conv => rhs; rhs; rw [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hq]
    norm_num
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_eq
  rw [mul_assoc (256 ^ 6 * Real.sqrt 2), ← mul_assoc ((q : ℝ) ^ (-(1 / 4) : ℝ)), ← hpow]
  ac_rfl

end MathlibExt.Combinatorics.PrimeWalk
