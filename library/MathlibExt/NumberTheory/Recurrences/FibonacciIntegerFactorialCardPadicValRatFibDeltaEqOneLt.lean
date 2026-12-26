/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Recurrences.FibonacciIntegerFactorial
public import MathlibExt.NumberTheory.Recurrences.FibonacciPrimitivePart

import MathlibExt.NumberTheory.Recurrences.FibonacciPrimitiveDivisor

/-!
# Denominator indices of valuation one

`MetaMathlibExt.card_padicValRat_fibDelta_eq_one_lt` bounds the number of denominator
indices contributing one to the valuation of the nonprimitive factor.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-! ### Valuations of Fibonacci numbers -/

/-! ### Möbius sums -/

/-! ### Valuations of the Fibonacci cyclotomic values -/

private theorem fibCyclotomicValue_ne_zero {m : ℕ} (hm : 0 < m) : fibCyclotomicValue m ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun d hd => zpow_ne_zero _ (Nat.cast_ne_zero.mpr ?_)
  exact (Nat.fib_pos.mpr (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
    (Nat.pos_of_mem_divisors hd))).ne'

private theorem values_ne_zero {s : Multiset ℕ} (hs : ∀ m ∈ s, 0 < m) :
    ∀ x ∈ s.map fibCyclotomicValue, x ≠ 0 := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
  exact fibCyclotomicValue_ne_zero (hs m hm)

private theorem sum_map_boole {α : Type*} (s : Multiset α) (P : α → Prop) [DecidablePred P] :
    (s.map fun a => if P a then (1 : ℤ) else 0).sum = (Multiset.card (s.filter P) : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : P a
    · simp [Multiset.filter_cons_of_pos _ h, h, ih, add_comm]
    · simp [Multiset.filter_cons_of_neg _ h, h, ih]

private def OnRay (m p a : ℕ) : Prop := ∃ k : ℕ, a = m * p ^ k

open scoped Classical in
private noncomputable def rayCount (s : Multiset ℕ) (m p : ℕ) : ℕ :=
  (s.filter (OnRay m p)).card

private theorem ray_step (s : Multiset ℕ) (m p : ℕ) :
    rayCount s m p ≤ s.count m + rayCount s (m * p) p := by
  classical
  unfold rayCount
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.count_cons]
    by_cases ha : OnRay m p a
    · rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons]
      obtain ⟨k, rfl⟩ := ha
      cases k with
      | zero =>
        simp only [pow_zero, mul_one, ite_true]
        have htail : (s.filter (OnRay (m * p) p)).card ≤
            ((m ::ₘ s).filter (OnRay (m * p) p)).card :=
          Multiset.card_le_card (Multiset.filter_le_filter (OnRay (m * p) p)
            (Multiset.le_cons_self s m))
        change (s.filter (OnRay m p)).card + 1 ≤
          s.count m + 1 + ((m ::ₘ s).filter (OnRay (m * p) p)).card
        omega
      | succ k =>
        have h : OnRay (m * p) p (m * p ^ (k + 1)) :=
          ⟨k, by rw [pow_succ', mul_assoc]⟩
        rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons]
        omega
    · rw [Multiset.filter_cons_of_neg _ ha]
      by_cases h : OnRay (m * p) p a
      · rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons]
        omega
      · rw [Multiset.filter_cons_of_neg _ h]
        omega

variable {p n : ℕ}

private theorem valuation_at_entry (hp : p.Prime) (hz : 12 < fibEntryPoint p) :
    padicValRat p (fibCyclotomicValue (fibEntryPoint p)) =
      (multiplicity p (Nat.fib (fibEntryPoint p)) : ℤ) := by
  have := fibEntryPoint_le_succ hp
  rw [padicValRat_fibCyclotomicValue_of_ne_two hp (by omega) (by omega)]
  simp [Nat.div_self (show 0 < fibEntryPoint p by omega)]

private theorem valuation_off_entry (hp : p.Prime) (hz : 12 < fibEntryPoint p)
    {a : ℕ} (ha : a ≠ fibEntryPoint p) :
    padicValRat p (fibCyclotomicValue a) = 0 ∨
      padicValRat p (fibCyclotomicValue a) = 1 ∧ OnRay (fibEntryPoint p * p) p a := by
  have := fibEntryPoint_le_succ hp
  rw [padicValRat_fibCyclotomicValue_of_ne_two hp (by omega) (by omega)]
  split_ifs with hd h1 _ hpow
  · exfalso
    apply ha
    rw [← Nat.mul_div_cancel' hd, h1, mul_one]
  · exfalso
    apply ha
    rw [← Nat.mul_div_cancel' hd, h1, mul_one]
  · refine Or.inr ⟨by simp, ?_⟩
    obtain ⟨hne, he⟩ := hpow
    cases hk : multiplicity p (a / fibEntryPoint p) with
    | zero => exact (hne (by rw [he, hk, pow_zero])).elim
    | succ k =>
      rw [hk, pow_succ'] at he
      exact ⟨k, by rw [mul_assoc, ← he, Nat.mul_div_cancel' hd]⟩
  · exact Or.inl (by simp)
  · exact Or.inl rfl

private theorem delta_on_ray (hp : p.Prime) (hz : 12 < fibEntryPoint p)
    {a : ℕ} (ha0 : 0 < a) (h : padicValRat p (fibCyclotomicValue a / fibPrimitivePart a) = 1) :
    OnRay (fibEntryPoint p * p) p a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.div (fibCyclotomicValue_ne_zero ha0)
    (Nat.cast_ne_zero.mpr (fibPrimitivePart_pos a).ne'), padicValRat.of_nat] at h
  by_cases ha : a = fibEntryPoint p
  · subst a
    rw [valuation_at_entry hp hz] at h
    have hf := Nat.fib_pos.mpr (show 0 < fibEntryPoint p by omega)
    have hd : p ^ multiplicity p (Nat.fib (fibEntryPoint p)) ∣
        fibPrimitivePart (fibEntryPoint p) := by
      rw [← Nat.factorization_def _ hp]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_fib_fibEntryPoint (by omega), hf.ne'⟩, rfl⟩)
    have := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (fibPrimitivePart_pos _).ne').mp hd
    omega
  rcases valuation_off_entry hp hz ha with h0 | h1
  · omega
  · exact h1.2

private theorem valuation_bounds (hp : p.Prime) (hz : 12 < fibEntryPoint p)
    (s : Multiset ℕ) (hs0 : ∀ m ∈ s, 0 < m) :
    (s.count (fibEntryPoint p) : ℤ) ≤ padicValRat p (s.map fibCyclotomicValue).prod ∧
      (fibEntryPoint p ∉ s →
        padicValRat p (s.map fibCyclotomicValue).prod ≤ rayCount s (fibEntryPoint p * p) p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat_multiset_prod p _ (values_ne_zero hs0), Multiset.map_map]
  constructor
  · rw [Multiset.count_eq_card_filter_eq, ← sum_map_boole]
    refine Multiset.sum_map_le_sum_map _ _ fun a _ => ?_
    simp only [Function.comp_apply]
    split_ifs with ha
    · subst a
      rw [valuation_at_entry hp hz]
      have hd := dvd_fib_fibEntryPoint (show 0 < fibEntryPoint p by omega)
      have hpos := Nat.fib_pos.mpr (show 0 < fibEntryPoint p by omega)
      exact_mod_cast (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hpos.ne').mp
        (show p ^ 1 ∣ Nat.fib (fibEntryPoint p) by simpa)
    · rcases valuation_off_entry hp hz (Ne.symm ha) with h | h <;> omega
  · intro hs
    unfold rayCount
    rw [← sum_map_boole]
    refine Multiset.sum_map_le_sum_map _ _ fun a ha => ?_
    simp only [Function.comp_apply]
    rcases valuation_off_entry hp hz (show a ≠ fibEntryPoint p by rintro rfl; contradiction)
      with h | ⟨h, hr⟩
    · split <;> omega
    · rw [ite_eq_left hr, h]

private theorem exists_entry {m : ℕ} (hm : 12 < m) :
    ∃ q : ℕ, q.Prime ∧ fibEntryPoint q = m := by
  obtain ⟨q, hq⟩ := exists_isPrimitiveDivisor_fib (n := m) (by omega) (by omega)
  refine ⟨q, hq.prime, IsLeast.csInf_eq
    ⟨⟨hq.pos, Int.natCast_dvd_natCast.mp hq.dvd_term⟩, ?_⟩⟩
  rintro i ⟨hi, hd⟩
  exact le_of_not_gt fun h => hq.not_dvd_prior (Finset.mem_Ico.mpr ⟨hi, h⟩)
    (Int.natCast_dvd_natCast.mpr hd)

variable {I J : Multiset ℕ}

private theorem count_bounds (hd : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hi0 : ∀ m ∈ I, 0 < m) (hj0 : ∀ m ∈ J, 0 < m)
    (hf : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    (hp : p.Prime) (hz : 12 < fibEntryPoint p) :
    I.count (fibEntryPoint p) ≤ multiplicity p n.factorial +
      rayCount J (fibEntryPoint p * p) p ∧
    J.count (fibEntryPoint p) ≤ rayCount I (fibEntryPoint p * p) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hne {s : Multiset ℕ} (hs : ∀ m ∈ s, 0 < m) : (s.map fibCyclotomicValue).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h => values_ne_zero hs 0 h rfl
  have hv := congrArg (padicValRat p) hf
  rw [padicValRat.div (hne hi0) (hne hj0), padicValRat.of_nat] at hv
  obtain ⟨hi, hi'⟩ := valuation_bounds hp hz I hi0
  obtain ⟨hj, hj'⟩ := valuation_bounds hp hz J hj0
  constructor
  · by_cases h : fibEntryPoint p ∈ I
    · have := hj' fun h' => hd _ h _ h' rfl
      omega
    · simp [Multiset.count_eq_zero.mpr h]
  · by_cases h : fibEntryPoint p ∈ J
    · have := hi' fun h' => hd _ h' _ h rfl
      omega
    · simp [Multiset.count_eq_zero.mpr h]

-- The weight is one for numerator indices. For denominator indices we can afford
-- any weight below half the starting index, since the factorial term drops out.
private theorem ray_bound (hn : 37 ≤ n) (hd : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hi0 : ∀ m ∈ I, 0 < m) (hj0 : ∀ m ∈ J, 0 < m)
    (hf : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    (d : ℕ) (s : Multiset ℕ) (m p w : ℕ) (hm : 12 < m) (hp : 12 ≤ p)
    (hs : s = I ∧ w = 1 ∨ s = J ∧ 2 * w < m)
    (hmax : I.sum + J.sum < m + d) :
    rayCount s m p * m * w ≤ 2 * n := by
  classical
  induction d generalizing s m p w with
  | zero =>
    have hzero : s.filter (OnRay m p) = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro a ha
      obtain ⟨has, k, rfl⟩ := Multiset.mem_filter.mp ha
      have hle := Multiset.le_sum_of_mem has
      have hmul := Nat.le_mul_of_pos_right m (pow_pos (show 0 < p by omega) k)
      rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    simp [rayCount, hzero]
  | succ d ih =>
    have hmp : m < m * p := by nlinarith
    have hs' : s = I ∧ w = 1 ∨ s = J ∧ 2 * w < m * p := by
      exact hs.imp_right fun h => ⟨h.1, h.2.trans hmp⟩
    have ht := ih s (m * p) p w (by omega) hp hs' (by omega)
    have htail : 6 * (rayCount s (m * p) p * m * w) ≤ n := by
      have h := Nat.mul_le_mul_left (rayCount s (m * p) p * m * w) hp
      linarith only [h, ht]
    obtain ⟨q, hq, hz⟩ := exists_entry hm
    have hqle := fibEntryPoint_le_succ hq
    rw [hz] at hqle
    have hmq : m < m * q := by nlinarith
    have hb := count_bounds hd hi0 hj0 hf hq (by omega)
    rw [hz] at hb
    have hhead : 3 * (s.count m * m * w) ≤ 5 * n := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, hw⟩
      · have htq := ih J (m * q) q 1 (by omega) (by omega)
          (Or.inr ⟨rfl, by omega⟩) (by omega)
        have : Fact q.Prime := ⟨hq⟩
        have hfq := sub_one_mul_multiplicity_factorial_lt_of_ne_zero q
          (show n ≠ 0 by omega)
        have h1 := Nat.mul_le_mul_left (multiplicity q n.factorial)
          (show 3 * m ≤ 4 * (q - 1) by omega)
        have h2 := Nat.mul_le_mul_left (rayCount J (m * q) q * m)
          (show 6 ≤ q by omega)
        have h3 := Nat.mul_le_mul_right m hb.1
        linarith only [h1, h2, h3, hfq, htq]
      · have htq := ih I (m * q) q 1 (by omega) (by omega)
          (Or.inl ⟨rfl, rfl⟩) (by omega)
        have h1 := Nat.mul_le_mul_left (s.count m * m) (show 2 * w ≤ q by omega)
        have h2 := Nat.mul_le_mul_right (m * q) hb.2
        linarith only [h1, h2, htq, Nat.zero_le n]
    have hstep := Nat.mul_le_mul_right (m * w) (ray_step s m p)
    linarith only [hstep, hhead, htail, Nat.zero_le n]

end Helpers

/-- **Bound on denominator indices of $p$-adic valuation one.** Let $n \ge 37$ and let $I$ and $J$
be finite multisets of natural numbers, every element of which is at least $3$ and different from
$6$ and $12$, such that no element of $I$ equals an element of $J$ and
$n! = \prod_{a \in I} \Phi_a / \prod_{b \in J} \Phi_b$, where $\Phi_m$ is the $m$-th Fibonacci
cyclotomic value. Let $p$ be a prime whose Fibonacci entry point $z(p)$ exceeds $12$, and let
$N_p$ be the number of elements $m$ of $J$, counted with multiplicity, such that the $p$-adic
valuation of $\Phi_m / \Psi_m$ is $1$, where $\Psi_m$ is the primitive part of the Fibonacci
number $F_m$. Then $N_p < \frac{2n}{z(p)\, p\, (p - 2)}$.

Source: Florian Luca, *`F_4 F_5^6 F_7 F_8^4 F_9 F_{10}^2 F_{12}^5 F_{14} F_{15}^{-1}
F_{18} F_{24} F_{30} =
36!`*, INTEGERS 24 (2024), Article A72, Lemma 2 (`integers-2024-A72-lem-2`). -/
public theorem card_padicValRat_fibDelta_eq_one_lt {n : ℕ} (hn : 37 ≤ n)
    (I J : Multiset ℕ) (hI : ∀ n ∈ I, 3 ≤ n ∧ n ≠ 6 ∧ n ≠ 12)
    (hJ : ∀ m ∈ J, 3 ≤ m ∧ m ≠ 6 ∧ m ≠ 12) (hIJ : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hfact : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    {p : ℕ} (hp : p.Prime) (hz : 12 < fibEntryPoint p) :
    ((J.filter fun m => padicValRat p (fibCyclotomicValue m / fibPrimitivePart m) = 1).card : ℚ) <
      2 * n / (fibEntryPoint p * p * ((p : ℚ) - 2))
    := by
  classical
  have hle := fibEntryPoint_le_succ hp
  have hp' : 12 ≤ p := by omega
  have hm : 2 * p < fibEntryPoint p * p := by nlinarith
  have hi0 : ∀ m ∈ I, 0 < m := fun m h => lt_of_lt_of_le (by decide) (hI m h).1
  have hj0 : ∀ m ∈ J, 0 < m := fun m h => lt_of_lt_of_le (by decide) (hJ m h).1
  have hb := ray_bound hn hIJ hi0 hj0 hfact (I.sum + J.sum + 1) J (fibEntryPoint p * p) p p
    (by omega) hp' (Or.inr ⟨rfl, hm⟩) (by omega)
  let S := J.filter fun m => padicValRat p (fibCyclotomicValue m / fibPrimitivePart m) = 1
  have hc : S.card ≤ rayCount J (fibEntryPoint p * p) p := by
    apply Multiset.card_le_card
    rw [Multiset.le_iff_count]
    intro a
    unfold S
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases ha : a ∈ J
    · split_ifs with h hr
      · exact le_rfl
      · exact (hr (delta_on_ray hp hz (hj0 a ha) h)).elim
      all_goals exact Nat.zero_le _
    · simp [Multiset.count_eq_zero.mpr ha]
  have hb' : S.card * (fibEntryPoint p * p) * p ≤ 2 * n :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans hb
  have hp2 : (2 : ℚ) < p := by exact_mod_cast (show 2 < p by omega)
  have hz0 : 0 < (fibEntryPoint p : ℚ) := by exact_mod_cast (show 0 < fibEntryPoint p by omega)
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (lt_div_iff₀ (by positivity)).mpr
  change (S.card : ℚ) * _ < _
  by_cases h : S.card = 0
  · rw [h, Nat.cast_zero, zero_mul]
    positivity
  calc
    _ = (S.card : ℚ) * (fibEntryPoint p * p) * ((p : ℚ) - 2) := by ring
    _ < (S.card : ℚ) * (fibEntryPoint p * p) * p :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ ≤ 2 * n := by exact_mod_cast hb'

end

end MetaMathlibExt
