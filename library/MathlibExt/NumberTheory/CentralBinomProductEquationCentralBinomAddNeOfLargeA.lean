/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Chebyshev
public import MathlibExt.NumberTheory.CentralBinomProductEquationLeTen
public import MathlibExt.NumberTheory.CentralBinomProductEquationOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSmall
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubTwo
public import MathlibExt.NumberTheory.CentralBinomProductInequality
public import
  MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeCentralBinomMulChooseSubThree

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import MathlibExt.NumberTheory.PrimeInterval.Breusch
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Theta
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Central binomial products with a dominant central factor

`MetaMathlibExt.centralBinom_add_ne_of_large_a` rules out equality in the central binomial
product equation for `b > 0`, `x ≥ 2`, `a + b ≥ 150` and `171 * x ≤ 121 * a`.
The proof uses prime intervals and bounds on prime powers in arithmetic progressions.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset Nat

private theorem factorization_mul_at {u v p : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (u * v).factorization p = u.factorization p + v.factorization p := by
  rw [Nat.factorization_mul hu hv, Finsupp.add_apply]

private theorem factorization_factorial_sum (p n : ℕ) :
    (n !).factorization p = ∑ j ∈ range n, (j + 1).factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, factorization_mul_at n.succ_ne_zero n.factorial_ne_zero, ih,
      sum_range_succ, add_comm]

-- Remove a term of maximal valuation. Each other term contributes at most
-- the valuation of its distance in indices from the removed term.
private theorem affine_product_factorization_le {p c d n B : ℕ} (hp : p.Prime)
    (hc : 0 < c) (hd : ¬ p ∣ d)
    (hB : ∀ j < n, (c + d * j).factorization p ≤ B) :
    (∏ j ∈ range n, (c + d * j)).factorization p ≤ (n !).factorization p + B := by
  rw [Nat.factorization_prod_apply (fun j _ ↦ by positivity)]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range n)
    (fun j ↦ (c + d * j).factorization p) ⟨0, mem_range.mpr hn⟩
  have hin := mem_range.mp hi
  have hdist (j k r : ℕ) (hr : 0 < r) (he : k = j + r ∨ j = k + r)
      (hk : (c + d * j).factorization p ≤ (c + d * k).factorization p) :
      (c + d * j).factorization p ≤ r.factorization p := by
    let q := p ^ (c + d * j).factorization p
    have hj' : q ∣ c + d * j := Nat.ordProj_dvd _ _
    have hk' : q ∣ c + d * k :=
      (hp.pow_dvd_iff_le_factorization (by positivity)).2 hk
    have hdiff : q ∣ d * r := by
      rcases he with h | h
      · have heq : c + d * k - (c + d * j) = d * r := by rw [h, mul_add]; omega
        rw [← heq]
        exact Nat.dvd_sub hk' hj'
      · have heq : c + d * j - (c + d * k) = d * r := by rw [h, mul_add]; omega
        rw [← heq]
        exact Nat.dvd_sub hj' hk'
    exact (hp.pow_dvd_iff_le_factorization hr.ne').1
      (((hp.coprime_iff_not_dvd.2 hd).pow_left _).dvd_of_dvd_mul_left hdiff)
  let t := n - (i + 1)
  have hn' : n = i + 1 + t := by dsimp [t]; omega
  have hleft : (∑ j ∈ range i, (c + d * j).factorization p) ≤ (i !).factorization p := by
    rw [factorization_factorial_sum, ← sum_range_reflect (fun j ↦ (j + 1).factorization p) i]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact hdist j i (i - 1 - j + 1) (by omega) (Or.inl (by omega))
      (hmax j (mem_range.mpr (by omega)))
  have hright : (∑ j ∈ range t, (c + d * (i + 1 + j)).factorization p) ≤
      (t !).factorization p := by
    rw [factorization_factorial_sum]
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact hdist (i + 1 + j) i (j + 1) (by omega) (Or.inr (by omega))
      (hmax _ (mem_range.mpr (by omega)))
  have hfac : (i !).factorization p + (t !).factorization p ≤ (n !).factorization p := by
    rw [← factorization_mul_at i.factorial_ne_zero t.factorial_ne_zero]
    apply Nat.factorization_le_factorization_of_dvd_right _ (by positivity) n.factorial_ne_zero
    exact (Nat.factorial_mul_factorial_dvd_factorial_add i t).trans
      (Nat.factorial_dvd_factorial (by omega))
  nth_rw 1 [hn']
  rw [sum_range_add, sum_range_succ]
  have hpivot := hB i hin
  omega

private theorem factorization_two_pow_mul_odd_product (e v k : ℕ) :
    (2 ^ e * ∏ j ∈ range k, (2 * (v + j) + 1)).factorization 2 = e := by
  rw [factorization_mul_at (by positivity) (by positivity),
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_prod_apply (fun j _ ↦ by positivity)]
  have h (j : ℕ) : (2 * (v + j) + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp [h]

private theorem two_factorization_factorial_add_log {k e : ℕ}
    (h₁ : k ≤ e) (h₂ : e ≤ k + 1) (he : 0 < e) :
    e ≤ (k !).factorization 2 + Nat.log 2 (2 * e) := by
  have hb (l : List ℕ) (hl : ∀ j ∈ l, j < 2) :
      2 ^ l.sum ≤ Nat.ofDigits 2 l + 1 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hj := hl j (List.mem_cons_self)
      have hi := ih (fun d hd ↦ hl d (List.mem_cons_of_mem _ hd))
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [List.sum_cons, zero_add, Nat.ofDigits_cons]
        omega
      · simp only [List.sum_cons, Nat.ofDigits_cons, pow_add, pow_one]
        omega
  have hpow := hb (Nat.digits 2 k) (fun _ h ↦ Nat.digits_lt_base (by decide : 1 < 2) h)
  rw [Nat.ofDigits_digits] at hpow
  have hp : 2 ^ ((Nat.digits 2 k).sum + (e - k)) ≤ 2 * e := by
    by_cases hke : e = k
    · rw [hke, Nat.sub_self, add_zero]
      exact hpow.trans (by omega)
    · rw [show e - k = 1 by omega, pow_succ]
      omega
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hp
  have hfac := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  norm_num at hfac
  omega

private def oddProduct (v k : ℕ) : ℕ := ∏ j ∈ range k, (2 * (v + j) + 1)

private theorem oddProduct_pos (v k : ℕ) : 0 < oddProduct v k := by
  unfold oddProduct
  positivity

private theorem oddProduct_add (v k l : ℕ) :
    oddProduct v (k + l) = oddProduct v k * oddProduct (v + k) l := by
  simp only [oddProduct, prod_range_add, add_assoc]

-- A prime power above the cutoff cannot occur both in the consecutive block
-- and in the odd block, since their doubled arguments differ by less than the cutoff.
private theorem choose_dvd_lcm_mul_choose {u m v s e : ℕ}
    (he : 0 < e) (hk : m + s ≤ e) (he' : e ≤ m + s + 1)
    (hclose : ∀ i < m, ∀ j < m + s,
      2 * (u + 1 + i) < 2 * (v + j) + 1 + 2 * e ∧
      2 * (v + j) + 1 < 2 * (u + 1 + i) + 2 * e)
    (hdiv : (u + 1).ascFactorial m * s ! ∣ 2 ^ e * oddProduct v (m + s)) :
    (u + m).choose m ∣ (2 * e).lcmUpto * (m + s).choose s := by
  have hmpos := Nat.choose_pos (n := u + m) (k := m) (by omega)
  have hspos := Nat.choose_pos (n := m + s) (k := s) (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd hmpos.ne'
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) hspos.ne')]
  intro p hp
  rw [factorization_mul_at (Nat.lcmUpto_ne_zero _) hspos.ne', Nat.factorization_lcmUpto _ hp]
  have hs := Nat.choose_mul_factorial_mul_factorial (n := m + s) (k := s) (by omega)
  rw [show m + s - s = m by omega] at hs
  have hf := congrArg (fun n : ℕ ↦ n.factorization p) hs
  rw [factorization_mul_at (by positivity) m.factorial_ne_zero,
    factorization_mul_at hspos.ne' s.factorial_ne_zero] at hf
  have hD := Nat.factorization_le_factorization_of_dvd_right (a := p) hdiv
    (mul_ne_zero (Nat.ascFactorial_pos u m).ne' s.factorial_ne_zero)
    (mul_ne_zero (by positivity) (oddProduct_pos _ _).ne')
  rw [factorization_mul_at (Nat.ascFactorial_pos u m).ne' s.factorial_ne_zero,
    Nat.ascFactorial_eq_factorial_mul_choose,
    factorization_mul_at m.factorial_ne_zero hmpos.ne'] at hD
  by_cases hp2 : p = 2
  · subst p
    rw [oddProduct, factorization_two_pow_mul_odd_product] at hD
    have htwo := two_factorization_factorial_add_log hk he' he
    omega
  have hpnot : ¬ p ∣ 2 := by
    intro hd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).1 hd |>.resolve_left hp.ne_one)
  by_cases hbig : ∃ i < m, Nat.log p (2 * e) < (u + 1 + i).factorization p
  · obtain ⟨i, hi, hbig⟩ := hbig
    let q := p ^ (Nat.log p (2 * e) + 1)
    have hq : 2 * e < q := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
    have hd : q ∣ u + 1 + i :=
      (hp.pow_dvd_iff_le_factorization (by positivity)).2 hbig
    have ho (j : ℕ) (hj : j < m + s) :
        (2 * (v + j) + 1).factorization p ≤ Nat.log p (2 * e) := by
      by_contra! h
      have hd' : q ∣ 2 * (v + j) + 1 :=
        (hp.pow_dvd_iff_le_factorization (by positivity)).2 h
      have hd₂ : q ∣ 2 * (u + 1 + i) := dvd_mul_of_dvd_right hd 2
      have ⟨hleft, hright⟩ := hclose i hi j hj
      rcases lt_or_gt_of_ne (show 2 * (u + 1 + i) ≠ 2 * (v + j) + 1 by omega) with hlt | hlt
      · have hle := Nat.le_of_dvd (by omega : 0 < 2 * (v + j) + 1 - 2 * (u + 1 + i))
          (Nat.dvd_sub hd' hd₂)
        omega
      · have hle := Nat.le_of_dvd (by omega : 0 < 2 * (u + 1 + i) - (2 * (v + j) + 1))
          (Nat.dvd_sub hd₂ hd')
        omega
    have hu := affine_product_factorization_le (n := m + s) hp
      (show 0 < 2 * v + 1 by omega) hpnot (by simpa only [mul_add, add_right_comm] using ho)
    have hu' : (oddProduct v (m + s)).factorization p ≤
        ((m + s) !).factorization p + Nat.log p (2 * e) := by
      simpa only [oddProduct, mul_add, add_right_comm] using hu
    rw [factorization_mul_at (by positivity) (oddProduct_pos _ _).ne', Nat.factorization_pow,
      Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hpnot, smul_zero, zero_add] at hD
    omega
  · push Not at hbig
    have hu := affine_product_factorization_le (n := m) (d := 1) hp
      (show 0 < u + 1 by omega) (by simpa using hp.ne_one)
      (by simpa only [one_mul] using hbig)
    simp only [one_mul] at hu
    rw [← Nat.ascFactorial_eq_prod_range] at hu
    rw [Nat.ascFactorial_eq_factorial_mul_choose,
      factorization_mul_at m.factorial_ne_zero hmpos.ne'] at hu
    omega

private theorem centralBinom_mul_asc (a b : ℕ) :
    (a + b).centralBinom * (a + 1).ascFactorial b =
      a.centralBinom * (2 ^ b * oddProduct a b) := by
  induction b with
  | zero => simp [oddProduct]
  | succ b ih =>
    rw [Nat.ascFactorial_succ, oddProduct, prod_range_succ, pow_succ]
    have h := Nat.succ_mul_centralBinom_succ (a + b)
    rw [show a + (b + 1) = a + b + 1 by omega,
      show a + 1 + b = a + b + 1 by omega]
    change (a + b + 1).centralBinom * ((a + b + 1) * (a + 1).ascFactorial b) =
      a.centralBinom * (2 ^ b * 2 * (oddProduct a b * (2 * (a + b) + 1)))
    calc
      _ = (a + 1).ascFactorial b * ((a + b + 1) * (a + b + 1).centralBinom) := by ac_rfl
      _ = (2 * (2 * (a + b) + 1)) *
          ((a + b).centralBinom * (a + 1).ascFactorial b) := by rw [h]; ac_rfl
      _ = _ := by rw [ih]; ac_rfl

private theorem choose_shift_mul_asc (b x : ℕ) :
    (2 * b + x).choose b * (b + 1).ascFactorial x =
      b.centralBinom * (2 * b + 1).ascFactorial x := by
  induction x with
  | zero => simp [Nat.centralBinom_eq_two_mul_choose]
  | succ x ih =>
    rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
    have h := Nat.choose_mul_succ_eq (2 * b + x) b
    rw [show 2 * b + x + 1 - b = b + 1 + x by omega] at h
    rw [show 2 * b + (x + 1) = 2 * b + x + 1 by omega]
    calc
      _ = ((2 * b + x + 1).choose b * (b + 1 + x)) * (b + 1).ascFactorial x := by ac_rfl
      _ = ((2 * b + x).choose b * (b + 1).ascFactorial x) * (2 * b + 1 + x) := by
        rw [← h, show 2 * b + 1 + x = 2 * b + x + 1 by omega]
        ac_rfl
      _ = _ := by rw [ih]; ac_rfl

private theorem ascFactorial_even_odd (b x : ℕ) :
    (2 * b + 1).ascFactorial x =
      2 ^ (x / 2) * ((b + 1).ascFactorial (x / 2) * oddProduct b ((x + 1) / 2)) := by
  induction x with
  | zero => simp [oddProduct]
  | succ x ih =>
    rw [Nat.ascFactorial_succ, ih]
    by_cases h : x % 2 = 0
    · rw [show (x + 1) / 2 = x / 2 by omega,
        show (x + 1 + 1) / 2 = x / 2 + 1 by omega]
      simp only [oddProduct, prod_range_succ]
      rw [show 2 * b + 1 + x = 2 * (b + x / 2) + 1 by omega]
      ac_rfl
    · rw [show (x + 1 + 1) / 2 = (x + 1) / 2 by omega,
        show (x + 1) / 2 = x / 2 + 1 by omega, pow_succ, Nat.ascFactorial_succ]
      rw [show 2 * b + 1 + x = 2 * (b + 1 + x / 2) by omega]
      ac_rfl

private theorem choose_dvd_lcm_of_eq {x a b : ℕ} (hb : 0 < b)
    (heq : (a + b).centralBinom = a.centralBinom * (x + 2 * b).choose b) :
    (a + b).choose b ∣ (2 * b).lcmUpto := by
  have h := centralBinom_mul_asc a b
  rw [heq] at h
  have h' := Nat.eq_of_mul_eq_mul_left (Nat.centralBinom_pos a)
    (show a.centralBinom * ((x + 2 * b).choose b * (a + 1).ascFactorial b) =
      a.centralBinom * (2 ^ b * oddProduct a b) by rwa [← mul_assoc])
  have hdvd : (a + 1).ascFactorial b * 0 ! ∣ 2 ^ b * oddProduct a (b + 0) := by
    simpa using (show (a + 1).ascFactorial b ∣ 2 ^ b * oddProduct a b from
      ⟨(x + 2 * b).choose b, by rw [← h']; ac_rfl⟩)
  simpa using choose_dvd_lcm_mul_choose hb (m := b) (s := 0) (u := a) (v := a)
    (by omega) (by omega) (by intro i hi j hj; omega) hdvd

private theorem choose_tail_dvd_lcm_of_eq {x a b : ℕ} (hx : x < a)
    (heq : (a + b).centralBinom = a.centralBinom * (x + 2 * b).choose b) :
    (b + a).choose (a - x) ∣
      (2 * (a - x / 2)).lcmUpto * (a - x + x / 2).choose (x / 2) := by
  let s := x / 2
  let t := (x + 1) / 2
  let m := a - x
  let e := a - s
  have hx' : x = s + t := by dsimp [s, t]; omega
  have ha : a = x + m := by dsimp [m]; omega
  have hE : a = s + e := by dsimp [e]; omega
  have hL : a = t + (m + s) := by omega
  have hcb : (b + a).centralBinom = a.centralBinom * (2 * b + x).choose b := by
    simpa only [add_comm] using heq
  have h := centralBinom_mul_asc b a
  rw [hcb] at h
  have hsplit : (b + 1).ascFactorial a =
      (b + 1).ascFactorial x * (b + x + 1).ascFactorial m := by
    rw [ha, ← Nat.ascFactorial_mul_ascFactorial, add_right_comm b 1 x]
  have hc := choose_shift_mul_asc b x
  have h' : b.centralBinom * (2 ^ a * oddProduct b a) =
      b.centralBinom * (a.centralBinom * ((b + x + 1).ascFactorial m *
        (2 * b + 1).ascFactorial x)) := by
    rw [← h, hsplit]
    calc
      _ = a.centralBinom * ((b + x + 1).ascFactorial m *
        ((2 * b + x).choose b * (b + 1).ascFactorial x)) := by ac_rfl
      _ = _ := by rw [hc]; ac_rfl
  have h'' := Nat.eq_of_mul_eq_mul_left (Nat.centralBinom_pos b) h'
  rw [ascFactorial_even_odd, show x / 2 = s by rfl, show (x + 1) / 2 = t by rfl,
    show 2 ^ a = 2 ^ s * 2 ^ e by rw [← pow_add, ← hE],
    show oddProduct b a = oddProduct b t * oddProduct (b + t) (m + s) by
      rw [← oddProduct_add, ← hL]] at h''
  have hcancel : (2 ^ s * oddProduct b t) * (2 ^ e * oddProduct (b + t) (m + s)) =
      (2 ^ s * oddProduct b t) *
        (a.centralBinom * ((b + x + 1).ascFactorial m * (b + 1).ascFactorial s)) := by
    convert h'' using 1 <;> ac_rfl
  have hh := Nat.eq_of_mul_eq_mul_left (mul_pos (by positivity) (oddProduct_pos b t)) hcancel
  have hdiv : (b + x + 1).ascFactorial m * s ! ∣ 2 ^ e * oddProduct (b + t) (m + s) := by
    rw [hh]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_ascFactorial _ _)) _
  have hclose (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m + s) :
      2 * (b + x + 1 + i) < 2 * (b + t + j) + 1 + 2 * e ∧
      2 * (b + t + j) + 1 < 2 * (b + x + 1 + i) + 2 * e := by omega
  have hres := choose_dvd_lcm_mul_choose (e := e) (u := b + x) (v := b + t)
    (m := m) (s := s) (by dsimp [e]; omega) (by dsimp [e, s, t, m]; omega)
    (by dsimp [e, s, t, m]; omega) hclose hdiv
  rwa [show b + x + m = b + a by omega] at hres

private theorem lcmUpto_dvd_half_mul_choose (n : ℕ) :
    n.lcmUpto ∣ (n - n / 2).lcmUpto * n.choose (n / 2) := by
  have hnz := Nat.choose_ne_zero (n := n) (k := n / 2) (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) hnz)]
  intro p hp
  rw [factorization_mul_at (Nat.lcmUpto_ne_zero _) hnz, Nat.factorization_lcmUpto _ hp,
    Nat.factorization_lcmUpto _ hp]
  by_cases h : p.log n ≤ p.log (n - n / 2)
  · omega
  have hn : n ≠ 0 := by rintro rfl; simp at h
  let j := p.log n
  have hq : p ^ j ≤ n := Nat.pow_log_le_self _ hn
  have hlarge : n - n / 2 < p ^ j := by
    exact lt_of_not_ge (fun hle ↦ h (Nat.le_log_of_pow_le hp.one_lt hle))
  have hj : 0 < j := by dsimp [j]; omega
  have hprev : p ^ (j - 1) ≤ n - n / 2 := by
    have hstep : p ^ j = p ^ (j - 1) * p := by
      rw [← pow_succ, show j - 1 + 1 = j by omega]
    have hh := (Nat.mul_le_mul_left (p ^ (j - 1)) hp.two_le).trans (hstep ▸ hq)
    omega
  have hlog := Nat.le_log_of_pow_le hp.one_lt hprev
  have hc : 1 ≤ (n.choose (n / 2)).factorization p := by
    rw [Nat.factorization_choose hp (show n / 2 ≤ n by omega)
      (Nat.lt_succ_self (p.log n))]
    apply Finset.one_le_card.mpr
    refine ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, Nat.lt_succ_self _⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (by omega : n / 2 < p ^ j), Nat.mod_eq_of_lt hlarge]
    omega
  omega

/-- For every natural number `n`, the least common multiple of the positive integers
up to `n` is at most `4 ^ n`. -/
public theorem lcmUpto_le_four_pow (n : ℕ) : n.lcmUpto ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide
    have hchoose : n.choose (n / 2) ≤ 4 ^ (n / 2) := by
      by_cases he : n % 2 = 0
      · have hn' : n = 2 * (n / 2) := by omega
        simpa only [Nat.centralBinom_eq_two_mul_choose, ← hn'] using
          Nat.centralBinom_le_four_pow (n / 2)
      · have hn' : n = 2 * (n / 2) + 1 := by omega
        simpa only [← hn'] using Nat.choose_middle_le_pow (n / 2)
    calc
      _ ≤ (n - n / 2).lcmUpto * n.choose (n / 2) :=
        Nat.le_of_dvd (mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega)))
          (lcmUpto_dvd_half_mul_choose n)
      _ ≤ 4 ^ (n - n / 2) * 4 ^ (n / 2) :=
        Nat.mul_le_mul (ih _ (by omega)) hchoose
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]

private theorem choose_le_weighted_sum (m s : ℕ) :
    (m + s).choose s * 16 ^ m ≤ 17 ^ (m + s) := by
  have h := Finset.single_le_sum
    (s := range (m + s + 1))
    (f := fun i ↦ (1 : ℕ) ^ i * 16 ^ (m + s - i) * (m + s).choose i)
    (fun i _ ↦ Nat.zero_le _) (mem_range.mpr (show s < m + s + 1 by omega))
  calc
    _ = 1 ^ s * 16 ^ (m + s - s) * (m + s).choose s := by simp [mul_comm]
    _ ≤ _ := h
    _ = 17 ^ (m + s) := (add_pow (1 : ℕ) 16 (m + s)).symm

private theorem choose_mul_lcm_le_pow (a x : ℕ) (hx : x ≤ a) :
    (2 * (a - x / 2)).lcmUpto * (a - x + x / 2).choose (x / 2) ≤ 17 ^ a := by
  have he : a - x / 2 = (a - x) + ((x + 1) / 2) := by omega
  calc
    _ ≤ 4 ^ (2 * (a - x / 2)) * (a - x + x / 2).choose (x / 2) :=
      Nat.mul_le_mul_right _ (lcmUpto_le_four_pow _)
    _ = 16 ^ ((x + 1) / 2) * ((a - x + x / 2).choose (x / 2) * 16 ^ (a - x)) := by
      rw [pow_mul, show (4 : ℕ) ^ 2 = 16 by decide, he, pow_add]
      ac_rfl
    _ ≤ 17 ^ ((x + 1) / 2) * 17 ^ (a - x + x / 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (choose_le_weighted_sum _ _)
    _ = _ := by rw [← pow_add, show (x + 1) / 2 + (a - x + x / 2) = a by omega]

private theorem log_choose_lower (u m : ℕ) (hm : 0 < m) :
    (m : ℝ) * Real.log ((u + 1 : ℕ) / (m : ℝ)) + m - Real.log m - 1 ≤
      Real.log ((u + m).choose m : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) m (u + m)
  rw [show u + m + 1 - m = u + 1 by omega] at h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hh
  rw [Real.log_div (by positivity) hmR.ne']
  linarith only [hh, MathlibExt.NumberTheory.BreuschWanted.Internal.log_fact_upper
    (show 1 ≤ m by omega)]

private theorem log_exp_two_lt : Real.exp 2 < 15 / 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith only [Real.exp_pos 1, Real.exp_one_lt_d9,
    mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_d9]

private theorem log_le_scaled (u c : ℝ) (hu : 0 < u) (hc : 0 < c) :
    Real.log u + 1 ≤ u / c + Real.log c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hc)
  rw [Real.log_div hu.ne' hc.ne'] at h
  linarith

private theorem choose_gt_sixteen_pow {a b : ℕ} (hab : 8 * b < a) (hb : 40 ≤ b) :
    16 ^ b < (a + b).choose b := by
  have hbR : (40 : ℝ) ≤ b := by exact_mod_cast hb
  have haR : 8 * (b : ℝ) < a := by exact_mod_cast hab
  have hpos : (0 : ℝ) < b := by linarith
  have hr : (15 / 2 : ℝ) ≤ (↑(a + 1) : ℝ) / b := by
    rw [le_div_iff₀ hpos]
    push_cast
    linarith
  have hlog := (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < ↑(a + 1) / b)).2
    (log_exp_two_lt.trans_le hr)
  have hh := log_choose_lower a b (by omega)
  have hl := mul_le_mul_of_nonneg_left hlog.le hpos.le
  have hlogb := log_le_scaled (b : ℝ) 10 hpos (by norm_num)
  have h10 := MathlibExt.NumberTheory.BreuschWanted.Internal.log10_lt
  have h16 : Real.log 16 ≤ (2.8 : ℝ) := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have h16' := mul_le_mul_of_nonneg_left h16 hpos.le
  have hcmp : Real.log ((16 : ℝ) ^ b) < Real.log ((a + b).choose b : ℝ) := by
    rw [Real.log_pow]
    linarith only [hbR, hh, hl, hlogb, h10, h16']
  have hcn : (0 : ℝ) < (a + b).choose b := by
    exact_mod_cast Nat.choose_pos (n := a + b) (k := b) (by omega)
  exact_mod_cast (Real.log_lt_log_iff (by positivity) hcn).1 hcmp

private theorem choose_gt_seventeen_pow {a b x : ℕ} (ha : 400 ≤ a) (hx : 40 * x ≤ a)
    (hb : 15 * a < 2 * b) : 17 ^ a < (b + a).choose (a - x) := by
  let m := a - x
  have hm : 390 ≤ m := by dsimp [m]; omega
  have ham : a = x + m := by dsimp [m]; omega
  have hmR : (390 : ℝ) ≤ m := by exact_mod_cast hm
  have hma : 39 * (a : ℝ) ≤ 40 * (m : ℝ) := by
    exact_mod_cast (show 39 * a ≤ 40 * m by dsimp [m]; omega)
  have hbR : 15 * (a : ℝ) < 2 * b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < m := by linarith
  have hr : (15 / 2 : ℝ) ≤ (↑(b + x + 1) : ℝ) / m := by
    rw [le_div_iff₀ hpos]
    push_cast
    have hle : (m : ℝ) ≤ a := by exact_mod_cast (show m ≤ a from Nat.sub_le ..)
    linarith
  have hlog := (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < ↑(b + x + 1) / m)).2
    (log_exp_two_lt.trans_le hr)
  have hh := log_choose_lower (b + x) m (by omega)
  rw [add_assoc b x m, ← ham] at hh
  have hl := mul_le_mul_of_nonneg_left hlog.le hpos.le
  have hlogm := log_le_scaled (m : ℝ) 40 hpos (by norm_num)
  have h40 : Real.log 40 < 4 := by
    rw [show (40 : ℝ) = 2 ^ (2 : ℕ) * 10 by norm_num, Real.log_mul (by positivity)
      (by positivity), Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9, MathlibExt.NumberTheory.BreuschWanted.Internal.log10_lt]
  have h17 := MathlibExt.NumberTheory.BreuschWanted.Internal.log17_lt
  have h17' := mul_le_mul_of_nonneg_left h17.le (Nat.cast_nonneg a)
  have hcmp : Real.log ((17 : ℝ) ^ a) < Real.log ((b + a).choose m : ℝ) := by
    rw [Real.log_pow]
    linarith only [hmR, hma, hh, hl, hlogm, h40, h17']
  have hcn : (0 : ℝ) < (b + a).choose m := by
    exact_mod_cast Nat.choose_pos (n := b + a) (k := m) (by dsimp [m]; omega)
  exact_mod_cast (Real.log_lt_log_iff (by positivity) hcn).1 hcmp

private theorem centralBinom_add_lt_mul_pow (b : ℕ) {a : ℕ} (ha : 0 < a) :
    (b + a).centralBinom < b.centralBinom * 4 ^ a := by
  have hstep (n : ℕ) : (n + 1).centralBinom < 4 * n.centralBinom := by
    apply Nat.lt_of_mul_lt_mul_left (a := n + 1)
    rw [Nat.succ_mul_centralBinom_succ]
    calc
      _ = (2 * (2 * n + 1)) * n.centralBinom := rfl
      _ < (4 * (n + 1)) * n.centralBinom :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.centralBinom_pos n)
      _ = _ := by ac_rfl
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  clear ha
  induction a with
  | zero => simpa [mul_comm] using hstep b
  | succ a ih =>
    rw [Nat.add_succ, pow_succ]
    calc
      _ < 4 * (b + (a + 1)).centralBinom := hstep (b + (a + 1))
      _ ≤ 4 * (b.centralBinom * 4 ^ (a + 1)) := Nat.mul_le_mul_left 4 ih.le
      _ = _ := by ac_rfl

private theorem shifted_choose_lower {b x : ℕ} (hb : 4 * x ≤ b) :
    9 ^ x * b.centralBinom ≤ 5 ^ x * (2 * b + x).choose b := by
  induction x with
  | zero => simp [Nat.centralBinom_eq_two_mul_choose]
  | succ x ih =>
    have he := Nat.choose_mul_succ_eq (2 * b + x) b
    rw [show 2 * b + x + 1 - b = b + x + 1 by omega] at he
    apply Nat.le_of_mul_le_mul_right (c := b + x + 1) _ (by omega)
    rw [pow_succ, pow_succ, ← add_assoc]
    calc
      _ = (9 ^ x * b.centralBinom) * (9 * (b + x + 1)) := by ac_rfl
      _ ≤ (5 ^ x * (2 * b + x).choose b) * (5 * (2 * b + x + 1)) :=
        Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = (5 ^ x * 5) * ((2 * b + x).choose b * (2 * b + x + 1)) := by ac_rfl
      _ = _ := by rw [he]; ac_rfl

private theorem pow_shift_lt_of_eq {a b x : ℕ} (ha : 0 < a) (hb : 4 * x ≤ b)
    (heq : (a + b).centralBinom = a.centralBinom * (x + 2 * b).choose b) :
    9 ^ x * a.centralBinom < 5 ^ x * 4 ^ a := by
  have hc := centralBinom_add_lt_mul_pow b ha
  rw [add_comm b a, heq, add_comm x (2 * b)] at hc
  have hl := shifted_choose_lower hb
  apply Nat.lt_of_mul_lt_mul_right (a := b.centralBinom)
  calc
    _ = (9 ^ x * b.centralBinom) * a.centralBinom := by ac_rfl
    _ ≤ (5 ^ x * (2 * b + x).choose b) * a.centralBinom := Nat.mul_le_mul_right _ hl
    _ = 5 ^ x * (a.centralBinom * (2 * b + x).choose b) := by ac_rfl
    _ < 5 ^ x * (b.centralBinom * 4 ^ a) :=
      Nat.mul_lt_mul_of_pos_left hc (by positivity)
    _ = _ := by ac_rfl

private theorem shift_pow_growth (x : ℕ) (hx : 11 ≤ x) :
    40 * (x + 1) * 5 ^ x ≤ 9 ^ x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction n with
  | zero => decide
  | succ n ih =>
    rw [← add_assoc, pow_succ, pow_succ]
    calc
      _ = (40 * (11 + n + 1 + 1) * 5) * 5 ^ (11 + n) := by ac_rfl
      _ ≤ (9 * (40 * (11 + n + 1))) * 5 ^ (11 + n) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 9 * (40 * (11 + n + 1) * 5 ^ (11 + n)) := by ac_rfl
      _ ≤ 9 * 9 ^ (11 + n) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem shift_pow_lt_index {a x : ℕ} (ha : 4 ≤ a)
    (h : 9 ^ x * a.centralBinom < 5 ^ x * 4 ^ a) :
    9 ^ x < a * 5 ^ x := by
  apply Nat.lt_of_mul_lt_mul_right (a := a.centralBinom)
  calc
    _ < 5 ^ x * 4 ^ a := h
    _ ≤ 5 ^ x * (a * a.centralBinom) :=
      Nat.mul_le_mul_left _ (Nat.four_pow_lt_mul_centralBinom _ ha).le
    _ = _ := by ac_rfl

private theorem prime_excludes_product {a b x p : ℕ} (hp : p.Prime)
    (hk : a + b < p) (hupper : p ≤ 2 * (a + b)) (ha : 2 * a < p) (hb : x + 2 * b < p) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  intro heq
  have hd : p ∣ (a + b).centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact hp.dvd_choose_add hk hk (by omega)
  rw [heq, Nat.centralBinom_eq_two_mul_choose, hp.dvd_mul] at hd
  exact hd.elim
    (fun h ↦ (hp.coprime_iff_not_dvd.1 (hp.coprime_choose_of_lt ha (by omega))) h)
    (fun h ↦ (hp.coprime_iff_not_dvd.1 (hp.coprime_choose_of_lt hb (by omega))) h)

private theorem prime_interval_excludes {a b x n : ℕ} (hn : 48 ≤ n)
    (hk : a + b ≤ n) (ha : 2 * a ≤ n) (hb : x + 2 * b ≤ n)
    (hupper : 9 * n ≤ 16 * (a + b)) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  have hN : (48 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨p, hp, hlo, hhi⟩ := MathlibExt.NumberTheory.BreuschWanted.breusch_prime_interval n hN
  have hlo' : n < p := by exact_mod_cast hlo
  have hupper' : 9 * (n : ℝ) ≤ 16 * ((a : ℝ) + b) := by exact_mod_cast hupper
  have hhi' : p ≤ 2 * (a + b) := by
    exact_mod_cast (show (p : ℝ) ≤ 2 * ((a : ℝ) + b) by linarith)
  exact prime_excludes_product hp (hk.trans_lt hlo') hhi' (ha.trans_lt hlo') (hb.trans_lt hlo')

private def initialLcm : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (initialLcm n)

private theorem lcmUpto_eq_initialLcm (n : ℕ) : n.lcmUpto = initialLcm n := by
  induction n with
  | zero => simp [Nat.lcmUpto, initialLcm]
  | succ n ih =>
    have h : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [Nat.lcmUpto, h, Finset.lcm_insert]
    exact congrArg (Nat.lcm (n + 1)) ih

private theorem small_second_index : ∀ b < 40, 0 < b →
    (2 * b).lcmUpto < (9 * b + 1).choose b := by
  simp only [lcmUpto_eq_initialLcm, Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the binomial and lcm bounds for all 400 × 11 pairs of indices.
private theorem small_first_index : ∀ a < 400, ∀ x < 11,
    2 ≤ x → 171 * x ≤ 121 * a →
    9 ^ x * a.centralBinom < 5 ^ x * 4 ^ a →
    (2 * (a - x / 2)).lcmUpto * (a - x + x / 2).choose (x / 2) <
      (max (5 * a + 1) 150).choose (a - x) := by
  simp only [lcmUpto_eq_initialLcm, Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_fast_choose]
  decide +kernel

/-- **No large solutions of the central binomial product equation with a dominant central factor.**
For natural numbers $a$, $b$, $x$ with $b \ge 1$, $x \ge 2$, $a + b \ge 150$ and
$a \ge \frac{171}{121} x$, we have
$\binom{2(a+b)}{a+b} \ne \binom{2a}{a}\binom{x+2b}{b}$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 12 (`integers-2026-A26-lem-12`). -/
public theorem centralBinom_add_ne_of_large_a (x a b : ℕ) (hx : 2 ≤ x) (hb : 0 < b)
    (hk : 150 ≤ a + b) (ha : 171 * x ≤ 121 * a) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b
    := by
  intro heq
  by_cases hsmall : 8 * b < a
  · have h := Nat.le_of_dvd (Nat.lcmUpto_pos _) (choose_dvd_lcm_of_eq hb heq)
    by_cases hb' : 40 ≤ b
    · have hl := (h.trans (lcmUpto_le_four_pow (2 * b)))
      rw [pow_mul, show (4 : ℕ) ^ 2 = 16 by decide] at hl
      exact (choose_gt_sixteen_pow hsmall hb').not_ge hl
    · have hl := (small_second_index b (by omega) hb).trans_le
        (Nat.choose_le_choose b (by omega : 9 * b + 1 ≤ a + b))
      exact hl.not_ge h
  by_cases hlarge : 4 * a < b
  · have hxa : x < a := by omega
    have hp := pow_shift_lt_of_eq (by omega) (by omega : 4 * x ≤ b) heq
    have h := Nat.le_of_dvd
      (mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega)))
      (choose_tail_dvd_lcm_of_eq hxa heq)
    by_cases ha' : 400 ≤ a
    · have hs : 40 * x ≤ a := by
        by_contra! hx'
        have hg := shift_pow_growth x (by omega)
        have hl := Nat.mul_le_mul_right (5 ^ x) (show a ≤ 40 * (x + 1) by omega)
        exact (shift_pow_lt_index (by omega : 4 ≤ a) hp).not_ge (hl.trans hg)
      by_cases hb' : 15 * a < 2 * b
      · exact (choose_gt_seventeen_pow ha' hs hb').not_ge
          (h.trans (choose_mul_lcm_le_pow a x hxa.le))
      · exact prime_interval_excludes (n := x + 2 * b)
          (by omega) (by omega) (by omega) le_rfl (by omega) heq
    · have hx' : x < 11 := by
        by_contra! hx'
        have h4 : 4 ≤ a := by omega
        have hg := shift_pow_growth x hx'
        have hl := Nat.mul_le_mul_right (5 ^ x) (show a ≤ 40 * (x + 1) by omega)
        exact (shift_pow_lt_index h4 hp).not_ge (hl.trans hg)
      have hl := (small_first_index a (by omega) x hx' hx ha hp).trans_le
        (Nat.choose_le_choose (a - x) (by omega : max (5 * a + 1) 150 ≤ b + a))
      exact hl.not_ge h
  exact prime_interval_excludes (n := max (a + b) (max (2 * a) (x + 2 * b)))
    (by omega) (by omega) (by omega) (by omega) (by omega) heq

end

end MetaMathlibExt
