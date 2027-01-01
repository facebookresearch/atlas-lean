/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Primes maximize the Erdős sum of primitive sets (Erdős Problem 164)

Erdős Problem 164: a set `A ⊆ ℕ` is primitive if no member divides another. Is `∑_{n ∈ A} 1/(n log
n)` maximized over all primitive sets when `A` is the set of primes?
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.PrimePow

public section

namespace MathlibExt.NumberTheory.PrimitiveSetErdosSumErdosProblem164Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #164, https://www.erdosproblems.com/164 (status PROVED
(LEAN)). UnsolvedMath record UM-30006746 (`EP-164`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Elements are `≥ 2` (for `1` the term is undefined, and `{1}` is the only primitive set containing
it). The target also asserts that the sum over `A` converges (Erdős 1935), so the inequality is
between genuine sums. Compared with the formal-conjectures statement `ErdosProblems/164.lean` (the
target adds the convergence clause to `erdos_164`; no code imported).
-/

/-- Erdős Problem 164: for every primitive set `A` of integers `≥ 2` (no element divides another),
the Erdős sum `∑_{a ∈ A} 1/(a log a)` converges and is at most `∑_p 1/(p log p)` over the
primes. -/
@[expose]
def primesMaximizeErdosSum : Prop :=
  ∀ A : Set ℕ, (∀ a ∈ A, 2 ≤ a) → (∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) →
    Summable (fun a : A => 1 / ((a : ℝ) * Real.log a)) ∧
      ∑' a : A, 1 / ((a : ℝ) * Real.log a) ≤
        ∑' p : {p : ℕ | p.Prime}, 1 / ((p : ℝ) * Real.log p)

open Finset Real MeasureTheory
open ArithmeticFunction hiding log id

private noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) * log n)

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg n) (log_natCast_nonneg n))

-- Here z t n is n^(-1-t) for n > 0. The shift log 2 / 2 in the bound below
-- will leave room for the exceptional contribution from prime powers.
private noncomputable def z (t : ℝ) (n : ℕ) : ℝ := exp (-(log n * t)) / n

private lemma z_nonneg (t : ℝ) (n : ℕ) : 0 ≤ z t n := by unfold z; positivity

private lemma z_mul (t : ℝ) (m n : ℕ) : z t (m * n) = z t m * z t n := by
  by_cases hm : m = 0
  · simp [hm, z]
  by_cases hn : n = 0
  · simp [hn, z]
  unfold z
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), add_mul, neg_add, exp_add]
  ring

private noncomputable def term (t : ℝ) (n : ℕ) : ℝ := log n * z t n

private lemma term_nonneg (t : ℝ) (n : ℕ) : 0 ≤ term t n :=
  mul_nonneg (log_natCast_nonneg n) (z_nonneg t n)

private lemma term_eq (t : ℝ) (n : ℕ) :
    term t n = log n / n * exp (-(log n * t)) := by unfold term z; ring

private lemma log_four : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]

-- Compare the first two nonzero pairs together: log 2 / 2 < log 3 / 3.
private lemma first_pairs {t : ℝ} (ht : 0 < t) :
    term t 3 + term t 5 ≤ term t 2 + term t 4 := by
  have hlog : log 3 / 3 + log 5 / 5 ≤ log 2 := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 3 ^ 5 * 5 ^ 3)
      (show (3 : ℝ) ^ 5 * 5 ^ 3 ≤ 2 ^ 15 by norm_num)
    rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow] at h
    norm_num at h
    linarith
  have h35 : exp (-(log 5 * t)) ≤ exp (-(log 3 * t)) := by
    gcongr; norm_num
  have h24 : 2 * exp (-(log 3 * t)) ≤ exp (-(log 2 * t)) + exp (-(log 4 * t)) := by
    have h : log 2 + log 4 ≤ log 3 + log 3 := by
      rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]
      exact log_le_log (by norm_num) (by norm_num)
    have hs : exp (-(log 3 * t)) ^ 2 ≤ exp (-(log 2 * t)) * exp (-(log 4 * t)) := by
      rw [sq, ← exp_add, ← exp_add, exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right h ht.le]
    have hpos := exp_pos (-(log 3 * t))
    have hp := exp_pos (-(log 2 * t))
    have hq := exp_pos (-(log 4 * t))
    nlinarith [sq_nonneg (exp (-(log 2 * t)) - exp (-(log 4 * t)))]
  simp only [term_eq, Nat.cast_ofNat]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h5 : 0 < log 5 := log_pos (by norm_num)
  rw [show log 4 / 4 = log 2 / 2 by rw [log_four]; ring]
  linarith only [mul_le_mul_of_nonneg_right hlog (exp_pos (-(log 3 * t))).le,
    mul_le_mul_of_nonneg_left h35 h5.le, mul_le_mul_of_nonneg_left h24 h2.le]

private lemma next_pair {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 4 ≤ k) :
    term t (k + 1) ≤ term t k := by
  have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 < (k : ℝ) := by linarith
  have h1 : 1 ≤ log k := by
    have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h4 := log_le_log (by norm_num) h
    rw [log_four] at h4
    linarith
  rw [term_eq, term_eq, Nat.cast_add, Nat.cast_one]
  refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
  · rw [div_le_div_iff₀ (by positivity) h0]
    have hb := log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / k by positivity)
    rw [log_div (by positivity) h0.ne', le_sub_iff_add_le, le_div_iff₀ h0] at hb
    nlinarith
  · gcongr; linarith

private lemma pairs_bound {t : ℝ} (ht : 0 < t) (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ range (2 * N), term t k ≤ 2 * ∑ k ∈ range N, term t (2 * k) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h0 : term t 0 = 0 := by simp [term]
    have h1 : term t 1 = 0 := by simp [term]
    norm_num [sum_range_succ, h0, h1]
    linarith [first_pairs ht]
  | succ N hN ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ]
    linarith [next_pair ht (k := 2 * N) (by omega)]

private lemma z_summable {t : ℝ} (ht : 0 < t) : Summable (z t) := by
  refine (summable_nat_rpow.mpr (show -t - 1 < -1 by linarith)).congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [z, Real.zero_rpow (show -t - 1 ≠ 0 by linarith)]
  rw [z, rpow_def_of_pos (by positivity), mul_sub, mul_neg, mul_one, exp_sub,
    exp_log (by positivity)]

private lemma double_term (t : ℝ) (n : ℕ) :
    exp (log 2 * t) * (2 * term t (2 * n)) = log 2 * z t n + term t n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term, z]
  unfold term
  rw [z_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)]
  have hz : exp (log 2 * t) * z t 2 = 1 / 2 := by
    simp only [z, Nat.cast_ofNat, ← mul_div_assoc, ← exp_add, add_neg_cancel, exp_zero]
  linear_combination 2 * (log 2 + log n) * z t n * hz

private lemma shift_bound {t T Z : ℝ} (ht : 0 < t) (hT : 0 ≤ T)
    (h : exp (log 2 * t) * T ≤ log 2 * Z + T) :
    t * T ≤ exp (-(log 2 / 2 * t)) * Z := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs := self_le_sinh_iff.mpr (show 0 ≤ log 2 / 2 * t by positivity)
  rw [sinh_eq] at hs
  have hs' : log 2 * t ≤ exp (log 2 / 2 * t) - exp (-(log 2 / 2 * t)) := by linarith
  have h' := mul_le_mul_of_nonneg_left h (exp_pos (-(log 2 / 2 * t))).le
  rw [← mul_assoc, ← exp_add, show -(log 2 / 2 * t) + log 2 * t = log 2 / 2 * t by ring] at h'
  apply le_of_mul_le_mul_left _ hl
  linarith only [h', mul_le_mul_of_nonneg_right hs' hT]

private lemma term_bound {t : ℝ} (ht : 0 < t) (N : ℕ) (hN : 3 ≤ N) :
    t * (∑ k ∈ range (2 * N), term t k) ≤ exp (-(log 2 / 2 * t)) * ∑' k, z t k := by
  refine shift_bound ht (sum_nonneg fun k _ => term_nonneg t k) ?_
  calc
    _ ≤ exp (log 2 * t) * (2 * ∑ k ∈ range N, term t (2 * k)) := by
      exact mul_le_mul_of_nonneg_left (pairs_bound ht N hN) (exp_pos _).le
    _ = log 2 * (∑ k ∈ range N, z t k) + ∑ k ∈ range N, term t k := by
      simp_rw [mul_sum, double_term, sum_add_distrib]
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left ((z_summable ht).sum_le_tsum _
          (fun k _ => z_nonneg t k)) (log_nonneg (by norm_num))
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun k _ _ => term_nonneg t k)

-- Multiplying the finite Mangoldt sum by a partial zeta sum counts a subset of the
-- divisor pairs (m, d) in the identity ∑ d ∣ m, Λ d = log m.
private lemma convolution_bound (D : Finset ℕ) (hD : ∀ d ∈ D, 2 ≤ d)
    (s : Finset ℕ) (t : ℝ) (N : ℕ) (hN : ∀ d ∈ D, ∀ n ∈ s, d * n < 2 * N) :
    (∑ d ∈ D, Λ d * z t d) * (∑ n ∈ s, z t n) ≤ ∑ k ∈ range (2 * N), term t k := by
  have hs : ∑ n ∈ s, z t n = ∑ n ∈ s.erase 0, z t n := by
    by_cases h : 0 ∈ s
    · rw [sum_erase_eq_sub h]; simp [z]
    · rw [erase_eq_of_notMem h]
  rw [hs]
  calc
    _ = ∑ p ∈ D ×ˢ s.erase 0, Λ p.1 * z t (p.1 * p.2) := by
      rw [sum_product, sum_mul]
      simp_rw [mul_sum, z_mul, mul_assoc]
    _ ≤ ∑ p ∈ (range (2 * N)).sigma Nat.divisors, Λ p.2 * z t p.1 := by
      refine sum_le_sum_of_injOn (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ (fun _ _ => le_rfl)
        (fun p _ _ => mul_nonneg vonMangoldt_nonneg (z_nonneg t p.1))
      · rintro ⟨d, m⟩ h ⟨d', n⟩ _ he
        have hd : 2 ≤ d := hD d (mem_product.mp h).1
        have h₁ : d * m = d' * n := congrArg Sigma.fst he
        have h₂ : d = d' := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
        subst d'
        rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h₁]
      · intro p hp
        obtain ⟨⟨d, n⟩, h, rfl⟩ := mem_image.mp hp
        obtain ⟨hd, hn⟩ := mem_product.mp h
        obtain ⟨hn0, hns⟩ := mem_erase.mp hn
        have hd0 : 2 ≤ d := hD d hd
        exact mem_sigma.mpr ⟨mem_range.mpr (hN d hd n hns), Nat.mem_divisors.mpr
          ⟨dvd_mul_right _ _, mul_ne_zero (by omega) hn0⟩⟩
    _ = _ := by simp_rw [sum_sigma, ← sum_mul, vonMangoldt_sum, term]

private lemma mangoldt_bound (D : Finset ℕ) (hD : ∀ d ∈ D, 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    t * (∑ d ∈ D, Λ d * z t d) ≤ exp (-(log 2 / 2 * t)) := by
  have hZ := (z_summable ht).tsum_pos (z_nonneg t) 1 (by simp [z])
  apply le_of_mul_le_mul_right _ hZ
  rw [← tsum_mul_left]
  refine ((z_summable ht).mul_left _).tsum_le_of_sum_le fun s => ?_
  rw [← mul_sum, mul_assoc]
  let N := D.sup id * s.sup id + 3
  refine (mul_le_mul_of_nonneg_left (convolution_bound D hD s t N ?_) ht.le).trans
    (term_bound ht N (by unfold N; omega))
  intro d hd n hn
  have h : d * n ≤ D.sup id * s.sup id := Nat.mul_le_mul (le_sup (f := id) hd) (le_sup (f := id) hn)
  unfold N
  omega

private noncomputable def charge (n d : ℕ) : ℝ :=
  Λ d / ((n : ℝ) * d * (log n + log d) ^ 2)

private lemma moment {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ in Set.Ioi 0, t * exp (-(r * t))) = 1 / r ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hr
  norm_num [div_pow] at h
  simpa only [one_div] using h

-- Integrate the finite Mangoldt estimate against z t n, keeping the shift in the denominator.
private lemma charge_bound (D : Finset ℕ) (hD : ∀ d ∈ D, 2 ≤ d) (n : ℕ) :
    ∑ d ∈ D, charge n d ≤ 1 / ((n : ℝ) * (log n + log 2 / 2)) := by
  let F (d : ℕ) (t : ℝ) := Λ d / ((n : ℝ) * d) * (t * exp (-((log n + log d) * t)))
  have hpos (d : ℕ) (hd : d ∈ D) : 0 < log n + log d :=
    add_pos_of_nonneg_of_pos (log_natCast_nonneg n) (log_pos (Nat.one_lt_cast.mpr (hD d hd)))
  have hF (d : ℕ) (hd : d ∈ D) : IntegrableOn (F d) (Set.Ioi 0) := by
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [moment (hpos d hd)]
    have := hpos d hd
    positivity
  have hr : 0 < log n + log 2 / 2 :=
    add_pos_of_nonneg_of_pos (log_natCast_nonneg n) (by positivity)
  calc
    _ = ∫ t : ℝ in Set.Ioi 0, ∑ d ∈ D, F d t := by
      rw [integral_finsetSum _ hF]
      refine sum_congr rfl fun d hd => ?_
      unfold F charge
      rw [integral_const_mul, moment (hpos d hd), div_mul_div_comm, mul_one]
    _ ≤ ∫ t : ℝ in Set.Ioi 0, (1 / (n : ℝ)) * exp (-(log n + log 2 / 2) * t) := by
      refine setIntegral_mono_on (integrable_finsetSum _ hF)
        ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).const_mul _) measurableSet_Ioi ?_
      intro t ht
      calc
        _ = z t n * (t * ∑ d ∈ D, Λ d * z t d) := by
          rw [mul_sum, mul_sum]
          apply sum_congr rfl
          intro d _
          unfold F z
          rw [add_mul, neg_add, exp_add]
          ring
        _ ≤ z t n * exp (-(log 2 / 2 * t)) :=
          mul_le_mul_of_nonneg_left (mangoldt_bound D hD ht) (z_nonneg t n)
        _ = _ := by
          unfold z
          rw [neg_mul, add_mul, neg_add, exp_add]
          ring
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
      rw [mul_zero, exp_zero, neg_div_neg_eq, div_mul_div_comm, mul_one]

private lemma prime_summable : Summable (fun p : {p : ℕ | p.Prime} => weight p) := by
  refine summable_of_sum_le (fun p => weight_nonneg p)
    (c := 1 / ((1 : ℕ) * (log (1 : ℕ) + log 2 / 2))) fun s => ?_
  have hs : ∀ d ∈ s.image Subtype.val, 2 ≤ d := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := mem_image.mp hd
    exact Nat.Prime.two_le p.property
  refine le_trans ?_ (charge_bound _ hs 1)
  rw [sum_image Subtype.val_injective.injOn]
  refine sum_le_sum fun p _ => le_of_eq ?_
  have hp : Nat.Prime p.val := p.property
  have hl : 0 < log p.val := log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hp0 := hp.pos
  simp only [charge, weight, Nat.cast_one, one_mul, log_one, zero_add, vonMangoldt_apply_prime hp]
  field_simp

-- A composite m sends its d-th part to m/d, except for the last part (d = m),
-- which goes to the prime base of m when m is a prime power.
private noncomputable def part (m d : ℕ) : ℝ := Λ d / ((m : ℝ) * log m ^ 2)

private def middle (m : ℕ) := (m.divisors.erase m).erase 1

private lemma split_weight {m : ℕ} (hm : 2 ≤ m) :
    weight m = (∑ d ∈ middle m, part m d) + part m m := by
  have hm0 : m ≠ 0 := by omega
  have hl : 0 < log m := log_pos (Nat.one_lt_cast.mpr hm)
  have h1 : 1 ∈ m.divisors.erase m :=
    mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩⟩
  rw [middle, sum_erase_eq_sub h1, show part m 1 = 0 by simp [part], sub_zero,
    sum_erase_add _ _ (Nat.mem_divisors.mpr ⟨dvd_refl _, hm0⟩)]
  unfold part weight
  rw [← sum_div, vonMangoldt_sum]
  field_simp

private lemma middle_facts {m d : ℕ} (h : d ∈ middle m) :
    d ∣ m ∧ 2 ≤ d ∧ d ≠ m ∧ 2 ≤ m / d ∧ m / d ≠ m := by
  simp only [middle, mem_erase, Nat.mem_divisors] at h
  obtain ⟨hd1, hdne, hd, hm0⟩ := h
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0)
  have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd) hd0
  have hq : m / d ≠ 1 := by
    intro heq
    have := Nat.div_mul_cancel hd
    rw [heq, one_mul] at this
    contradiction
  exact ⟨hd, by omega, hdne, by omega, (Nat.div_lt_self (by omega) (by omega)).ne⟩

private lemma middle_bound (C B : Finset ℕ)
    (hB : ∀ m ∈ C, ∀ n : ℕ, n ∣ m → 2 ≤ n → n ≠ m → n ∈ B) :
    ∑ m ∈ C, ∑ d ∈ middle m, part m d ≤ ∑ n ∈ B, ∑ d ∈ B, charge n d := by
  rw [sum_sigma', ← sum_product']
  refine sum_le_sum_of_injOn (fun p => (p.1 / p.2, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ hm ⟨m', d'⟩ hm' heq
    have h := (middle_facts (mem_sigma.mp hm).2).1
    have h' := (middle_facts (mem_sigma.mp hm').2).1
    have he := congrArg (fun q : ℕ × ℕ => q.1 * q.2) heq
    change m / d * d = m' / d' * d' at he
    rw [Nat.div_mul_cancel h, Nat.div_mul_cancel h'] at he
    have hd : d = d' := congrArg Prod.snd heq
    change m = m' at he
    rw [he, hd]
  · intro q hq
    obtain ⟨⟨m, d⟩, h, rfl⟩ := mem_image.mp hq
    obtain ⟨hm, hd⟩ := mem_sigma.mp h
    obtain ⟨hdm, hd2, hdm', hq2, hqm⟩ := middle_facts hd
    exact mem_product.mpr ⟨hB _ hm _ (Nat.div_dvd_of_dvd hdm) hq2 hqm, hB _ hm _ hdm hd2 hdm'⟩
  · rintro ⟨m, d⟩ h
    obtain ⟨hd, hd2, _, hq2, _⟩ := middle_facts (mem_sigma.mp h).2
    have he : ((m / d : ℕ) : ℝ) * d = m := by exact_mod_cast Nat.div_mul_cancel hd
    change part m d ≤ charge (m / d) d
    unfold part charge
    rw [← log_mul (by positivity) (by positivity), he]
  · exact fun q _ _ => div_nonneg vonMangoldt_nonneg (by positivity)

private noncomputable def extra (n k : ℕ) : ℝ :=
  weight n / (4 * n) * (n : ℝ)⁻¹ ^ k

private lemma extra_nonneg (n k : ℕ) : 0 ≤ extra n k :=
  mul_nonneg (div_nonneg (weight_nonneg n) (by positivity)) (by positivity)

private lemma power_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    part (p ^ (k + 2)) (p ^ (k + 2)) ≤ extra p k := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hl := log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  unfold part extra weight
  rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp, Nat.cast_pow, log_pow,
    Nat.cast_add, Nat.cast_ofNat, pow_add, inv_pow]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma last_bound (C B : Finset ℕ) (hC : ∀ m ∈ C, 2 ≤ m ∧ ¬m.Prime)
    (hB : ∀ m ∈ C, ∀ n : ℕ, n ∣ m → 2 ≤ n → n ≠ m → n ∈ B) :
    ∑ m ∈ C, part m m ≤ ∑ n ∈ B, ∑ k ∈ range (C.sup id), extra n k := by
  classical
  let k (m : ℕ) := m.factorization m.minFac - 2
  have key (m : ℕ) (hm : m ∈ C.filter IsPrimePow) : m.minFac ^ (k m + 2) = m := by
    obtain ⟨hm, hpow⟩ := mem_filter.mp hm
    obtain ⟨hm2, hnp⟩ := hC m hm
    have he := hpow.minFac_pow_factorization_eq
    have hk : 2 ≤ m.factorization m.minFac := by
      by_contra! h
      interval_cases m.factorization m.minFac
      · rw [pow_zero] at he; omega
      · rw [pow_one] at he
        exact hnp (Nat.prime_def_minFac.mpr ⟨hm2, he⟩)
    rwa [show k m + 2 = m.factorization m.minFac from Nat.sub_add_cancel hk]
  have he : (∑ m ∈ C, part m m) = ∑ m ∈ C with IsPrimePow m, part m m := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro m hm h
    have hnp : ¬IsPrimePow m := fun h' => h (mem_filter.mpr ⟨hm, h'⟩)
    simp [part, vonMangoldt_eq_zero_iff.mpr hnp]
  rw [he, ← sum_product']
  refine sum_le_sum_of_injOn (fun m => (m.minFac, k m)) ?_ ?_ ?_ (fun q _ _ => extra_nonneg _ _)
  · intro m hm n hn h
    have := congrArg (fun p : ℕ × ℕ => p.1 ^ (p.2 + 2)) h
    exact (key m hm).symm.trans (this.trans (key n hn))
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hp
    have hmC := (mem_filter.mp hm).1
    obtain ⟨hm2, hnp⟩ := hC m hmC
    have hlt := Nat.factorization_lt m.minFac (show m ≠ 0 by omega)
    have hle : m ≤ C.sup id := le_sup (f := id) hmC
    exact mem_product.mpr ⟨hB _ hmC _ (Nat.minFac_dvd m) (Nat.minFac_prime (by omega)).two_le
      (fun he => hnp (Nat.prime_def_minFac.mpr ⟨hm2, he⟩)), mem_range.mpr (by unfold k; omega)⟩
  · intro m hm
    have hm2 := (hC m (mem_filter.mp hm).1).1
    have hb := power_bound (Nat.minFac_prime (n := m) (by omega)) (k m)
    rw [key m hm] at hb
    exact hb

private lemma slack {n : ℕ} (hn : 2 ≤ n) :
    1 / ((n : ℝ) * (log n + log 2 / 2)) + weight n / (4 * (n - 1 : ℝ)) ≤ weight n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  have hl : 0 < log n := log_pos (by linarith)
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have he : log n ≤ ((n : ℝ) - 1) * log 2 := by
    have hp : n ≤ 2 ^ (n - 1) := by have := Nat.lt_two_pow_self (n := n - 1); omega
    have h := log_le_log (by positivity : 0 < (n : ℝ))
      (show (n : ℝ) ≤ (2 : ℝ) ^ (n - 1) by exact_mod_cast hp)
    rwa [log_pow, Nat.cast_sub (by omega), Nat.cast_one] at h
  unfold weight
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hn' h2.le]

private lemma total_bound (B : Finset ℕ) (hB : ∀ n ∈ B, 2 ≤ n) (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ d ∈ B, charge n d) + (∑ k ∈ range N, extra n k) ≤ weight n := by
  have h1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hr : (n : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hs := summable_geometric_of_lt_one (by positivity) hr
  refine le_trans (add_le_add (charge_bound _ hB n) ?_) (slack hn)
  unfold extra
  rw [← mul_sum]
  calc
    _ ≤ weight n / (4 * n) * ∑' k : ℕ, (n : ℝ)⁻¹ ^ k := by
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity))
        (div_nonneg (weight_nonneg n) (by positivity))
    _ = _ := by
      rw [tsum_geometric_of_lt_one (by positivity) hr]
      have hn0 : 0 < (n : ℝ) - 1 := by linarith
      have hr0 : 0 < 1 - (n : ℝ)⁻¹ := by linarith
      field_simp

private lemma finite_bound (A : Finset ℕ) (hA : ∀ a ∈ A, 2 ≤ a)
    (hprim : ∀ a ∈ A, ∀ b ∈ A, a ∣ b → a = b) :
    ∑ a ∈ A, weight a ≤ ∑' p : {p : ℕ | p.Prime}, weight p := by
  -- In the divisor closure S, every proper divisor ≥ 2 lies outside the antichain A.
  -- Thus the total weight of the composites C is at most the weight of B = S ∖ A.
  let S := (A.biUnion Nat.divisors).filter (2 ≤ ·)
  let C := S.filter (fun m => ¬m.Prime)
  let B := S \ A
  have hAS : A ⊆ S := by
    intro a ha
    have ha2 := hA a ha
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, ha, Nat.mem_divisors.mpr
      ⟨dvd_refl _, by omega⟩⟩, ha2⟩
  have hC (m : ℕ) (hm : m ∈ C) : 2 ≤ m ∧ ¬m.Prime := by
    obtain ⟨hm, hp⟩ := mem_filter.mp hm
    exact ⟨(mem_filter.mp hm).2, hp⟩
  have hB (n : ℕ) (hn : n ∈ B) : 2 ≤ n := (mem_filter.mp (mem_sdiff.mp hn).1).2
  have hdiv (m : ℕ) (hm : m ∈ C) (n : ℕ) (hd : n ∣ m) (hn : 2 ≤ n) (hne : n ≠ m) :
      n ∈ B := by
    obtain ⟨a, ha, hma⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp hm).1).1
    obtain ⟨hma, ha0⟩ := Nat.mem_divisors.mp hma
    have hna := dvd_trans hd hma
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨a, ha, Nat.mem_divisors.mpr ⟨hna, ha0⟩⟩, hn⟩, ?_⟩
    intro hnA
    exact hne (Nat.dvd_antisymm hd ((hprim n hnA a ha hna).symm ▸ hma))
  have hc : ∑ m ∈ C, weight m ≤ ∑ n ∈ B, weight n := by
    calc
      _ = ∑ m ∈ C, ((∑ d ∈ middle m, part m d) + part m m) :=
        sum_congr rfl fun m hm => split_weight (hC m hm).1
      _ ≤ (∑ n ∈ B, ∑ d ∈ B, charge n d) + ∑ n ∈ B, ∑ k ∈ range (C.sup id), extra n k := by
        rw [sum_add_distrib]
        exact add_le_add (middle_bound C B hdiv) (last_bound C B hC hdiv)
      _ ≤ _ := by
        rw [← sum_add_distrib]
        exact sum_le_sum fun n hn => total_bound B hB _ (hB n hn)
  have hp : ∑ p ∈ S with p.Prime, weight p ≤ ∑' p : {p : ℕ | p.Prime}, weight p := by
    rw [← sum_subtype_eq_sum_filter]
    exact prime_summable.sum_le_tsum _ (fun p _ => weight_nonneg p)
  have hsplit := sum_filter_add_sum_filter_not S Nat.Prime weight
  have hsub := sum_sdiff (f := weight) hAS
  unfold C B at hc
  linarith only [hp, hc, hsplit, hsub]

/--
Resolved true: Erdős proved in 1935 that the sum converges for every primitive set, and Lichtman
proved that it is maximized by the primes (a simpler proof is due to Alexeev, Barreto, Li, Lichtman,
Price, Shah, Tang and Tao); erdosproblems.com/164 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #164, https://www.erdosproblems.com/164 (status PROVED (LEAN)); resolution:
J. D. Lichtman, A proof of the Erdős primitive set conjecture, arXiv:2202.02384 (2022), abstract:
answers Erdős's question in the affirmative; convergence for every primitive set: P. Erdős, J.
London Math. Soc. (1935), 126-128; erdosproblems.com/164, https://arxiv.org/abs/2202.02384.
-/
public theorem primesMaximizeErdosSum_holds : primesMaximizeErdosSum := by
  intro A hA hprim
  have hbound (s : Finset A) : ∑ a ∈ s, weight a ≤ ∑' p : {p : ℕ | p.Prime}, weight p := by
    have hs : ∀ a ∈ s.image Subtype.val, a ∈ A := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      exact b.property
    rw [← sum_image (f := weight) (g := Subtype.val) Subtype.val_injective.injOn]
    exact finite_bound _ (fun a ha => hA a (hs a ha))
      (fun a ha b hb => hprim a (hs a ha) b (hs b hb))
  have hsum : Summable (fun a : A => weight a) :=
    summable_of_sum_le (fun a => weight_nonneg a) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

end MathlibExt.NumberTheory.PrimitiveSetErdosSumErdosProblem164Wanted
