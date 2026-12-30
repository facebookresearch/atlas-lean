/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Three consecutive integers with descending largest prime factors (Erdős Problem 372)

Erdős Problem 372: with `P(n)` the largest prime factor of `n`, there are infinitely many `n` with
`P(n) > P(n + 1) > P(n + 2)`.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import MathlibExt.NumberTheory.PrimeCounting.WeakPNTArithmeticProgression
import MathlibExt.NumberTheory.PrimeDivisors.QuadraticValues

@[expose] public section

namespace MathlibExt.NumberTheory.DescendingLargestPrimeFactorsErdosProblem372Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #372, https://www.erdosproblems.com/372 (status
PROVED). UnsolvedMath record UM-30006843 (`EP-372`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`P(n)` is written `n.primeFactors.sup id`, the maximum of `n.primeFactors` (`0` for `n ≤ 1`).
Compared with the formal-conjectures statement `ErdosProblems/372.lean` (equivalent; no code
imported).
-/

/-- Erdős Problem 372: there are infinitely many `n` with `P(n) > P(n + 1) > P(n + 2)`. -/
def infinitelyManyDescendingLargestPrimeFactors : Prop :=
  {n : ℕ | (n + 1).primeFactors.sup id < n.primeFactors.sup id ∧
    (n + 2).primeFactors.sup id < (n + 1).primeFactors.sup id}.Infinite

open Finset Real
open ArithmeticFunction hiding log

private abbrev P (x : ℕ) := x.primeFactors.sup id

private abbrev f (x : ℕ) := x ^ 2 - 2

private def primes (r t : ℕ) := (Ioc 0 t).filter fun p => p.Prime ∧ p % 8 = r

private def nonprimes (t : ℕ) := (Ioc 0 (t ^ 2)).filter fun d => ¬ d.Prime

-- Candidate divisors: 2, the odd split primes up to t, and nonprimes through t².
private def cover (t : ℕ) := ({2} ∪ primes 1 t) ∪ (primes 7 t ∪ nonprimes t)

-- The part of log (x² − 2) contributed by divisors in s, for x ≥ 2.
private noncomputable def mass (s : Finset ℕ) (x : ℕ) :=
  ∑ d ∈ s with d ∣ f x, Λ d

private noncomputable def weight (s : Finset ℕ) := ∑ d ∈ s, Λ d / (d : ℝ)

private lemma nonprimes_bound : ∃ B : ℝ, ∀ t, weight (nonprimes t) ≤ B := by
  let g (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / n
  have hs : Summable g := by
    refine (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr fun n => ?_
    have hn : (n : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [g, vonMangoldt.residueClass, hn]
  refine ⟨∑' n, g n, fun t => ?_⟩
  refine le_trans ?_ (hs.sum_le_tsum (nonprimes t) fun n _ => ?_)
  · exact sum_le_sum fun n hn => le_of_eq (by simp [g, (mem_filter.mp hn).2])
  · refine div_nonneg ?_ (Nat.cast_nonneg n)
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg

private lemma mertens {r : ℕ} (hr : r = 1 ∨ r = 7) :
    ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → |weight (primes r t) - log t / 4| ≤ C := by
  have hr8 : r < 8 := by omega
  have hu : IsUnit (r : ZMod 8) := by
    rw [ZMod.isUnit_iff_coprime]
    rcases hr with rfl | rfl <;> decide
  obtain ⟨C, hC⟩ := Chebyshev.exists_abs_sum_residueClass_div_sub_log_le _ hu
  obtain ⟨B, hB⟩ := nonprimes_bound
  refine ⟨C + B, fun t ht => ?_⟩
  let S := (Ioc 0 t).filter fun n => n % 8 = r
  have hm := hC t (by exact_mod_cast ht)
  have hφ : Nat.totient 8 = 4 := by decide
  have he : (∑ n ∈ Ioc 0 t, vonMangoldt.residueClass (r : ZMod 8) n / n) = weight S := by
    unfold weight S
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp [vonMangoldt.residueClass, Set.indicator_apply, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hr8, ite_div]
  rw [Nat.floor_natCast, hφ, Nat.cast_ofNat, he] at hm
  have hsub : S.filter (fun p => ¬p.Prime) ⊆ nonprimes t := by
    intro p hp
    simp only [S, nonprimes, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.1.1.2.trans (Nat.le_self_pow (by decide) _)⟩, hp.2⟩
  have hb : weight (S.filter (fun p => ¬p.Prime)) ≤ B :=
    (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
      div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)).trans (hB t)
  have hn : 0 ≤ weight (S.filter (fun p => ¬p.Prime)) :=
    sum_nonneg fun n _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hsplit : weight (primes r t) + weight (S.filter (fun p => ¬p.Prime)) = weight S := by
    rw [show primes r t = S.filter Nat.Prime by simp [S, primes, filter_filter, and_comm]]
    exact sum_filter_add_sum_filter_not S Nat.Prime _
  rw [abs_le] at hm ⊢
  constructor <;> linarith

private lemma dvd_f {d x : ℕ} (hx : 2 ≤ x) :
    d ∣ f x ↔ (d : ℤ) ∣ (x : ℤ) ^ 2 - 2 := by
  have h : 2 ≤ x ^ 2 := hx.trans (Nat.le_self_pow (by decide) _)
  unfold f
  rw [← Int.natCast_dvd_natCast, Int.natCast_sub h]
  norm_cast

private lemma roots {d : ℕ} (hd : IsPrimePow d) {x y : ℤ}
    (hx : (d : ℤ) ∣ x ^ 2 - 2) (hy : (d : ℤ) ∣ y ^ 2 - 2) :
    (d : ℤ) ∣ x - y ∨ (d : ℤ) ∣ x + y := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hd
  push_cast at hx hy ⊢
  have h := Nat.prime_iff_prime_int.mp hp
  have hxy : (p : ℤ) ^ k ∣ (x - y) * (x + y) := by
    rw [show (x - y) * (x + y) = (x ^ 2 - 2) - (y ^ 2 - 2) by ring]
    exact dvd_sub hx hy
  by_cases hk1 : k = 1
  · simpa [hk1] using h.dvd_or_dvd ((dvd_pow_self _ hk.ne').trans hxy)
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have hp' : p ∣ 2 := by exact_mod_cast h2
    have : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hp') hp.two_le
    subst p
    have h4 : (4 : ℤ) ∣ x ^ 2 - 2 :=
      (show (4 : ℤ) ∣ (↑(2 : ℕ) : ℤ) ^ k by
        simpa using (pow_dvd_pow (2 : ℤ) (show 2 ≤ k by omega))).trans hx
    have hx4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr h4
    push_cast at hx4
    exact (show ∀ z : ZMod 4, z ^ 2 - 2 ≠ 0 by decide) x hx4
  by_cases h₁ : (p : ℤ) ∣ x - y
  · left
    refine h.pow_dvd_of_dvd_mul_right k (fun h₂ => hp2 ?_) hxy
    have hpx : (p : ℤ) ∣ x := (h.dvd_or_dvd (show (p : ℤ) ∣ 2 * x by
      rw [show 2 * x = (x - y) + (x + y) by ring]
      exact dvd_add h₁ h₂)).resolve_left hp2
    simpa using dvd_sub (dvd_pow hpx (by decide : 2 ≠ 0)) ((dvd_pow_self _ hk.ne').trans hx)
  · exact Or.inr (h.pow_dvd_of_dvd_mul_left k h₁ hxy)

private lemma count_roots {a d : ℕ} (ha : 2 ≤ a) (hd : IsPrimePow d) (N : ℕ) :
    #((range N).filter fun i => d ∣ f (a + i)) ≤ 2 * (N / d + 1) := by
  have hd0 : 0 < d := hd.pos
  have : NeZero d := ⟨hd0.ne'⟩
  let R := (range N).filter fun i => d ∣ f (a + i)
  obtain hR | ⟨j, hj⟩ := R.eq_empty_or_nonempty
  · change #R ≤ _
    rw [hR, card_empty]; omega
  let S (v : ℕ) := (range N).filter fun i => i ≡ v [MOD d]
  have hS (v : ℕ) : #(S v) ≤ N / d + 1 := by
    unfold S
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd0]
    split <;> omega
  let z : ZMod d := -((a : ZMod d) + (a + j : ℕ))
  have hsub : R ⊆ S j ∪ S z.val := by
    intro i hi
    have h₁ := (dvd_f (by omega : 2 ≤ a + i)).mp (mem_filter.mp hi).2
    have h₂ := (dvd_f (by omega : 2 ≤ a + j)).mp (mem_filter.mp hj).2
    simp only [S, mem_union, mem_filter, (mem_filter.mp hi).1, true_and,
      ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    rcases roots hd h₁ h₂ with h | h
    · left
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h
      push_cast at he
      exact add_left_cancel (sub_eq_zero.mp he)
    · right
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h
      push_cast at he
      unfold z
      push_cast
      linear_combination he
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    rw [two_mul]; exact Nat.add_le_add (hS _) (hS _)))

private lemma sum_union_bound (s t : Finset ℕ) {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    ∑ d ∈ s ∪ t, g d ≤ (∑ d ∈ s, g d) + ∑ d ∈ t, g d := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => hg i)

private lemma cover_weight : ∃ B : ℝ, ∀ t : ℕ, 1 ≤ t → weight (cover t) ≤ log t / 2 + B := by
  obtain ⟨C, hC⟩ := mertens (Or.inl rfl)
  obtain ⟨D, hD⟩ := mertens (Or.inr rfl)
  obtain ⟨E, hE⟩ := nonprimes_bound
  have hu (s t : Finset ℕ) : weight (s ∪ t) ≤ weight s + weight t :=
    sum_union_bound _ _ fun n => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
  refine ⟨weight {2} + C + D + E, fun t ht => ?_⟩
  unfold cover
  refine (hu _ _).trans ((add_le_add (hu _ _) (hu _ _)).trans ?_)
  linarith [(abs_le.mp (hC t ht)).2, (abs_le.mp (hD t ht)).2, hE t]

private lemma cover_error : ∃ B : ℝ, ∀ t : ℕ, 2 ≤ t → ∑ d ∈ cover t, Λ d ≤ B * t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨log 4 + 4 + C, fun t ht => ?_⟩
  have hsub : cover t ⊆ Ioc 0 t ∪ nonprimes t := by
    intro d hd
    simp only [cover, primes, mem_union, mem_singleton, mem_filter, mem_Ioc] at hd ⊢
    rcases hd with (rfl | h) | (h | h)
    · exact Or.inl ⟨by decide, ht⟩
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr h
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  refine (sum_union_bound _ _ (fun _ => vonMangoldt_nonneg)).trans ?_
  rw [add_mul]
  apply add_le_add
  · simpa only [Chebyshev.psi, Nat.floor_natCast] using
      Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) t)
  · have h := hC ((t ^ 2 : ℕ) : ℝ)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)] at h
    exact h

private lemma sum_mass_bound (s : Finset ℕ) {a : ℕ} (ha : 2 ≤ a) (N : ℕ) :
    ∑ i ∈ range N, mass s (a + i) ≤ 2 * N * weight s + 2 * ∑ d ∈ s, Λ d := by
  unfold mass weight
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases h : Λ d = 0
  · simp [h]
  have hle : (#((range N).filter fun i => d ∣ f (a + i)) : ℝ) ≤
      2 * ((N : ℝ) / d + 1) := by
    have hcount := count_roots ha (vonMangoldt_ne_zero_iff.mp h) N
    refine le_trans (Nat.cast_le.mpr hcount) ?_
    push_cast
    gcongr
    exact Nat.cast_div_le
  refine (mul_le_mul_of_nonneg_right hle vonMangoldt_nonneg).trans ?_
  exact le_of_eq (by ring)

private lemma mass_upper : ∃ C : ℝ, ∀ a N : ℕ, 2 ≤ a → 1 ≤ N →
    ∑ i ∈ range N, mass (cover (4 * N)) (a + i) ≤ N * (log N + C) := by
  obtain ⟨B, hB⟩ := cover_weight
  obtain ⟨E, hE⟩ := cover_error
  refine ⟨log 4 + 2 * B + 8 * E, fun a N ha hN => ?_⟩
  refine (sum_mass_bound _ ha N).trans ?_
  have hw := hB (4 * N) (by omega)
  have he := hE (4 * N) (by omega)
  push_cast at hw he
  rw [Real.log_mul (by norm_num) (by positivity)] at hw
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg N), he]

private lemma shifted_root {p a : ℕ} (ha : 2 ≤ a) (hp : p.Prime)
    (hr : p % 8 = 1 ∨ p % 8 = 7) : ∃ v, ∀ i, i ≡ v [MOD p] → p ∣ f (a + i) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, hx⟩ := (Int.primes_dividing_quadratic_values hp).2.1.mpr (Or.inr hr)
  refine ⟨((x : ZMod p) - a).val, fun i hi => ?_⟩
  rw [dvd_f (by omega), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at hi
  push_cast at hx ⊢
  rwa [hi, add_sub_cancel]

private lemma common_roots {p q a N : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hq : q.Prime)
    (hp' : p % 8 = 1) (hq' : q % 8 = 7) (hN : 2 * (p * q) ≤ N) :
    (N : ℝ) / (2 * (p * q : ℝ)) ≤
      #((range N).filter fun i => p ∣ f (a + i) ∧ q ∣ f (a + 1 + i)) := by
  obtain ⟨v, hv⟩ := shifted_root ha hp (Or.inl hp')
  obtain ⟨w, hw⟩ := shifted_root (by omega : 2 ≤ a + 1) hq (Or.inr hq')
  obtain ⟨u, huv, huw⟩ := Nat.chineseRemainder ((Nat.coprime_primes hp hq).mpr (by omega)) v w
  have hsub : (range N).filter (fun i => i ≡ u [MOD p * q]) ⊆
      (range N).filter (fun i => p ∣ f (a + i) ∧ q ∣ f (a + 1 + i)) := by
    intro i hi
    obtain ⟨hi, hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hv _ ((hu.of_dvd (dvd_mul_right _ _)).trans huv),
      hw _ ((hu.of_dvd (dvd_mul_left _ _)).trans huw)⟩
  refine le_trans ?_ (Nat.cast_le.mpr (card_le_card hsub))
  have hd := Nat.mul_pos hp.pos hq.pos
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd]
  rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos (by decide : 0 < 2) hd)]
  norm_cast
  have hdiv := Nat.lt_div_mul_add (a := N) hd
  nlinarith [Nat.mul_le_mul_right (2 * (p * q))
    (Nat.le_add_right (N / (p * q)) (if u % (p * q) < N % (p * q) then 1 else 0))]

private lemma overlap {a N y : ℕ} (ha : 2 ≤ a) (hN : 2 * y ^ 2 ≤ N) :
    (N : ℝ) / 2 * weight (primes 1 y) * weight (primes 7 y) ≤
      ∑ i ∈ range N, mass (primes 1 y) (a + i) * mass (primes 7 y) (a + 1 + i) := by
  unfold mass weight
  simp_rw [sum_filter, sum_mul_sum]
  rw [mul_assoc, sum_mul_sum, mul_sum, sum_comm (s := range N)]
  refine sum_le_sum fun p hp => ?_
  rw [mul_sum, sum_comm (s := range N)]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨⟨_, hpy⟩, hpp, hp'⟩ := (show (0 < p ∧ p ≤ y) ∧ p.Prime ∧ p % 8 = 1 by
    simpa only [primes, mem_filter, mem_Ioc] using hp)
  obtain ⟨⟨_, hqy⟩, hqp, hq'⟩ := (show (0 < q ∧ q ≤ y) ∧ q.Prime ∧ q % 8 = 7 by
    simpa only [primes, mem_filter, mem_Ioc] using hq)
  have hle := common_roots (N := N) ha hpp hqp hp' hq' (by
    rw [sq] at hN
    exact le_trans (by gcongr) hN)
  simp_rw [ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (mul_nonneg vonMangoldt_nonneg
    vonMangoldt_nonneg))
  exact le_of_eq (by ring)

private lemma mass_bounds {x N y r : ℕ} (hr : r = 1 ∨ r = 7) (hy : 2 ≤ y)
    (hN : N = 2 * y ^ 2) (hx : N < x) (hx' : x ≤ 4 * N) :
    0 ≤ mass (primes r y) x ∧ mass (primes r y) x ≤ 12 * log y ∧
    mass (primes r y) x ≤ mass (cover (4 * N)) x ∧
    (P (f x) ≤ 4 * N → 2 * log N ≤ mass (cover (4 * N)) x) := by
  have hyN : y ≤ N := by nlinarith
  have hN0 : 0 < N := by omega
  have hfx : N ^ 2 ≤ f x := by
    have : N ^ 2 + 2 ≤ x ^ 2 := by nlinarith
    unfold f
    omega
  have hf0 : 0 < f x := lt_of_lt_of_le (by positivity) hfx
  have hu : f x ≤ (4 * N) ^ 2 := (Nat.sub_le _ _).trans (by gcongr)
  have hsub : primes r y ⊆ cover (4 * N) := by
    intro p hp
    simp only [primes, cover, mem_filter, mem_Ioc, mem_union, mem_singleton] at hp ⊢
    rcases hr with rfl | rfl
    · exact Or.inl (Or.inr ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩)
    · exact Or.inr (Or.inl ⟨⟨hp.1.1, hp.1.2.trans (by omega)⟩, hp.2⟩)
  refine ⟨sum_nonneg (fun _ _ => vonMangoldt_nonneg), ?_,
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub) (fun _ _ _ => vonMangoldt_nonneg),
    fun hs => ?_⟩
  · have hpow : 4 * N ≤ y ^ 6 := by
      rw [hN, show y ^ 6 = y ^ 4 * y ^ 2 by ring]
      have : 8 ≤ y ^ 4 := le_trans (by decide : 8 ≤ 2 ^ 4) (by gcongr)
      nlinarith
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hf0 : (0 : ℝ) < f x)
      (Nat.cast_le.mpr (hu.trans (show (4 * N) ^ 2 ≤ (y ^ 6) ^ 2 by gcongr)))
    rw [← vonMangoldt_sum] at hlog
    push_cast at hlog
    rw [log_pow, log_pow] at hlog
    norm_num at hlog
    have hdiv : (primes r y).filter (fun d => d ∣ f x) ⊆ (f x).divisors :=
      fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hf0.ne'⟩
    refine (sum_le_sum_of_subset_of_nonneg hdiv (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    linarith
  · have hdiv : (f x).divisors ⊆ (cover (4 * N)).filter (fun d => d ∣ f x) := by
      intro d hd
      have hdvd := Nat.dvd_of_mem_divisors hd
      refine mem_filter.mpr ⟨?_, hdvd⟩
      simp only [cover, nonprimes, primes, mem_union, mem_singleton, mem_filter, mem_Ioc]
      by_cases hp : d.Prime
      · have hdle : d ≤ 4 * N := le_trans
          (Finset.le_sup (f := id) (hp.mem_primeFactors hdvd hf0.ne')) hs
        have hd2 := (Int.primes_dividing_quadratic_values hp).2.1.mp
          ⟨x, (dvd_f (by omega : 2 ≤ x)).mp hdvd⟩
        rcases hd2 with rfl | hr₁ | hr₇
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨⟨hp.pos, hdle⟩, hp, hr₁⟩)
        · exact Or.inr (Or.inl ⟨⟨hp.pos, hdle⟩, hp, hr₇⟩)
      · exact Or.inr (Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hdvd hf0,
          (Nat.le_of_dvd hf0 hdvd).trans hu⟩, hp⟩)
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (↑(N ^ 2 : ℕ) : ℝ))
      (Nat.cast_le.mpr hfx)
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat, ← vonMangoldt_sum (n := f x)] at hlog
    exact hlog.trans (sum_le_sum_of_subset_of_nonneg hdiv (fun _ _ _ => vonMangoldt_nonneg))

private lemma smooth_pair_bound {x N y : ℕ} (hy : 2 ≤ y) (hN : N = 2 * y ^ 2)
    (hx : N < x) (hx' : x ≤ 2 * N)
    (h : P (f x) ≤ 4 * N ∨ P (f (x + 1)) ≤ 4 * N) :
    mass (primes 1 y) x * mass (primes 7 y) (x + 1) ≤
      12 * log y * (mass (cover (4 * N)) x + mass (cover (4 * N)) (x + 1) - 2 * log N) := by
  obtain ⟨hx₀, hx₁, hx₂, hx₃⟩ := mass_bounds (Or.inl rfl) hy hN hx (by omega)
  obtain ⟨hz₀, hz₁, hz₂, hz₃⟩ := mass_bounds (Or.inr rfl) hy hN
    (show N < x + 1 by omega) (by omega)
  rcases h with h | h
  · exact mul_le_mul hx₁ (by linarith [hx₃ h]) hz₀ (hx₀.trans hx₁)
  · rw [mul_comm (mass (primes 1 y) x)]
    exact mul_le_mul hz₁ (by linarith [hz₃ h]) hx₀ (hz₀.trans hz₁)

private lemma large_pair (b : ℕ) :
    ∃ x : ℕ, b < x ∧ x + 2 < P (f x) ∧ x + 2 < P (f (x + 1)) := by
  obtain ⟨A, hA⟩ := mertens (Or.inl rfl)
  obtain ⟨B, hB⟩ := mertens (Or.inr rfl)
  obtain ⟨C, hC⟩ := mass_upper
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨y, hy, hlog⟩ := ((Filter.eventually_ge_atTop (b + 2)).and
    (ht.eventually (Filter.eventually_gt_atTop (max (max (8 * A) (8 * B)) (3072 * C))))).exists
  change max (max (8 * A) (8 * B)) (3072 * C) < log y at hlog
  simp only [max_lt_iff] at hlog
  have hly : 0 < log y := log_pos (by exact_mod_cast (show 1 < y by omega))
  have hl₁ : log y / 8 ≤ weight (primes 1 y) := by
    linarith [(abs_le.mp (hA y (by omega))).1]
  have hl₇ : log y / 8 ≤ weight (primes 7 y) := by
    linarith [(abs_le.mp (hB y (by omega))).1]
  let N := 2 * y ^ 2
  let a := N + 1
  have hN : y ≤ N := by unfold N; nlinarith
  have ha : 2 ≤ a := by omega
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  by_contra! h
  have hsum : ∑ i ∈ range N, mass (primes 1 y) (a + i) * mass (primes 7 y) (a + 1 + i) ≤
      ∑ i ∈ range N, 12 * log y * (mass (cover (4 * N)) (a + i) +
        mass (cover (4 * N)) (a + 1 + i) - 2 * log N) := by
    refine sum_le_sum fun i hi => ?_
    rw [show a + 1 + i = a + i + 1 by omega]
    have hi' := mem_range.mp hi
    refine smooth_pair_bound (by omega) rfl (by omega) (by omega) ?_
    by_cases h₁ : P (f (a + i)) ≤ 4 * N
    · exact Or.inl h₁
    · exact Or.inr ((h (a + i) (by omega) (by omega)).trans (by omega))
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have hl := (overlap (N := N) (y := y) ha le_rfl).trans hsum
  have hu := add_le_add (hC a N ha (by omega)) (hC (a + 1) N (by omega) (by omega))
  have hlow : (N : ℝ) / 2 * (log y / 8) * (log y / 8) ≤
      (N : ℝ) / 2 * weight (primes 1 y) * weight (primes 7 y) := by
    have : 0 ≤ weight (primes 1 y) := le_trans (by positivity) hl₁
    gcongr
  have hfinal := (hlow.trans hl).trans (mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl)
    (show 0 ≤ 12 * log y by positivity))
  linarith only [hfinal, mul_lt_mul_of_pos_left hlog.2 (mul_pos hN₀ hly)]

private lemma descent {x : ℕ} (hx : 2 ≤ x) (h : x + 1 < P (f x))
    {z : ℕ} (hz : z + 1 = x ∨ x + 1 = z) (hz' : P x < P z) :
    P (f x + 1) < P (f x) ∧ P (f x + 2) < P (f x + 1) := by
  have hsq : 2 ≤ x ^ 2 := hx.trans (Nat.le_self_pow (by decide) x)
  have he : f x + 1 = (x - 1) * (x + 1) := by
    have hm : (x - 1) * (x + 1) + 1 = x ^ 2 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [show 2 + k - 1 = k + 1 by omega]
      ring
    unfold f
    omega
  have hP : P (f x + 1) = max (P (x - 1)) (P (x + 1)) := by
    unfold P
    rw [he, Nat.primeFactors_mul (by omega) (by omega), sup_union]
  have hle (n : ℕ) : P n ≤ n := Finset.sup_le fun _ hp => Nat.le_of_mem_primeFactors hp
  rw [hP, show f x + 2 = x ^ 2 from Nat.sub_add_cancel hsq]
  refine ⟨lt_of_le_of_lt (max_le ((hle _).trans (by omega)) (hle _)) h, ?_⟩
  rw [show P (x ^ 2) = P x by unfold P; rw [Nat.primeFactors_pow _ (by decide)]]
  rcases hz with rfl | rfl
  · exact lt_of_lt_of_le hz' (le_max_left _ _)
  · exact lt_of_lt_of_le hz' (le_max_right _ _)

private lemma consecutive_ne {x : ℕ} (hx : 2 ≤ x) : P x ≠ P (x + 1) := by
  have hmem (n : ℕ) (hn : 2 ≤ n) : P n ∈ n.primeFactors := by
    obtain ⟨p, hp, he⟩ := n.primeFactors.exists_mem_eq_sup (Nat.nonempty_primeFactors.mpr hn) id
    unfold P
    rw [he]
    exact hp
  intro he
  have hd := Nat.dvd_of_mem_primeFactors (hmem (x + 1) (by omega))
  rw [← he] at hd
  exact (Nat.prime_of_mem_primeFactors (hmem x hx)).not_dvd_one
    ((Nat.dvd_add_right (Nat.dvd_of_mem_primeFactors (hmem x hx))).mp hd)

/--
Resolved true: there are infinitely many such `n`. Not proved here: Balog proved more, that
`P(n) > P(n + 1) > P(n + 2)` for `≫ √x` integers `n ≤ x` for all large `x`, answering the conjecture
of Erdős and Pomerance; erdosproblems.com/372 lists the problem as proved. Source: T. F. Bloom,
Erdős Problems, Problem #372, https://www.erdosproblems.com/372 (status PROVED); resolution: A.
Balog, On triplets with descending largest prime factors, Studia Sci. Math. Hungar. (2001), 45-50,
the inequalities hold for ≫ √x integers n ≤ x for all large x (erdosproblems.com/372).
-/
public theorem infinitelyManyDescendingLargestPrimeFactors_holds :
    infinitelyManyDescendingLargestPrimeFactors := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨x, hx, hp, hq⟩ := large_pair (b + 2)
  have hbig (z : ℕ) (hz : b + 2 < z) : b < f z := by
    unfold f
    have : z ≤ z ^ 2 := Nat.le_self_pow (by decide) z
    omega
  rcases lt_or_gt_of_ne (consecutive_ne (show 2 ≤ x by omega)) with h | h
  · exact ⟨f x, descent (by omega) (by omega) (Or.inr rfl) h, hbig x hx⟩
  · exact ⟨f (x + 1), descent (by omega) hq (Or.inl rfl) h, hbig _ (by omega)⟩

end MathlibExt.NumberTheory.DescendingLargestPrimeFactorsErdosProblem372Wanted
