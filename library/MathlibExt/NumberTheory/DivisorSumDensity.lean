/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.Amicable
import Mathlib.Algebra.BigOperators.Field
public import MathlibExt.Data.Set.Density
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.PrimeCounting.DirichletDensityArithmeticProgression
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Divisibility of divisor sums

For every positive integer `N`, the natural numbers whose divisor sum is not divisible by `N`
have natural density zero. The proof sieves by primes congruent to `-1` modulo `N` that divide
the argument exactly once. We also prove that pairs satisfying the two fixed-coefficient
multiamicable equations have density zero when ordered by their smaller element.

## References

* S. Dimitrov, [*Generalizations of Amicable Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL28/Dimitrov/dimitrov16.pdf),
  Journal of Integer Sequences **28** (2025), Article 25.4.2, Theorem 5, pp. 6–7.
-/

set_option autoImplicit false

public section

namespace MathlibExt.NumberTheory.AmicableWanted

open Filter Finset
open scoped Topology

private lemma exists_large_sum {ι : Type*} {f : ι → ℝ} (hf : 0 ≤ f) (hs : ¬ Summable f)
    (B : ℝ) : ∃ s : Finset ι, B < ∑ i ∈ s, f i := by
  by_contra! h
  exact hs (summable_of_sum_le hf h)

-- Finite subsums approach their reciprocal sums as the exponent approaches one.
private lemma prime_series_tendsto_atTop :
    Tendsto (fun s : ℝ ↦ ∑' p : Nat.Primes, (p.val : ℝ) ^ (-s)) (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun B ↦ ?_
  obtain ⟨t, ht⟩ := exists_large_sum (fun p : Nat.Primes ↦ by positivity)
    Nat.Primes.not_summable_one_div B
  have hlim : Tendsto (fun s : ℝ ↦ ∑ p ∈ t, (p.val : ℝ) ^ (-s)) (𝓝[>] 1)
      (𝓝 (∑ p ∈ t, 1 / (p.val : ℝ))) := by
    apply tendsto_finsetSum
    intro p _
    have hp : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    simpa [one_div, Real.rpow_neg_one, Function.comp_def] using
      ((Real.continuousAt_const_rpow hp).comp (continuous_neg.continuousAt (x := (1 : ℝ)))).tendsto
        |>.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (eventually_gt_nhds ht), self_mem_nhdsWithin] with s hBs hs
  exact hBs.le.trans ((Nat.Primes.summable_rpow.mpr (by linarith [show 1 < s from hs])).sum_le_tsum
    t fun p _ ↦ by positivity)

private abbrev progressionPrimes (N : ℕ) := {p : ℕ // p.Prime ∧ p ≡ N - 1 [MOD N]}

private lemma not_summable_progression (N : ℕ) (hN : 1 ≤ N) :
    ¬ Summable (fun p : progressionPrimes N ↦ 1 / (p.val : ℝ)) := by
  intro h
  have hcop : (N - 1).Coprime N := (Nat.coprime_self_sub_left hN).2 (Nat.coprime_one_left N)
  have hratio :=
    MetaMathlibExt.NumberTheory.PrimeCounting.dirichlet_density_primes_arithmetic_progression
      (N - 1) N hN hcop
  have hφ := Nat.totient_pos.mpr hN
  have hprod := hratio.pos_mul_atTop (by positivity) prime_series_tendsto_atTop
  have hev := hprod.eventually_gt_atTop (∑' p : progressionPrimes N, 1 / (p.val : ℝ))
  have hright : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hgt, hs, hpos⟩ :=
    (hev.and (hright.and (prime_series_tendsto_atTop.eventually_gt_atTop 0))).exists
  change _ < ((∑' p : progressionPrimes N, (p.val : ℝ) ^ (-s)) /
    (∑' p : Nat.Primes, (p.val : ℝ) ^ (-s))) * _ at hgt
  rw [div_mul_cancel₀ _ hpos.ne'] at hgt
  apply hgt.not_ge
  have hle (p : progressionPrimes N) : (p.val : ℝ) ^ (-s) ≤ 1 / (p.val : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (mod_cast p.prop.1.one_le) (by linarith)
  exact (h.of_nonneg_of_le (fun p ↦ by positivity) hle).tsum_le_tsum hle h

-- Both error terms can be made small with the same finite set of primes.
private lemma exists_sieving_primes (N : ℕ) (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≡ N - 1 [MOD N]) ∧
      Real.exp (-(∑ p ∈ s, 1 / (p : ℝ))) < δ ∧ (∑ p ∈ s, 1 / (p : ℝ) ^ 2) < δ := by
  classical
  have hsquare : Summable (fun p : progressionPrimes N ↦ 1 / (p.val : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).subtype _
  obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp hsquare δ hδ
  let f (p : progressionPrimes N) : ℝ := 1 / p.val
  have hf : 0 ≤ f := fun p ↦ by dsimp [f]; positivity
  obtain ⟨v, hv⟩ := exists_large_sum hf (not_summable_progression N hN)
    (-Real.log δ + ∑ p ∈ u, f p)
  let t := (u ∪ v) \ u
  have hsum := sum_sdiff (f := f) (subset_union_left (s₂ := v) : u ⊆ u ∪ v)
  have hmono := sum_le_sum_of_subset_of_nonneg (f := f) (subset_union_right (s₁ := u) (s₂ := v))
    (fun p _ _ ↦ hf p)
  refine ⟨t.map (.subtype _), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := mem_map.mp hp
    exact q.prop
  · rw [sum_map, ← Real.exp_log hδ, Real.exp_lt_exp]
    change -(∑ p ∈ t, f p) < Real.log δ
    dsimp [t]
    linarith
  · rw [sum_map]
    have h := hu t sdiff_disjoint
    rwa [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun p _ ↦ by positivity)] at h

private lemma dvd_sigma_of_exact_factor {N p n : ℕ} (hN : 1 ≤ N) (hp : p.Prime)
    (hc : p ≡ N - 1 [MOD N]) (hd : p ∣ n) (hsq : ¬ p ^ 2 ∣ n) :
    N ∣ ArithmeticFunction.sigma 1 n := by
  obtain ⟨m, rfl⟩ := hd
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.2 fun hm ↦
    hsq (by simpa [pow_two] using Nat.mul_dvd_mul_left p hm)
  have hsum : ArithmeticFunction.sigma 1 p = p + 1 := by
    simpa [sum_range_succ, add_comm] using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsum]
  apply dvd_mul_of_dvd_left
  apply Nat.modEq_zero_iff_dvd.mp
  exact (hc.add_right 1).trans (by simp [Nat.sub_add_cancel hN, Nat.ModEq])

private lemma totient_ratio_le_exp (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ((∏ p ∈ s, p).totient : ℝ) / (∏ p ∈ s, p : ℕ) ≤ Real.exp (-(∑ p ∈ s, 1 / (p : ℝ))) := by
  let Q := ∏ p ∈ s, p
  have hQ : 0 < Q := prod_pos (fun p hp ↦ (hs p hp).pos)
  have hprod := Nat.totient_eq_mul_prod_factors Q
  rw [show Q.primeFactors = s from Nat.primeFactors_prod hs] at hprod
  have hreal := congrArg (fun r : ℚ ↦ (r : ℝ)) hprod
  push_cast at hreal
  change (Q.totient : ℝ) / Q ≤ _
  rw [hreal, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hQ.ne'), ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have : 1 ≤ (p : ℝ) := mod_cast (hs p hp).one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ this)
  · intro p _
    simpa [one_div, sub_eq_neg_add] using Real.add_one_le_exp (-(p : ℝ)⁻¹)

-- An exception is coprime to the product of the sieving primes, or divisible by a sieving square.
private lemma sieve_count_le (E : Set ℕ) (x : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (h₀ : 0 ∉ E)
    (he : ∀ n ∈ E, ∀ p ∈ s, p ∣ n → p ^ 2 ∣ n) :
    (E ∩ Set.Iio x).ncard ≤
      (∏ p ∈ s, p).totient * (x / (∏ p ∈ s, p) + 1) + ∑ p ∈ s, x / p ^ 2 := by
  classical
  let Q := ∏ p ∈ s, p
  let a := (Ico 0 x).filter (Q.Coprime ·)
  let b (p : ℕ) := (Ioc 0 x).filter (p ^ 2 ∣ ·)
  have hsub : E ∩ Set.Iio x ⊆
      (↑(a ∪ s.biUnion b) : Set ℕ) := by
    rintro n ⟨hn, hx⟩
    change n < x at hx
    by_cases hc : Q.Coprime n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, hx⟩, hc⟩)
    · change ¬ Nat.Coprime (∏ p ∈ s, p) n at hc
      rw [Nat.coprime_prod_left_iff] at hc
      push Not at hc
      obtain ⟨p, hp, hpn⟩ := hc
      have hd : p ∣ n := by simpa [(hs p hp).coprime_iff_not_dvd] using hpn
      have hsq : p ^ 2 ∣ n := he n hn p hp hd
      have hn0 : n ≠ 0 := fun h ↦ h₀ (h ▸ hn)
      exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, hx.le⟩, hsq⟩⟩)
  have hQ : 0 < Q := prod_pos fun p hp ↦ (hs p hp).pos
  have ha : a.card ≤ Q.totient * (x / Q + 1) := by
    simpa [a] using Nat.Ico_filter_coprime_le 0 x hQ.ne'
  calc
    _ ≤ (↑(a ∪ s.biUnion b) : Set ℕ).ncard := Set.ncard_le_ncard hsub
    _ = (a ∪ s.biUnion b).card := Set.ncard_coe_finset _
    _ ≤ a.card + (s.biUnion b).card := card_union_le _ _
    _ ≤ _ := add_le_add ha (by simpa [b, Nat.Ioc_filter_dvd_card_eq_div] using
      (card_biUnion_le (s := s) (t := b)))

private lemma sieve_small (E : Set ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (h₀ : 0 ∉ E) (he : ∀ n ∈ E, ∀ p ∈ s, p ∣ n → p ^ 2 ∣ n) {ε : ℝ}
    (hexp : Real.exp (-(∑ p ∈ s, 1 / (p : ℝ))) < ε / 3)
    (hsquare : (∑ p ∈ s, 1 / (p : ℝ) ^ 2) < ε / 3) :
    ∀ᶠ x : ℕ in atTop, ((E ∩ Set.Iio x).ncard : ℝ) < ε * x := by
  let Q := ∏ p ∈ s, p
  have hQ : 0 < Q := prod_pos fun p hp ↦ (hs p hp).pos
  have hφ : (Q.totient : ℝ) / Q < ε / 3 :=
    (totient_ratio_le_exp s hs).trans_lt hexp
  filter_upwards [eventually_ge_atTop Q] with x hx
  have hQ' : (0 : ℝ) < Q := mod_cast hQ
  have hx' : (Q : ℝ) ≤ x := mod_cast hx
  have hx0 := hQ'.trans_le hx'
  have h := Nat.cast_le (α := ℝ) |>.mpr (sieve_count_le E x s hs h₀ he)
  change _ ≤ ((Q.totient * (x / Q + 1) + ∑ p ∈ s, x / p ^ 2 : ℕ) : ℝ) at h
  push_cast at h
  apply h.trans_lt
  have hdiv : (↑(x / Q) : ℝ) + 1 ≤ 2 * ((x : ℝ) / Q) := by
    linarith [Nat.cast_div_le (α := ℝ) (m := x) (n := Q), (one_le_div hQ').2 hx']
  calc
    _ ≤ (Q.totient : ℝ) * (2 * (x / Q)) + ∑ p ∈ s, (x : ℝ) / (p : ℝ) ^ 2 := by
      apply add_le_add (mul_le_mul_of_nonneg_left hdiv (by positivity))
      exact sum_le_sum fun p _ ↦ by
        rw [← Nat.cast_pow]
        exact Nat.cast_div_le
    _ = (2 * (Q.totient / (Q : ℝ)) + ∑ p ∈ s, 1 / (p : ℝ) ^ 2) * x := by
      rw [add_mul, sum_mul]
      simp only [div_eq_mul_inv]
      ring_nf
    _ < ε * x := mul_lt_mul_of_pos_right (by linarith) hx0

/-- **A fixed positive integer divides the divisor sum of almost every natural number.** For
a natural number $l$ let $\sigma(l)$ denote the sum of the positive divisors of $l$, with
$\sigma(0) = 0$. Then for every positive integer $N$, the set of natural numbers $l$ such
that $N$ does not divide $\sigma(l)$ has natural density $0$.

Source: Stoyan Dimitrov, "Generalizations of Amicable
Numbers", Lemma 1. -/
theorem tendsto_density_not_dvd_sigma (N : ℕ)
    (hN : 1 ≤ N) :
    {l : ℕ | ¬ N ∣ ArithmeticFunction.sigma 1 l}.HasDensity 0 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, hexp, hsquare⟩ := exists_sieving_primes N hN (show 0 < ε / 3 by positivity)
  have h := sieve_small {l : ℕ | ¬ N ∣ ArithmeticFunction.sigma 1 l} s (fun p hp ↦ (hs p hp).1)
    (by simp) (fun n hn p hp hd ↦ by
      by_contra hsq
      exact hn (dvd_sigma_of_exact_factor hN (hs p hp).1 (hs p hp).2 hd hsq)) hexp hsquare
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx₁
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]


private abbrev σ := ArithmeticFunction.sigma 1

private noncomputable abbrev idx (n : ℕ) : ℝ := (σ n : ℝ) / n

private noncomputable def tail (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (D < ·), 1 / (d : ℝ)

private lemma idx_eq (n : ℕ) (hn : 0 < n) : idx n = ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  rw [idx, ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0, div_right_comm, div_self]
  exact_mod_cast hn.ne'

private lemma one_le_idx {n : ℕ} (hn : 0 < n) : 1 ≤ idx n := by
  rw [idx_eq _ hn]
  simpa using (single_le_sum (f := fun d : ℕ ↦ 1 / (d : ℝ)) (fun _ _ ↦ by positivity)
    (Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩))

private lemma tail_mono {D b n : ℕ} (hd : b ∣ n) (hn : n ≠ 0) : tail D b ≤ tail D n := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro d hd'
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors (mem_filter.mp hd').1).trans hd,
    hn⟩, (mem_filter.mp hd').2⟩

private lemma idx_close {b c D : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h : ∀ d ≤ D, d ∣ b ↔ d ∣ c) : |idx b - idx c| ≤ tail D b + tail D c := by
  let lo (n : ℕ) := n.divisors.filter (· ≤ D)
  have he : lo b = lo c := by
    ext d
    simp only [lo, mem_filter, Nat.mem_divisors, hb.ne', hc.ne', ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun ⟨hd, hD⟩ ↦ ⟨(h d hD).mp hd, hD⟩, fun ⟨hd, hD⟩ ↦ ⟨(h d hD).mpr hd, hD⟩⟩
  have hs (n : ℕ) (hn : 0 < n) : idx n = (∑ d ∈ lo n, 1 / (d : ℝ)) + tail D n := by
    rw [idx_eq _ hn]; symm
    simpa [lo, tail] using (sum_filter_add_sum_filter_not n.divisors (· ≤ D) (fun d ↦ 1 / (d : ℝ)))
  rw [hs _ hb, hs _ hc, he, add_sub_add_left_eq_sub]
  have h₁ : 0 ≤ tail D b := sum_nonneg fun _ _ ↦ by positivity
  have h₂ : 0 ≤ tail D c := sum_nonneg fun _ _ ↦ by positivity
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma sum_tail_le (D x : ℕ) :
    ∑ n ∈ Ioc 0 x, tail D n ≤ (∑ d ∈ Ioc D x, 1 / (d : ℝ)^2) * x := by
  calc
    _ = ∑ d ∈ Ioc D x, ∑ _n ∈ (Ioc 0 x).filter (d ∣ ·), 1 / (d : ℝ) := by
      apply sum_comm'
      intro n d
      simp only [mem_Ioc, mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hn,hnx⟩, ⟨hd,_⟩, hD⟩
        exact ⟨⟨⟨hn,hnx⟩,hd⟩, hD,(Nat.le_of_dvd hn hd).trans hnx⟩
      · rintro ⟨⟨⟨hn,hnx⟩,hd⟩,hD,_⟩
        exact ⟨⟨hn,hnx⟩, ⟨hd,hn.ne'⟩, hD⟩
    _ ≤ ∑ d ∈ Ioc D x, 1 / (d : ℝ)^2 * x := by
      apply sum_le_sum
      intro d _
      simp only [sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
      calc
        _ ≤ (x / (d : ℝ)) * (1 / d) := by gcongr; exact Nat.cast_div_le
        _ = _ := by ring
    _ = _ := (sum_mul ..).symm

private lemma markov_count {s : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ n ∈ s, 0 ≤ f n) (t : ℝ) :
    ((s.filter (fun n ↦ t < f n)).card : ℝ) * t ≤ ∑ n ∈ s, f n := by
  classical
  calc
    _ = ∑ _n ∈ s.filter (fun n ↦ t < f n), t := by simp
    _ ≤ ∑ n ∈ s.filter (fun n ↦ t < f n), f n := sum_le_sum fun _ hn ↦ (mem_filter.mp hn).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun n hn _ ↦ hf n hn

private lemma tail_exceptions {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∃ D : ℕ, ∀ x : ℕ,
    (((Ioc 0 x).filter (fun n ↦ η < tail D n)).card : ℝ) ≤ δ * x := by
  obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)) (η*δ) (mul_pos hη hδ)
  refine ⟨u.sup id, fun x ↦ ?_⟩
  have hd : Disjoint (Ioc (u.sup id) x) u := by
    exact disjoint_left.mpr fun d hd hdu ↦ (mem_Ioc.mp hd).1.not_ge (le_sup (f := id) hdu)
  have hs := hu _ hd
  rw [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)] at hs
  have hh := (markov_count (tail (u.sup id)) (s := Ioc 0 x)
    (fun n _ ↦ sum_nonneg fun _ _ ↦ by positivity) η).trans (sum_tail_le _ _)
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hs.le (Nat.cast_nonneg x))
  nlinarith

private lemma large_exceptions {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℕ, 0 < K ∧ ∀ x : ℕ, 0 < x →
    (((Ioc 0 x).filter (fun m ↦ (K : ℝ) < idx m)).card : ℝ) ≤ δ * x := by
  let z := ∑' n : ℕ, (1 : ℝ) / (n + 1)^2
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (z/δ))
  have hK' : 1 < (K : ℝ) := (le_max_left ..).trans_lt hK
  refine ⟨K, by exact_mod_cast (by linarith : (0:ℝ) < K), fun x hx ↦ ?_⟩
  have hs := sum_sigma_div_lt (x : ℝ) (by exact_mod_cast hx)
  rw [Nat.floor_natCast, show Icc 1 x = Ioc 0 x from Icc_add_one_left_eq_Ioc 0 x] at hs
  have hm := (markov_count idx (s := Ioc 0 x) (fun n _ ↦ by dsimp [idx]; positivity) K).trans hs.le
  have hz : z ≤ (K:ℝ) * δ := ((div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hK)).le
  change _ ≤ z * x at hm
  have := hm.trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg x))
  nlinarith


-- After removing a common exact prime factor p, the two cofactors have equal divisor sums.
private structure Removed (α β D B C m n : ℕ) (η : ℝ) where
  p : ℕ
  a : ℕ
  b : ℕ
  ppos : 0 < p
  bot : B ≤ p
  top : p ≤ C
  apos : 0 < a
  bpos : 0 < b
  left : m = p * a
  right : n = p * b
  sigma_eq : σ a = σ b
  identity : (1 : ℝ) + 1 / p = α / idx a + β / idx b
  congr : β * D.factorial ∣ α * a + β * b
  small : tail D b ≤ η

private lemma remove_prime {α β D B C m n p Q : ℕ} {η : ℝ} (hp : p.Prime)
    (hα : 0 < α) (hβ : 0 < β) (hαp : α < p) (hβp : β < p)
    (hB : B ≤ p) (hC : p ≤ C) (hm : 0 < m) (hn : 0 < n) (hpm : p ∣ m) (hsq : ¬ p^2 ∣ m)
    (he : σ m = σ n) (hs : σ m = α * m + β * n) (hmod : Q ∣ σ m)
    (hpQ : p * p ∣ Q) (hQ : p * (β * D.factorial) ∣ Q) (ht : tail D n ≤ η) :
    Nonempty (Removed α β D B C m n η) := by
  obtain ⟨a,rfl⟩ := hpm
  have hpa : ¬ p ∣ a := fun ha ↦ hsq (by simpa [pow_two] using Nat.mul_dvd_mul_left p ha)
  have hpα : ¬ p ∣ α := fun h ↦ hαp.not_ge (Nat.le_of_dvd hα h)
  have hpβ : ¬ p ∣ β := fun h ↦ hβp.not_ge (Nat.le_of_dvd hβ h)
  have hsum := hpQ.trans (hmod.trans (dvd_of_eq hs))
  have hpn : p ∣ n := by
    have hd := (dvd_mul_right p p).trans hsum
    have h := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right p a) α)).mp hd
    exact (hp.dvd_mul.mp h).resolve_left hpβ
  obtain ⟨b,rfl⟩ := hpn
  have hfactor : α * (p * a) + β * (p * b) = p * (α * a + β * b) := by ring
  rw [hfactor, Nat.mul_dvd_mul_iff_left hp.pos] at hsum
  have hpb : ¬ p ∣ b := by
    intro hb
    have hd := (Nat.dvd_add_left (dvd_mul_of_dvd_right hb β)).mp hsum
    exact hpa ((hp.dvd_mul.mp hd).resolve_left hpα)
  have hprime : σ p = p+1 := by
    simpa [sum_range_succ, add_comm] using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  have hmul {c : ℕ} (hc : ¬ p ∣ c) : σ (p*c) = (p+1) * σ c := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hc), hprime]
  rw [hmul hpa, hmul hpb] at he
  have hab := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) he
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left hm
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left hn
  have hcon := hQ.trans (hmod.trans (dvd_of_eq hs))
  rw [hfactor, Nat.mul_dvd_mul_iff_left hp.pos] at hcon
  refine ⟨⟨p,a,b,hp.pos,hB,hC,ha0,hb0,rfl,rfl,hab,?_,hcon,
    (tail_mono (dvd_mul_left b p) hn.ne').trans ht⟩⟩
  rw [hmul hpa, hfactor] at hs
  have hs' := congrArg (fun z : ℕ ↦ (z : ℝ)) hs
  push_cast at hs'
  have hσ : (σ a : ℝ) ≠ 0 := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 a ha0.ne').ne'
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [idx, div_div_eq_mul_div, ← hab]
  field_simp
  linarith only [hs']

private lemma inv_gap {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) : |u⁻¹ - v⁻¹| ≤ |u - v| := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  rw [inv_sub_inv' hu'.ne' hv'.ne', abs_mul, abs_mul, abs_inv, abs_inv,
    abs_of_pos hu', abs_of_pos hv', abs_sub_comm v u]
  calc
    _ ≤ 1 * |u-v| * 1 := by gcongr <;> apply inv_le_one_of_one_le₀ <;> assumption
    _ = _ := by ring

private lemma prime_gap {p q C : ℕ} (hp : 0 < p) (hq : 0 < q) (hpC : p ≤ C) (hqC : q ≤ C)
    (hne : p ≠ q) : 1 ≤ |(1 : ℝ) / p - 1 / q| * (C : ℝ)^2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he : (1/(p:ℝ)-1/(q:ℝ)) * ((p:ℝ)*q) = q-p := by field_simp
  have hab := congrArg abs he
  rw [abs_mul, abs_of_pos (mul_pos hp' hq')] at hab
  have h₁ : 1 ≤ |(q : ℝ)-p| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have : (p:ℝ)+1 ≤ q := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q-p)]; linarith
    · have : (q:ℝ)+1 ≤ p := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (q:ℝ)-p ≤ 0)]; linarith
  rw [← hab] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left (by rw [sq]; gcongr) (abs_nonneg _))

private lemma cofactor_injective {α β D B C m n m' n' : ℕ} {η : ℝ}
    (hβ : 0 < β) (hη : (β : ℝ) * (η + η) * C ^ 2 < 1)
    (r : Removed α β D B C m n η) (s : Removed α β D B C m' n' η) (ha : r.a = s.a) : m = m' := by
  have hc : r.b ≡ s.b [MOD D.factorial] := Nat.ModEq.mul_left_cancel' hβ.ne'
    (Nat.ModEq.add_left_cancel' (α*r.a) ((Nat.modEq_zero_iff_dvd.mpr r.congr).trans
      (Nat.modEq_zero_iff_dvd.mpr (ha ▸ s.congr)).symm))
  have he (d : ℕ) (hd : d ≤ D) : d ∣ r.b ↔ d ∣ s.b := by
    rcases d.eq_zero_or_pos with rfl | h
    · simp [r.bpos.ne', s.bpos.ne']
    exact hc.dvd_iff (Nat.dvd_factorial h hd)
  have hb := (inv_gap (one_le_idx r.bpos) (one_le_idx s.bpos)).trans
    ((idx_close r.bpos s.bpos he).trans (add_le_add r.small s.small))
  have hsub : 1/(r.p:ℝ) - 1/(s.p:ℝ) = β*((idx r.b)⁻¹-(idx s.b)⁻¹) := by
    have hr := r.identity
    rw [ha] at hr
    linear_combination (norm := ring_nf) hr - s.identity
  have hp : r.p = s.p := by
    by_contra hne
    have h := prime_gap r.ppos s.ppos r.top s.top hne
    rw [hsub, abs_mul, abs_of_nonneg (Nat.cast_nonneg β)] at h
    exact hη.not_ge (h.trans (by gcongr))
  rw [r.left, s.left, ha, hp]


private lemma interval_bound (E : Set ℕ) [DecidablePred (· ∈ E)] {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᶠ x : ℕ in atTop, ((E ∩ Set.Iio x).ncard : ℝ) < δ * x) :
    ∀ᶠ x : ℕ in atTop, (((Ioc 0 x).filter (· ∈ E)).card : ℝ) ≤ 2 * δ * x := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, eventually_ge_atTop 1] with x hx hx₁
  have hsub : (↑((Ioc 0 x).filter (· ∈ E)) : Set ℕ) ⊆ E ∩ Set.Iio (x+1) := by
    intro n hn
    obtain ⟨hi,he⟩ := mem_filter.mp hn
    exact ⟨he,Nat.lt_succ_of_le (mem_Ioc.mp hi).2⟩
  have hh := Set.ncard_le_ncard hsub (Set.finite_Iio (x+1) |>.subset Set.inter_subset_right)
  rw [Set.ncard_coe_finset] at hh
  change _ < δ * ((x+1 : ℕ) : ℝ) at hx
  push_cast at hx
  have hn : (1:ℝ) ≤ x := by exact_mod_cast hx₁
  have hh' := mul_le_mul_of_nonneg_left hn hδ
  exact (Nat.cast_le.mpr hh).trans (by nlinarith)

private lemma modulus_exceptions (Q : ℕ) (hQ : 0 < Q) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x : ℕ in atTop,
    (((Ioc 0 x).filter (fun m ↦ ¬ Q ∣ σ m)).card : ℝ) ≤ δ*x := by
  have h := tendsto_density_not_dvd_sigma Q hQ
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter,
    Set.ncard_Iio_nat, Metric.tendsto_nhds] at h
  have hh := h (δ/2) (by positivity)
  have h' := interval_bound {m : ℕ | ¬ Q ∣ σ m} (δ := δ/2) (by positivity) (by
    filter_upwards [hh, eventually_ge_atTop 1] with x hx hx₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)] at hx)
  simpa only [Set.mem_ofPred_eq, show 2 * (δ/2) = δ by ring] using h'

private lemma prime_exceptions (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ B < p) ∧ ∀ᶠ x : ℕ in atTop,
      (((Ioc 0 x).filter (fun m ↦ ¬ ∃ p ∈ s, p ∣ m ∧ ¬ p^2 ∣ m)).card : ℝ) ≤ δ*x := by
  classical
  let N := B+2
  obtain ⟨s, hs, hexp, hsquare⟩ := exists_sieving_primes N (by dsimp [N]; omega)
    (show 0 < (δ / 2) / 3 by positivity)
  let E := {m : ℕ | 0 < m ∧ ¬ ∃ p ∈ s, p ∣ m ∧ ¬ p^2 ∣ m}
  have h := sieve_small E s (fun p hp ↦ (hs p hp).1) (by simp [E])
    (fun n hn p hp hd ↦ by by_contra hsq; exact hn.2 ⟨p,hp,hd,hsq⟩) hexp hsquare
  refine ⟨s, fun p hp ↦ ⟨(hs p hp).1, ?_⟩, ?_⟩
  · have he := (hs p hp).2
    change p % (B+2) = (B+2-1) % (B+2) at he
    rw [Nat.mod_eq_of_lt (by omega : B+2-1 < B+2)] at he
    have := Nat.mod_le p (B+2)
    omega
  · filter_upwards [interval_bound E (δ := δ/2) (by positivity) h] with x hx
    have heq : (Ioc 0 x).filter (· ∈ E) = (Ioc 0 x).filter
        (fun m ↦ ¬ ∃ p ∈ s, p ∣ m ∧ ¬ p^2 ∣ m) := by
      ext m; simp [E]; tauto
    simpa only [heq, show 2*(δ/2) = δ by ring] using hx


private abbrev Pairs (α β x : ℕ) := {p : ℕ × ℕ // 0 < p.1 ∧ p.1 ≤ x ∧ p.1 < p.2 ∧
  σ p.1 = σ p.2 ∧ σ p.1 = α * p.1 + β * p.2}

private lemma fst_inj {α β x : ℕ} (hβ : 0 < β) :
    Function.Injective (fun p : Pairs α β x ↦ p.val.1) := by
  intro a b e
  change a.val.1 = b.val.1 at e
  have h₁ := a.prop.2.2.2.2
  have h₂ := b.prop.2.2.2.2
  rw [e] at h₁
  apply Subtype.ext
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_left hβ (Nat.add_left_cancel (h₁.symm.trans h₂)))

private lemma snd_inj {α β x : ℕ} (hα : 0 < α) :
    Function.Injective (fun p : Pairs α β x ↦ p.val.2) := by
  intro a b e
  change a.val.2 = b.val.2 at e
  have h₁ := a.prop.2.2.2.2.symm.trans a.prop.2.2.2.1
  have h₂ := b.prop.2.2.2.2.symm.trans b.prop.2.2.2.1
  rw [e] at h₁
  apply Subtype.ext
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hα (Nat.add_right_cancel (h₁.trans h₂.symm))) e

private lemma bounded_partner {α β x K : ℕ} (hβ : 0 < β) (p : Pairs α β x)
    (h : idx p.val.1 ≤ K) : p.val.2 ≤ K * x := by
  have h' : σ p.val.1 ≤ K * p.val.1 := by
    exact_mod_cast (div_le_iff₀ (by exact_mod_cast p.prop.1 : (0:ℝ) < p.val.1)).mp h
  have hs := p.prop.2.2.2.2
  exact (Nat.le_mul_of_pos_left _ hβ).trans ((Nat.le_add_left ..).trans
    ((hs ▸ h').trans (Nat.mul_le_mul_left _ p.prop.2.1)))

-- Remove four exceptional sets. The remaining pairs inject into cofactors at most x / B.
private lemma main_count (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (multiamicablePairCount α β x : ℝ) ≤ ε * x := by
  classical
  let δ := ε / 5
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, hk⟩ := large_exceptions hδ
  obtain ⟨B, hB⟩ := exists_nat_gt (max ((α+β+1 : ℕ):ℝ) (1/δ))
  have hB₁ : α+β+1 < B := by exact_mod_cast (le_max_left ..).trans_lt hB
  have hB₂ : 1 ≤ δ * B := by
    have := (div_lt_iff₀ hδ).mp ((le_max_right ..).trans_lt hB)
    linarith
  obtain ⟨s, hs, hs'⟩ := prime_exceptions B hδ
  let C := s.sup id + 1
  let η : ℝ := 1 / (4 * β * C^2)
  have hC : 0 < C := Nat.succ_pos _
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : (β:ℝ)*(η+η)*C^2 < 1 := by dsimp [η]; field_simp; nlinarith
  obtain ⟨D, hD⟩ := tail_exceptions hη (div_pos hδ (by exact_mod_cast hK : (0:ℝ) < K))
  let Q := C.factorial ^ 2 * (β * D.factorial)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  filter_upwards [modulus_exceptions Q hQ hδ, hs', eventually_ge_atTop 1] with x hm hp hx
  let T := Pairs α β x
  have : Finite T := Finite.of_injective (fun p : T ↦ (⟨p.val.1, p.prop.2.1⟩ : Set.Iic x))
    (fun _ _ e ↦ fst_inj hβ (congrArg Subtype.val e))
  let _ := Fintype.ofFinite T
  let U : Finset T := univ
  let L := U.filter fun p ↦ idx p.val.1 ≤ K
  let S := L.filter fun p ↦ ∃ r ∈ s, r ∣ p.val.1 ∧ ¬ r^2 ∣ p.val.1
  let M := S.filter fun p ↦ Q ∣ σ p.val.1
  let G := M.filter fun p ↦ tail D p.val.2 ≤ η
  have split {u : Finset T} (f : T → ℕ) (hf : Function.Injective f) (N : ℕ) (A : ℕ → Prop)
      (hn : ∀ p ∈ u, f p ∈ Ioc 0 N) :
      u.card ≤ (u.filter (fun p ↦ ¬ A (f p))).card + ((Ioc 0 N).filter A).card := by
    have hb : (u.filter (fun p ↦ A (f p))).card ≤ ((Ioc 0 N).filter A).card :=
      card_le_card_of_injOn f (fun p h ↦ mem_filter.mpr
        ⟨hn _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
        hf.injOn
    have he := card_filter_add_card_filter_not (s := u) (fun p ↦ A (f p))
    omega
  have mem₁ (p : T) : p.val.1 ∈ Ioc 0 x := mem_Ioc.mpr ⟨p.prop.1,p.prop.2.1⟩
  have l₁ : (U.card:ℝ) ≤ L.card + δ*x := by
    have h := split (u:=U) _ (fst_inj hβ) x (fun m ↦ (K:ℝ) < idx m) (fun p _ ↦ mem₁ p)
    simp only [not_lt] at h
    exact (Nat.cast_le.mpr h).trans (by push_cast; gcongr; exact hk x hx)
  have l₂ : (L.card:ℝ) ≤ S.card + δ*x := by
    have h := split (u:=L) _ (fst_inj hβ) x (fun m ↦ ¬∃ r ∈ s, r ∣ m ∧ ¬ r^2 ∣ m) (fun p _ ↦ mem₁ p)
    simp only [not_not] at h
    exact (Nat.cast_le.mpr h).trans (by push_cast; apply add_le_add le_rfl; convert hp using 4)
  have l₃ : (S.card:ℝ) ≤ M.card + δ*x := by
    have h := split (u:=S) _ (fst_inj hβ) x (fun m ↦ ¬Q ∣ σ m) (fun p _ ↦ mem₁ p)
    simp only [not_not] at h
    exact (Nat.cast_le.mpr h).trans (by push_cast; apply add_le_add le_rfl; convert hm using 4)
  have l₄ : (M.card:ℝ) ≤ G.card + δ*x := by
    have h := split (u:=M) _ (snd_inj hα) (K*x) (fun n ↦ η < tail D n) (by
      intro p hp
      have hL : p ∈ L := (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_Ioc.mpr ⟨p.prop.1.trans p.prop.2.2.1,bounded_partner hβ p (mem_filter.mp hL).2⟩)
    simp only [not_lt] at h
    have hh := hD (K*x)
    push_cast at hh
    rw [show δ / (K:ℝ) * (K * x) = δ * x by field_simp] at hh
    exact (Nat.cast_le.mpr h).trans (by push_cast; exact add_le_add le_rfl hh)
  have rem (p : T) (h : p ∈ G) : Nonempty (Removed α β D B C p.val.1 p.val.2 η) := by
    obtain ⟨hm₁,ht⟩ := mem_filter.mp h
    obtain ⟨hs₁,hq⟩ := mem_filter.mp hm₁
    obtain ⟨_,r,hr,hr₁,hr₂⟩ := mem_filter.mp hs₁
    have hpr := hs r hr
    have hc : r ≤ C := (le_sup (f := id) hr).trans (Nat.le_succ _)
    have hd := Nat.dvd_factorial hpr.1.pos hc
    apply remove_prime hpr.1 hα hβ (by omega) (by omega) hpr.2.le hc p.prop.1
      (p.prop.1.trans p.prop.2.2.1) hr₁ hr₂ p.prop.2.2.2.1 p.prop.2.2.2.2 hq _ _ ht
    · exact (Nat.mul_dvd_mul hd hd).trans (by
        simpa only [← pow_two] using dvd_mul_right (C.factorial^2) (β * D.factorial))
    · exact Nat.mul_dvd_mul (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) (dvd_refl _)
  let R (p : G) := (rem p.val p.property).some
  have hG : G.card ≤ x / B := by
    have h := Fintype.card_le_of_injective (fun p : G ↦ (⟨(R p).a, by
      refine ⟨(R p).apos, ?_⟩
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      exact (Nat.mul_le_mul_left _ (R p).bot).trans (by
        rw [mul_comm, ← (R p).left]; exact p.val.prop.2.1)
      ⟩ : Set.Icc 1 (x / B))) (by
        intro p q he
        apply Subtype.ext
        apply fst_inj hβ
        apply cofactor_injective hβ hη' (R p) (R q) (congrArg Subtype.val he))
    simpa using h
  have ha : (G.card : ℝ) ≤ δ * x := calc
    _ ≤ ((x / B : ℕ) : ℝ) := by exact_mod_cast hG
    _ ≤ (x : ℝ) / B := Nat.cast_div_le
    _ ≤ _ := by
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < B by omega) : (0:ℝ) < B)]
      nlinarith [mul_le_mul_of_nonneg_right hB₂ (Nat.cast_nonneg x)]
  change (Nat.card T : ℝ) ≤ ε*x
  rw [Nat.card_eq_fintype_card]
  change (U.card : ℝ) ≤ ε*x
  dsimp [δ] at l₁ l₂ l₃ l₄ ha
  linarith


/-- **Density zero of multiamicable pairs.** For positive integers `α, β`, the number $M(x)$ of
`(α, β)`-multiamicable pairs `m < n` with `m ≤ x` satisfies `M(x) = o(x)` as `x → ∞`.

Source: S. Dimitrov, *Generalizations of Amicable Numbers*, Journal of Integer Sequences 28
(2025), Article 25.4.2, Theorem 5, p. 6,
https://cs.uwaterloo.ca/journals/JIS/VOL28/Dimitrov/dimitrov16.pdf. -/
theorem multiamicablePairCount_isLittleO (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    (fun x : ℕ => (multiamicablePairCount α β x : ℝ)) =o[Filter.atTop]
      fun x : ℕ => (x : ℝ) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  simpa only [Real.norm_eq_abs, Nat.abs_cast] using main_count α β hα hβ hε

end MathlibExt.NumberTheory.AmicableWanted
