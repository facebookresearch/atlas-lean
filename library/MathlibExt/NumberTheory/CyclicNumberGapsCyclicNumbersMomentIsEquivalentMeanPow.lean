/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.CyclicNumberGaps
public import MathlibExt.NumberTheory.OppermannCyclicNumbers
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.NumberTheory.HardyRamanujanOmega
import MathlibExt.NumberTheory.PrimeNumberTheorem
import MathlibExt.NumberTheory.ShoupRoughDiscrepancy

/-!
# Generalized Taylor's law for cyclic numbers

For each natural number `k`, `MetaMathlibExt.cyclicNumbers_moment_isEquivalent_mean_pow`
relates the `k`-th moment of the first `n` cyclic numbers to the `k`-th power of their mean.

We count products of a cyclic number and a prime. For a cyclic product the multiplicity
is the number of distinct prime factors, while a noncyclic product has at most two such
representations. A lower bound from rough numbers makes the latter contribution negligible.
Concentration of the multiplicity and the prime number theorem yield a uniform limiting
distribution after division by the last cyclic number. Integrating gives the moments.

John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Theorem 1.
-/

open Asymptotics Filter Finset Topology Real

namespace MetaMathlibExt

noncomputable section

private instance decCyclic : DecidablePred IsCyclicNumber := fun n ↦ by
  unfold IsCyclicNumber
  infer_instance

private def cyc (N : ℕ) := (Ioc 0 N).filter IsCyclicNumber

private def mass (N : ℕ) := ∑ p ∈ N.primesLE, 1 / (p : ℝ)

-- Each such prime p gives one representation n = p * m with m cyclic.
private def fixes (n : ℕ) := n.primeFactors.filter (fun p ↦ IsCyclicNumber (n / p))

-- A forbidden pair of prime factors includes the diagonal for repeated factors.
private lemma obstacle {n : ℕ} (hn : 0 < n) (hc : ¬ IsCyclicNumber n) :
    ∃ q ∈ n.primeFactors, ∃ p ∈ insert q (q - 1).primeFactors, p * q ∣ n := by
  by_cases hs : Squarefree n
  · obtain ⟨p, hp, hpn, hφ⟩ := Nat.Prime.not_coprime_iff_dvd.mp
      (fun h ↦ hc ⟨hn, h⟩)
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self hn, one_mul] at hφ
    obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hφ
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hq'.one_lt) hd
    have := hq'.two_le
    refine ⟨q, hq, p, mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩), ?_⟩
    exact (Nat.coprime_primes hp hq').mpr (by omega) |>.mul_dvd_of_dvd_of_dvd hpn
      (Nat.dvd_of_mem_primeFactors hq)
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, h⟩ := hs
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans h, hn.ne'⟩,
      p, mem_insert_self .., h⟩

private lemma fixes_le {n : ℕ} (hn : 0 < n) (hc : ¬ IsCyclicNumber n) :
    (fixes n).card ≤ 2 := by
  obtain ⟨q, hq, p, hp, hd⟩ := obstacle hn hc
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hp' : p.Prime := (mem_insert.mp hp).elim (fun e ↦ e.symm ▸ hq')
    Nat.prime_of_mem_primeFactors
  suffices fixes n ⊆ {p, q} from
    (card_le_card this).trans (card_insert_le .. |>.trans (by simp))
  intro r hr
  obtain ⟨hr, h⟩ := mem_filter.mp hr
  have hr' := Nat.prime_of_mem_primeFactors hr
  by_contra hne
  simp only [mem_insert, mem_singleton, not_or] at hne
  have hc' := ((Nat.coprime_primes hr' hp').mpr hne.1).mul_right
    ((Nat.coprime_primes hr' hq').mpr hne.2)
  have hdiv : p * q ∣ n / r :=
    hc'.symm.dvd_of_dvd_mul_left (by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hr)]
      exact hd)
  refine Nat.Prime.not_coprime_iff_dvd.mpr ?_ h.2
  refine ⟨p, hp', (dvd_mul_right ..).trans hdiv, ?_⟩
  rcases mem_insert.mp hp with rfl | h
  · apply dvd_trans _ (Nat.totient_dvd_of_dvd hdiv)
    rw [← sq, Nat.totient_prime_pow hq' (by decide : 0 < 2)]
    simp
  · have H := Nat.totient_dvd_of_dvd ((dvd_mul_left q p).trans hdiv)
    rw [Nat.totient_prime hq'] at H
    exact (Nat.dvd_of_mem_primeFactors h).trans H

private lemma fixes_eq {n : ℕ} (hn : IsCyclicNumber n) : fixes n = n.primeFactors := by
  apply filter_true_of_mem
  intro p hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have h := Nat.div_dvd_of_dvd hd
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1 hd) (Nat.prime_of_mem_primeFactors hp).pos,
    hn.2.of_dvd_left h |>.of_dvd_right (Nat.totient_dvd_of_dvd h)⟩

private lemma variance (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((n.primeFactors.card : ℝ) - mass N) ^ 2 ≤ 3 * N * mass N := by
  have h : (Icc 1 N).filter Nat.Prime = N.primesLE := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  rw [← Icc_succ_left_eq_Ioc, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simpa only [show Order.succ (0 : ℕ) = 1 from rfl, h, mass, Nat.add_sub_cancel, Nat.add_comm 1]
    using Nat.omega_mean_square N

private def harm (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, 1 / (n : ℝ)

private lemma harm_eq (N : ℕ) : harm N = harmonic N := by
  rw [harm, ← Icc_succ_left_eq_Ioc, harmonic_eq_sum_Icc]
  simp

-- Each subset of the distinct prime factors gives a squarefree divisor. Counting
-- these divisors with weight 1/n bounds the contribution of large factor counts.
private lemma expMoment (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (2 : ℝ) ^ n.primeFactors.card / n ≤ harm N ^ 2 := by
  let f : ArithmeticFunction ℝ := ⟨fun n ↦ 1 / (n : ℝ), by simp⟩
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (f * f) n := by
      refine sum_le_sum fun n hn ↦ ?_
      have hn' := (mem_Ioc.mp hn).1.ne'
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * f b)]
      have h : ∑ d ∈ n.divisors with Squarefree d, 1 / (n : ℝ) =
          (2 : ℝ) ^ n.primeFactors.card / n := by
        rw [Nat.sum_divisors_filter_squarefree hn']
        simp [UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors, div_eq_mul_inv]
      rw [← h]
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity))
      exact sum_le_sum fun d hd ↦ by
        change _ ≤ 1 / (d : ℝ) * (1 / ((n / d : ℕ) : ℝ))
        rw [one_div_mul_one_div, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ ≤ _ := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, sq, harm, sum_mul]
      simp only [f, ArithmeticFunction.coe_mk]
      exact sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self N n))
          (by intros; positivity)) (by positivity)

private lemma harm_ge {N : ℕ} (hN : 0 < N) : 1 ≤ harm N := by
  have h := single_le_sum (f := fun n : ℕ ↦ 1 / (n : ℝ)) (s := Ioc 0 N)
    (fun _ _ ↦ by positivity) (mem_Ioc.mpr ⟨Nat.zero_lt_one, hN⟩)
  simpa [harm] using h

private lemma omegaBound (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (n.primeFactors.card : ℝ) ≤ 4 * log t + 2 * ((2 : ℝ) ^ n.primeFactors.card / t ^ 2) := by
  have ht' := zero_lt_one.trans_le ht
  have h := log_le_sub_one_of_pos
    (show 0 < (2 : ℝ) ^ n.primeFactors.card / t ^ 2 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at h
  push_cast at h
  linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) n.primeFactors.card)]

private lemma massUpper {N : ℕ} (hN : 0 < N) : mass N ≤ 8 * log (harm N) + 7 := by
  have ht := harm_ge hN
  have ht' := zero_lt_one.trans_le ht
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 ≤ mass N := sum_nonneg fun _ _ ↦ by positivity
  rcases hm.eq_or_lt with h | h
  · linarith [log_nonneg ht]
  have he : ∑ n ∈ Ioc 0 N, (2 : ℝ) ^ n.primeFactors.card ≤ N * harm N ^ 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (expMoment N) hN'.le)
    rw [mul_sum]
    refine sum_le_sum fun n hn ↦ ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
    rw [← mul_div_assoc, le_div_iff₀ hn', mul_comm _ (n : ℝ)]
    gcongr
    exact (mem_Ioc.mp hn).2
  have hu := sum_le_sum (s := Ioc 0 N) (fun n _ ↦ omegaBound n ht)
  rw [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, ← mul_sum,
    ← sum_div] at hu
  have hv := sum_le_sum (s := Ioc 0 N) (fun n _ ↦ show
      mass N ^ 2 ≤ ((n.primeFactors.card : ℝ) - mass N) ^ 2 +
        2 * mass N * n.primeFactors.card by nlinarith [sq_nonneg (n.primeFactors.card : ℝ)])
  rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hv
  have hu' := (div_le_iff₀ (by positivity : 0 < harm N ^ 2)).mpr he
  apply le_of_mul_le_mul_left _ (mul_pos hN' h)
  linarith only [hv, variance N, mul_le_mul_of_nonneg_left hu h.le,
    mul_le_mul_of_nonneg_left hu' h.le]

private def density (N : ℕ) := ∏ p ∈ N.primesLE, (1 - 1 / (p : ℝ))

private lemma densityLower (N : ℕ) : exp (-(2 * mass N)) ≤ density N := by
  rw [mass, mul_sum, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun p hp ↦ ?_
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
  have h : 0 < (p : ℝ) := by linarith
  have h' : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  rw [← log_le_log_iff (exp_pos _) h', log_exp]
  apply le_trans _ (one_sub_inv_le_log_of_pos h')
  rw [inv_eq_one_div, le_sub_comm, div_le_iff₀ h']
  field_simp
  nlinarith

private lemma massLower {N : ℕ} (hN : 0 < N) : log (harm N) ≤ 2 * mass N := by
  let f : ℕ →* ℝ := {
    toFun := fun a ↦ 1 / (a : ℝ)
    map_one' := by simp
    map_mul' := by simp [mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖1 / (p : ℝ)‖ < 1
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨hs, he⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (N + 1)
  let S := (N + 1).smoothNumbers
  have hd := densityLower N
  rw [exp_neg] at hd
  rw [log_le_iff_le_exp (zero_lt_one.trans_le (harm_ge hN))]
  have h := inv_anti₀ (by positivity) hd
  rw [inv_inv] at h
  apply le_trans _ h
  rw [density, Nat.primesLE_eq_filter_range, ← prod_inv_distrib]
  change harm N ≤ ∏ p ∈ (N + 1).primesBelow, (1 - f p)⁻¹
  rw [← he.tsum_eq, harm, ← sum_attach]
  let g (n : ↥(Ioc 0 N)) : S :=
    ⟨n, Nat.mem_smoothNumbers_of_lt (mem_Ioc.mp n.prop).1
      (Nat.lt_succ_of_le (mem_Ioc.mp n.prop).2)⟩
  have hi : Function.Injective g := fun _ _ h ↦ Subtype.ext (congrArg (fun a : S ↦ a.val) h)
  have h := hs.of_norm.sum_le_tsum ((Ioc 0 N).attach.image g)
    (fun a _ ↦ show 0 ≤ 1 / ((a : ℕ) : ℝ) by positivity)
  rw [sum_image hi.injOn] at h
  exact h

private lemma shifted (N : ℕ) (hN : 0 < N) :
    ∑ q ∈ N.primesLE, (((q - 1).primeFactors.card : ℝ) + 1) / q ≤
      (4 * log (harm N) + 1) * mass N + 2 := by
  have ht := harm_ge hN
  have ht' := zero_lt_one.trans_le ht
  have he : ∑ q ∈ N.primesLE, (2 : ℝ) ^ (q - 1).primeFactors.card / q ≤ harm N ^ 2 := by
    apply le_trans _ (expMoment N)
    apply sum_le_sum_of_injOn (fun q : ℕ ↦ q - 1)
    · intro a ha b hb e
      have := Nat.two_le_of_mem_primesLE ha
      have := Nat.two_le_of_mem_primesLE hb
      dsimp at e
      omega
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      have := Nat.two_le_of_mem_primesLE hq
      have := Nat.le_of_mem_primesLE hq
      rw [mem_Ioc]
      omega
    · intro q hq
      have := Nat.two_le_of_mem_primesLE hq
      exact div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast (show 0 < q - 1 by omega)) (by exact_mod_cast Nat.sub_le q 1)
    · intros
      positivity
  calc
    _ ≤ ∑ q ∈ N.primesLE, ((4 * log (harm N) + 1) * (1 / (q : ℝ)) +
        2 * ((2 : ℝ) ^ (q - 1).primeFactors.card / q) / harm N ^ 2) := by
      refine sum_le_sum fun q hq ↦ ?_
      apply le_trans (div_le_div_of_nonneg_right
        (add_le_add_left (omegaBound (q - 1) ht) 1) (Nat.cast_nonneg q))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← sum_div, ← mul_sum, mass]
      gcongr
      rw [div_le_iff₀ (by positivity)]
      gcongr

-- Discard multiples of the forbidden pairs from the rough numbers. For each q
-- the possible partners are q and the prime factors of q - 1, all subject to p > z.
private lemma roughBound {N z : ℕ} (hN : 0 < N) (hz : 0 < z) :
    (N : ℝ) * density z ≤ (cyc N).card + N / (z : ℝ) *
      ((4 * log (harm N) + 1) * mass N + 2) + 2 ^ z := by
  classical
  let B (q : ℕ) := (insert q (q - 1).primeFactors).filter (z < ·)
  let D (q p : ℕ) := (Ioc 0 N).filter (p * q ∣ ·)
  let S := (Ioc 0 N).filter (fun n ↦ n.IsRough z)
  have hs : S ⊆ cyc N ∪ N.primesLE.biUnion (fun q ↦ (B q).biUnion (D q)) := by
    intro n hn
    obtain ⟨hn, hr⟩ := mem_filter.mp hn
    by_cases hc : IsCyclicNumber n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, hc⟩)
    obtain ⟨q, hq, p, hp, hd⟩ := obstacle hr.pos hc
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hp' : p.Prime := (mem_insert.mp hp).elim (fun e ↦ e.symm ▸ hq')
      Nat.prime_of_mem_primeFactors
    have hqn := Nat.le_of_dvd hr.pos (Nat.dvd_of_mem_primeFactors hq)
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,
      Nat.mem_primesLE.mpr ⟨hqn.trans (mem_Ioc.mp hn).2, hq'⟩,
      mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hr.2 p hp' ((dvd_mul_right ..).trans hd)⟩,
        mem_filter.mpr ⟨hn, hd⟩⟩⟩)
  have hcount : (S.card : ℝ) ≤ (cyc N).card +
      ∑ q ∈ N.primesLE, ∑ p ∈ B q, ((D q p).card : ℝ) := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le ..).trans
      (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le)) _))
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hbound (q : ℕ) (hq : q ∈ N.primesLE) :
      ∑ p ∈ B q, ((D q p).card : ℝ) ≤
        N / (z : ℝ) * ((((q - 1).primeFactors.card : ℝ) + 1) / q) := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).pos
    calc
      _ ≤ ∑ _p ∈ B q, N / ((z : ℝ) * q) := by
        refine sum_le_sum fun p hp ↦ ?_
        have hzp := (mem_filter.mp hp).2
        have he : (D q p).card = N / (p * q) := by
          rw [← Nat.card_multiples']
          congr 1
          ext m
          simp only [D, mem_filter, mem_range, mem_Ioc]
          omega
        rw [he]
        apply le_trans (Nat.cast_div_le (α := ℝ) ..)
        rw [Nat.cast_mul]
        gcongr
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard := (card_filter_le _ (z < ·)).trans (card_insert_le q (q - 1).primeFactors)
        apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity))
        push_cast
        exact le_of_eq (by ring)
  have hd := MathlibExt.NumberTheory.rough_count_euler_discrepancy N z (Nat.cast_nonneg _)
  rw [Nat.floor_natCast, Nat.floor_natCast] at hd
  change |(S.card : ℝ) - N * density z| ≤ _ at hd
  have hp : (2 : ℝ) ^ z.primeCounting ≤ 2 ^ z :=
    pow_le_pow_right₀ (by norm_num) (by
      rw [← Nat.primesLE_card_eq_primeCounting]
      have h : z.primesLE ⊆ Ioc 0 z := fun p hp ↦
        mem_Ioc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
      simpa using card_le_card h)
  have hh := sum_le_sum hbound
  rw [← mul_sum] at hh
  linarith only [hcount, (abs_le.mp hd).1, hp, hh,
    mul_le_mul_of_nonneg_left (shifted N hN) (show 0 ≤ N / (z : ℝ) by positivity)]

private lemma eventuallySmall (C : ℝ) (j : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ j ≤ exp x := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one] with x hx
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at hx
  exact hx

private lemma enoughDensity (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ z : ℕ, 0 < z → (z : ℝ) ≤ t ^ 4 → C ≤ density z * t := by
  filter_upwards [tendsto_log_atTop.eventually (eventuallySmall (C * exp 14 * 5 ^ 16) 16),
    tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0] with t ht hl ht' z hz hzt
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hh : harm z ≤ 5 * log t := by
    rw [harm_eq]
    have h := log_le_log hz' hzt
    rw [log_pow] at h
    push_cast at h
    linarith [harmonic_le_one_add_log z]
  rw [exp_log ht'] at ht
  by_cases hc : 0 ≤ C
  · have hp := zero_lt_one.trans_le (harm_ge hz)
    have he : exp (2 * mass z) ≤ exp 14 * (5 * log t) ^ 16 := by
      calc
        _ ≤ exp (14 + (16 : ℕ) * log (harm z)) := by
          apply exp_le_exp.mpr
          push_cast
          linarith [massUpper hz]
        _ ≤ _ := by
          rw [exp_add, exp_nat_mul, exp_log hp]
          gcongr
    apply le_trans _ (mul_le_mul_of_nonneg_right (densityLower z) ht'.le)
    rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
    apply le_trans (mul_le_mul_of_nonneg_left he hc)
    rw [mul_pow]
    linarith only [ht]
  exact (le_of_not_ge hc).trans (mul_nonneg ((exp_pos _).le.trans (densityLower z)) ht'.le)

-- For t = log (harm N) take z = ⌊t^4⌋. Both the discrepancy and the discarded
-- multiples cost at most N/t each, while t times the sieve density tends to infinity.
private lemma massCount (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * N ≤ mass N * (cyc N).card := by
  have hH : Tendsto harm atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [harm_eq] using log_le_harmonic_floor n (Nat.cast_nonneg n)
  have hL := tendsto_log_atTop.comp hH
  filter_upwards [hL.eventually (enoughDensity (2 * C + 2)),
    hL.eventually (eventuallySmall 3 4), hL.eventually_ge_atTop 100,
    eventually_gt_atTop 0] with N hd he ht hN
  let t := log (harm N)
  change 100 ≤ t at ht
  change 3 * t ^ 4 ≤ exp t at he
  let z := ⌊t ^ 4⌋₊
  have h1 : 1 ≤ t := by linarith
  have ht' : 0 < t := by linarith
  have hz : 0 < z := Nat.floor_pos.mpr (one_le_pow₀ h1)
  have hz₁ : (z : ℝ) ≤ t ^ 4 := Nat.floor_le (by positivity)
  have hz₂ : t ^ 4 < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (2 : ℝ) ^ z * t ≤ N := by
    rw [← log_le_log_iff (by positivity) hN', log_mul (by positivity) ht'.ne', log_pow]
    have hh : exp t ≤ 1 + log N := by
      rw [exp_log (zero_lt_one.trans_le (harm_ge hN)), harm_eq]
      exact harmonic_le_one_add_log N
    have h4 : t ≤ t ^ 4 := le_self_pow₀ h1 (by decide)
    linarith [log_le_sub_one_of_pos ht', mul_le_mul_of_nonneg_left
      (show log 2 ≤ 1 by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) z)]
  have hb : N / (z : ℝ) * ((4 * t + 1) * mass N + 2) * t ≤ N := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hz),
      mul_assoc (N : ℝ)]
    apply mul_le_mul_of_nonneg_left _ hN'.le
    have hu : mass N ≤ 15 * t := by
      dsimp only [t] at ht ⊢
      linarith [massUpper hN]
    calc
      _ ≤ ((5 * t) * (15 * t) + 2) * t := by
        have hm : 0 ≤ mass N := sum_nonneg fun _ _ ↦ by positivity
        gcongr
        linarith
      _ ≤ z := by
        linarith [mul_le_mul_of_nonneg_right ht (pow_nonneg ht'.le 3),
          le_self_pow₀ h1 (by decide : (3 : ℕ) ≠ 0)]
  have hr := mul_le_mul_of_nonneg_right (roughBound hN hz) ht'.le
  have hl := mul_le_mul_of_nonneg_right (massLower hN) (Nat.cast_nonneg (α := ℝ) (cyc N).card)
  have hd' := mul_le_mul_of_nonneg_left (hd z hz hz₁) hN'.le
  dsimp only [t] at hr hb hpow
  simp only [Function.comp_apply] at hd'
  linarith only [hr, hl, hd', hb, hpow]

private def piR (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

private lemma primeEstimate {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |piR (t * x) - t * piR x| ≤ ε * piR x + B := by
  have hf := isEquivalent_nat_floor (R := ℝ)
  have hp : piR ~[atTop] (fun x ↦ x / log x) :=
    (MathlibExt.NumberTheory.PrimeNumberTheoremWanted.prime_number_theorem.comp_tendsto
      tendsto_nat_floor_atTop).trans (hf.div (hf.log tendsto_id))
  have hl : (fun x ↦ log (t * x)) ~[atTop] log := by
    have h : (log + fun _ ↦ log t) ~[atTop] log :=
      IsEquivalent.refl.add_isLittleO (isLittleO_const_left.mpr
        (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_log_atTop)))
    apply h.congr_left
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp [log_mul ht.ne' hx.ne', add_comm]
  have hv : (fun x ↦ piR (t * x)) ~[atTop] (fun x ↦ t * piR x) := by
    refine (hp.comp_tendsto (tendsto_id.const_mul_atTop ht)).trans ?_
    apply IsEquivalent.trans (IsEquivalent.refl (u := fun x : ℝ ↦ t * x) |>.div hl)
    apply ((IsEquivalent.refl (u := fun _ : ℝ ↦ t)).mul hp.symm).congr_left
    exact Eventually.of_forall fun x ↦ by simp [mul_div_assoc]
  obtain ⟨b, hb⟩ := eventually_atTop.1 (isLittleO_iff.1 hv hε)
  have hn (x : ℝ) : 0 ≤ piR x := Nat.cast_nonneg _
  refine ⟨piR b, hn b, fun x ↦ ?_⟩
  have hx : t * piR x ≤ piR x := mul_le_of_le_one_left (hn _) ht'
  rcases le_total b x with h | h
  · have hh := hb x h
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (hn x))] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hx hε.le).trans (le_add_of_nonneg_right (hn _)))
  · have mono : Monotone piR := fun _ _ h ↦
      Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
    have htx : piR (t * x) ≤ piR b := by
      by_cases hy : 0 ≤ x
      · exact mono ((mul_le_of_le_one_left hy ht').trans h)
      rw [piR, Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_ge hy))]
      exact Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.zero_le _))
    rw [abs_le]
    constructor <;> linarith [hn (t * x), mono h, mul_nonneg hε.le (hn x),
      mul_nonneg ht.le (hn x)]

private def products (M : ℕ) := ∑ n ∈ Ioc 0 M, ((fixes n).card : ℝ)

-- Count the same products by fixing their cyclic factor m first. Extending the
-- sum to N gives a common index set when comparing the cutoffs t * N and N.
private lemma products_eq {x : ℝ} {N : ℕ} (hx : x ≤ N) :
    products ⌊x⌋₊ = ∑ m ∈ cyc N, piR (x / m) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun m ↦ if IsCyclicNumber m then 1 else 0, ite_eq_right fun h ↦ (Nat.lt_irrefl 0) h.1⟩
  let g : ArithmeticFunction ℝ := ⟨fun p ↦ if p.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩
  have hp (M : ℕ) : (Ioc 0 M).filter Nat.Prime = M.primesLE := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  calc
    _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, (f * g) n := by
      refine sum_congr rfl fun n hn ↦ ?_
      have he : n.divisors.filter Nat.Prime = n.primeFactors := by
        ext p
        simp [Nat.mem_divisors, Nat.mem_primeFactors, (mem_Ioc.mp hn).1.ne', and_comm]
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b ↦ f a * g b)]
      simp only [fixes, ← he, ← sum_boole, sum_filter, f, g, ArithmeticFunction.coe_mk,
        mul_ite, mul_one, mul_zero]
    _ = ∑ m ∈ cyc ⌊x⌋₊, piR (x / m) := by
      rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, cyc, sum_filter]
      refine sum_congr rfl fun m _ ↦ ?_
      simp only [f, g, ArithmeticFunction.coe_mk, ite_mul, one_mul, zero_mul, sum_boole,
        hp, Nat.primesLE_card_eq_primeCounting, piR, Nat.floor_div_natCast]
    _ = _ := by
      have hm : ⌊x⌋₊ ≤ N := by simpa using Nat.floor_mono hx
      apply sum_subset (filter_subset_filter _ (Ioc_subset_Ioc_right hm))
      intro m hm' h
      obtain ⟨hm', hc⟩ := mem_filter.mp hm'
      have hu : ⌊x⌋₊ < m := lt_of_not_ge fun he ↦
        h (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hm').1, he⟩, hc⟩)
      rw [piR, Nat.floor_div_natCast, Nat.div_eq_of_lt hu]
      simp

private def scale (N : ℕ) := mass N * (cyc N).card

-- The mean square bound controls the error on the cyclic numbers by Cauchy–Schwarz.
-- The other products contribute at most 2N, negligible by massCount.
private lemma products_close {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M ≤ N,
      |products M - mass N * (cyc M).card| ≤ ε * scale N := by
  filter_upwards [massCount (4 / ε), massCount (12 / ε ^ 2)] with N h₁ h₂ M hM
  have hs : 0 ≤ scale N := mul_nonneg (sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
  have hs₁ : 2 * N ≤ ε / 2 * scale N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h₁
    unfold scale
    linarith
  have hs₂ : 3 * N * scale N ≤ (ε / 2 * scale N) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h₂
    change _ ≤ scale N * _ at h₂
    linarith only [mul_le_mul_of_nonneg_right h₂ hs]
  let w (n : ℕ) := (n.primeFactors.card : ℝ) - mass N
  have hsum : |∑ n ∈ cyc M, w n| ≤ ε / 2 * scale N := by
    have h := sum_mul_sq_le_sq_mul_sq (cyc M) (fun _ ↦ (1 : ℝ)) w
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    have hv : ∑ n ∈ cyc M, w n ^ 2 ≤ 3 * N * mass N :=
      (sum_le_sum_of_subset_of_nonneg
        ((filter_subset ..).trans (Ioc_subset_Ioc_right hM)) (fun _ _ _ ↦ sq_nonneg _)).trans
        (variance N)
    have hc : (cyc M).card ≤ (cyc N).card :=
      card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right hM))
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    apply le_trans h
    apply le_trans _ hs₂
    rw [scale, ← mul_assoc, mul_comm _ ((cyc N).card : ℝ)]
    exact mul_le_mul (by exact_mod_cast hc) hv (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have herr : |products M - ∑ n ∈ cyc M, (n.primeFactors.card : ℝ)| ≤ 2 * N := by
    rw [products, cyc, sum_filter, ← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs ..)
    calc
      _ ≤ ∑ _n ∈ Ioc 0 M, (2 : ℝ) := by
        refine sum_le_sum fun n hn ↦ ?_
        split_ifs with hc
        · simp [fixes_eq hc]
        rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast fixes_le (mem_Ioc.mp hn).1 hc
      _ ≤ _ := by simp [mul_comm, hM]
  dsimp only [w] at hsum
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm _ (mass N)] at hsum
  exact (abs_sub_le _ _ _).trans ((add_le_add (herr.trans hs₁) hsum).trans_eq (by ring))

private lemma products_dilate {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, |products ⌊t * N⌋₊ - t * products N| ≤
      ε * products N + ε * scale N := by
  obtain ⟨B, hB, h⟩ := primeEstimate ht ht' hε
  filter_upwards [massCount (B / ε)] with N hN
  have hcard : ((cyc N).card : ℝ) ≤ N := by
    exact_mod_cast (card_filter_le (Ioc 0 N) IsCyclicNumber).trans (by simp)
  have he : ((cyc N).card : ℝ) * B ≤ ε * scale N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hN
    rw [mul_comm, mul_comm ε, scale]
    exact (mul_le_mul_of_nonneg_left hcard hB).trans hN
  have hp := products_eq (le_refl (N : ℝ))
  rw [Nat.floor_natCast] at hp
  rw [products_eq (mul_le_of_le_one_left (Nat.cast_nonneg N) ht'), hp,
    mul_sum, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ m ∈ cyc N, (ε * piR (N / (m : ℝ)) + B) := by
      refine sum_le_sum fun m _ ↦ ?_
      rw [mul_div_assoc]
      exact h _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (le_refl _) he

private def cdf (N : ℕ) (t : ℝ) := ((cyc ⌊t * N⌋₊).card : ℝ) / (cyc N).card

-- The prime number theorem gives the dilation law for products. Replacing each
-- product count by its approximation introduces the same factor mass N on both sides.
private lemma cdf_limit {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Tendsto (fun N ↦ cdf N t) atTop (𝓝 t) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ := min (ε / 6) 1
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [products_close hd, products_dilate ht ht' hd, massCount 1,
    eventually_gt_atTop 0] with N h h₁ hs hN
  have hs' : 0 < scale N := (show 0 < 1 * (N : ℝ) by positivity).trans_le hs
  have h₂ : |products N - scale N| ≤ δ * scale N := h N le_rfl
  have h₃ := h ⌊t * N⌋₊ (by
    simpa using Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg N) ht'))
  have hu : products N ≤ 2 * scale N := by
    linarith only [(abs_le.mp h₂).2,
      mul_le_mul_of_nonneg_right (min_le_right (ε / 6) 1) hs'.le]
  have hm : 0 < mass N := pos_of_mul_pos_left hs' (Nat.cast_nonneg _)
  have hc : (0 : ℝ) < (cyc N).card := pos_of_mul_pos_right hs' hm.le
  have hdiv (x : ℝ) : x / (cyc N).card - t =
      (x - t * (cyc N).card) / (cyc N).card := by field_simp
  rw [Real.dist_eq, cdf, hdiv, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
  apply lt_of_mul_lt_mul_left _ hm.le
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm]
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 ht.le
  have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 ht.le
  have h₆ := mul_le_of_le_one_left (mul_pos hd hs').le ht'
  have h₇ : 5 * δ * scale N < ε * scale N :=
    mul_lt_mul_of_pos_right (by linarith [show δ ≤ ε / 6 from min_le_left _ _]) hs'
  have h₈ := mul_le_mul_of_nonneg_left hu hd.le
  rw [abs_lt]
  unfold scale at *
  constructor <;> linarith only [abs_le.mp h₁, abs_le.mp h₃, h₄, h₅, h₆, h₇, h₈]

open MeasureTheory

private lemma cdf_mono (N : ℕ) : Monotone (cdf N) := by
  intro x y h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (Ioc_subset_Ioc_right (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)))))))
    (Nat.cast_nonneg _)

private lemma integral_cdf_limit (k : ℕ) :
    Tendsto (fun N ↦ ∫ t in Set.Ioc (0 : ℝ) 1, t ^ k * cdf N t) atTop
      (𝓝 (1 / ((k : ℝ) + 1 + 1))) := by
  have h : (∫ t in Set.Ioc (0 : ℝ) 1, t ^ (k + 1)) = 1 / ((k : ℝ) + 1 + 1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  rw [← h]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((measurable_id.pow_const k).mul (cdf_mono n).measurable).aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne) (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hn : 0 ≤ cdf n t := by unfold cdf; positivity
    have hu : cdf n t ≤ 1 := by
      apply le_trans (cdf_mono n ht.2)
      rw [cdf, one_mul, Nat.floor_natCast]
      exact div_self_le_one _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht.1.le _) hn)]
    exact (mul_le_of_le_one_left hn (pow_le_one₀ ht.1.le ht.2)).trans hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [pow_succ]
    exact (cdf_limit ht.1 ht.2).const_mul _

private lemma card_cyc_pos {N : ℕ} (hN : 0 < N) : (0 : ℝ) < (cyc N).card := by
  have h : 1 ∈ cyc N := mem_filter.mpr ⟨mem_Ioc.mpr ⟨zero_lt_one, hN⟩,
    zero_lt_one, Nat.coprime_one_left _⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨1, h⟩)

-- The jump contributed by m begins at m/N. Integrating it gives the complement
-- of the corresponding normalized power, divided by the exponent.
private lemma integral_cdf {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (∫ t in Set.Ioc (0 : ℝ) 1, t ^ k * cdf N t) =
      (1 - (∑ m ∈ cyc N, (m : ℝ) ^ (k + 1)) / (cyc N).card / (N : ℝ) ^ (k + 1)) /
        ((k : ℝ) + 1) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f (m : ℕ) := (Set.Icc ((m : ℝ) / N) 1).indicator (fun t ↦ t ^ k)
  have he : Set.EqOn (fun t ↦ t ^ k * cdf N t)
      (fun t ↦ (∑ m ∈ cyc N, f m t) / (cyc N).card) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have hu : ⌊t * N⌋₊ ≤ N := by
      simpa using Nat.floor_mono (mul_le_of_le_one_left hn.le ht.2)
    have hs : (cyc N).filter (fun m : ℕ ↦ (m : ℝ) / N ≤ t) = cyc ⌊t * N⌋₊ := by
      ext m
      simp only [cyc, mem_filter, mem_Ioc, div_le_iff₀ hn,
        ← Nat.le_floor_iff (mul_nonneg ht.1 hn.le)]
      exact ⟨fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h ↦
        ⟨⟨⟨h.1.1, h.1.2.trans hu⟩, h.2⟩, h.1.2⟩⟩
    simp only [f, Set.indicator, Set.mem_Icc, ht.2, and_true, ← sum_filter, hs,
      sum_const, nsmul_eq_mul, cdf]
    ring
  have hi (m : ℕ) (_ : m ∈ cyc N) : IntegrableOn (f m) (Set.Icc 0 1) := by
    have hp : IntegrableOn (fun t : ℝ ↦ t ^ k) (Set.Icc 0 1) :=
      (continuous_id.pow k).integrableOn_Icc
    exact Integrable.indicator hp measurableSet_Icc
  have hval (m : ℕ) (hm : m ∈ cyc N) : (∫ t in Set.Icc (0 : ℝ) 1, f m t) =
      (1 - (m : ℝ) ^ (k + 1) / (N : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
    have hm' : (m : ℝ) / N ≤ 1 :=
      (div_le_one hn).mpr (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hm).1).2)
    have hs : Set.Icc ((m : ℝ) / N) 1 ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc_left (by positivity)
    unfold f
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr hs, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hm', integral_pow, one_pow, div_pow]
  rw [← integral_Icc_eq_integral_Ioc, setIntegral_congr_fun measurableSet_Icc he,
    integral_div, integral_finsetSum _ hi, sum_congr rfl hval, ← sum_div, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one, ← sum_div]
  have hc := card_cyc_pos hN
  field_simp

private lemma moment_limit (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (∑ m ∈ cyc N, (m : ℝ) ^ k) / (cyc N).card / (N : ℝ) ^ k)
      atTop (𝓝 (1 / (1 + (k : ℝ)))) := by
  cases k with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [div_self (card_cyc_pos hN).ne']
  | succ k =>
    have h := ((integral_cdf_limit k).const_mul ((k : ℝ) + 1)).const_sub 1
    have he : 1 - ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1 + 1)) =
        1 / (1 + ((k + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [he] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [integral_cdf hN, mul_div_cancel₀ _ (by positivity), sub_sub_cancel]

private def term (i : ℕ) := Nat.nth IsCyclicNumber (i - 1)

private lemma cyclic_infinite : (Set.ofPred IsCyclicNumber).Infinite := by
  refine Set.Infinite.mono ?_ Nat.infinite_setOfPred_prime
  intro p hp
  change p.Prime at hp
  refine ⟨hp.pos, ?_⟩
  rw [Nat.totient_prime hp, Nat.coprime_self_sub_right hp.pos]
  exact Nat.coprime_one_right _

private lemma term_cyclic (i : ℕ) : IsCyclicNumber (term i) :=
  Nat.nth_mem_of_infinite cyclic_infinite _

private lemma first_terms {n : ℕ} (hn : 0 < n) :
    cyc (term n) = (Icc 1 n).image term := by
  have h := Nat.nth_strictMono cyclic_infinite
  ext m
  constructor
  · intro hm
    obtain ⟨hm, hc⟩ := mem_filter.mp hm
    have he : term (Nat.count IsCyclicNumber m + 1) = m := by
      rw [term, Nat.add_sub_cancel, Nat.nth_count hc]
    refine mem_image.mpr ⟨Nat.count IsCyclicNumber m + 1, mem_Icc.mpr ⟨by omega, ?_⟩, he⟩
    have hl := he.le.trans (mem_Ioc.mp hm).2
    unfold term at hl
    have := h.le_iff_le.mp hl
    omega
  · intro hm
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(term_cyclic i).1,
      h.monotone (Nat.sub_le_sub_right (mem_Icc.mp hi).2 1)⟩, term_cyclic i⟩

-- At N = term n exactly the first n cyclic numbers occur in the cutoff sum.
private lemma term_moment_limit (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Icc 1 n, (term i : ℝ) ^ k) / n / (term n : ℝ) ^ k)
      atTop (𝓝 (1 / (1 + (k : ℝ)))) := by
  have ht : Tendsto term atTop atTop :=
    (Nat.nth_strictMono cyclic_infinite).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  apply ((moment_limit k).comp ht).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi : Set.InjOn term (Icc 1 n) := by
    intro i hi j hj he
    have h : i - 1 = j - 1 := (Nat.nth_strictMono cyclic_infinite).injective he
    have := (mem_Icc.mp hi).1
    have := (mem_Icc.mp hj).1
    omega
  simp only [Function.comp_apply, first_terms hn, sum_image hi, card_image_of_injOn hi,
    Nat.card_Icc, Nat.add_sub_cancel]

end

@[expose] public section

/-- **Generalized Taylor's law for cyclic numbers.** Let $c_1 < c_2 < \cdots$ be the cyclic
numbers in increasing order, so $c_1 = 1$. For $n \ge 1$ and a natural number $k$ let
$\mu'(c,n,k) = \frac{1}{n} \sum_{i=1}^{n} c_i^k$ be the $k$-th moment of $c_1, \dots, c_n$, and
let $m(c,n) = \mu'(c,n,1)$ be their mean. Then for every natural number $k$, as $n \to \infty$,
$$
\mu'(c,n,k) \sim \frac{2^k}{1+k} \, m(c,n)^k.
$$

Source: John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Theorem 1 (`integers-2025-A23-thm-1`). -/
public theorem cyclicNumbers_moment_isEquivalent_mean_pow (k : ℕ) :
    let c : ℕ → ℝ := fun n => (Nat.nth IsCyclicNumber (n - 1) : ℝ)
    let mean : ℕ → ℝ := fun n => (∑ i ∈ Finset.Icc 1 n, c i) / n
    IsEquivalent atTop (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, c i ^ k) / n)
      (fun n => (2 : ℝ) ^ k / (1 + k) * mean n ^ k)
    := by
  let c : ℕ → ℝ := fun n ↦ term n
  let mean : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.Icc 1 n, c i) / n
  have hm : Tendsto (fun n ↦ mean n / c n) atTop (𝓝 (1 / 2)) := by
    simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using term_moment_limit 1
  have h := (term_moment_limit k).div
    ((hm.pow k).const_mul ((2 : ℝ) ^ k / (1 + k))) (by positivity)
  have he : (2 : ℝ) ^ k / (1 + k) * (1 / 2) ^ k = 1 / (1 + k) := by
    rw [div_pow, one_pow]
    field_simp
  rw [he, div_self (by positivity)] at h
  apply isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards with n
  have hc : 0 < c n := Nat.cast_pos.mpr (term_cyclic n).1
  change ((∑ i ∈ Finset.Icc 1 n, c i ^ k) / n / c n ^ k) /
    (2 ^ k / (1 + k) * (mean n / c n) ^ k) =
      ((∑ i ∈ Finset.Icc 1 n, c i ^ k) / n) / (2 ^ k / (1 + k) * mean n ^ k)
  rw [div_pow, ← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero k hc.ne')]

end

end MetaMathlibExt
