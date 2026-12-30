/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.ZetaZeros
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZetaBasics
import MathlibExt.NumberTheory.PrimeInterval.ConsecutivePowers.ZeroFreeRegion
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semifield
import MathlibExt.Analysis.Ramanujan.Part1Ch7Entry1Powersum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A log-free count of zeta zeros near the line `Re s = 1`

For `L ≥ 17` and `v < 9 L / 100`, every finite set of zeros `z` of the Riemann zeta function with
`|Im z| ≤ e ^ L` and `L (1 - Re z) < v` has total multiplicity at most `1100 e ^ (16 v)`
(`zero_density_sieve`).
-/

noncomputable section

namespace MetaMathlibExt

open Real Finset
open scoped ComplexConjugate

private def sample (s : Finset ℂ) (n : ℕ) : ℂ :=
  ∑ z ∈ s, (zetaOrder z : ℂ) * (n : ℂ) ^ (-z)

private def detector (I : Finset ℕ) (A B : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ I, (A n : ℂ) * B n * (n : ℂ) ^ (-z)

private lemma dual_mean_square (I : Finset ℕ) (s : Finset ℂ) (A B h : ℕ → ℝ)
    (hh : ∀ n ∈ I, 0 < h n) :
    (∑ z ∈ s, zetaOrder z * (detector I A B z).re) ^ 2 ≤
      (∑ n ∈ I, (A n) ^ 2 / h n) * ∑ n ∈ I, h n * (B n) ^ 2 * ‖sample s n‖ ^ 2 := by
  have he : ∑ z ∈ s, zetaOrder z * (detector I A B z).re =
      ∑ n ∈ I, (A n * B n) * (sample s n).re := by
    simp only [detector, sample, Complex.re_sum, Complex.re_ofReal_mul, mul_assoc,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [he]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun n hn => div_nonneg (sq_nonneg _) (hh n hn).le)
    (fun n hn => mul_nonneg (mul_nonneg (hh n hn).le (sq_nonneg _)) (sq_nonneg _)) ?_
  intro n hn
  have hh' := hh n hn
  calc
    _ = (A n * B n) ^ 2 * |(sample s n).re| ^ 2 := by rw [sq_abs, mul_pow]
    _ ≤ (A n * B n) ^ 2 * ‖sample s n‖ ^ 2 := by gcongr; exact Complex.abs_re_le_norm _
    _ = _ := by field_simp

private def divWeight (D : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, if d ∣ n then a d else 0

private lemma divWeight_mul_sum (D E I : Finset ℕ) (a b : ℕ → ℝ) (f : ℕ → ℂ) :
    (∑ n ∈ I, (divWeight D a n : ℂ) * divWeight E b n * f n) =
      ∑ d ∈ D, ∑ e ∈ E, (a d : ℂ) * b e * ∑ n ∈ I with Nat.lcm d e ∣ n, f n := by
  unfold divWeight
  simp only [Complex.ofReal_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]

private def residue (D E : Finset ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ E, a d * b e / Nat.lcm d e

private def kernelError (I : Finset ℕ) (f : ℕ → ℂ) (P : ℂ) (k : ℕ) : ℂ :=
  (∑ n ∈ I with k ∣ n, f n) - P / k

private lemma sieve_identity (D E I : Finset ℕ) (a b : ℕ → ℝ) (f : ℕ → ℂ) (P : ℂ) :
    (∑ n ∈ I, (divWeight D a n : ℂ) * divWeight E b n * f n) =
      residue D E a b * P +
        ∑ d ∈ D, ∑ e ∈ E, (a d : ℂ) * b e * kernelError I f P (Nat.lcm d e) := by
  rw [divWeight_mul_sum]
  simp only [residue, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  unfold kernelError
  push_cast
  ring

private lemma sieve_error_le (D E I : Finset ℕ) (a b : ℕ → ℝ) (f : ℕ → ℂ) (P : ℂ)
    (r : ℝ) (hr : ∀ d ∈ D, ∀ e ∈ E, ‖kernelError I f P (Nat.lcm d e)‖ ≤ r) :
    ‖(∑ n ∈ I, (divWeight D a n : ℂ) * divWeight E b n * f n) - residue D E a b * P‖ ≤
      (∑ d ∈ D, |a d|) * (∑ e ∈ E, |b e|) * r := by
  rw [sieve_identity, add_sub_cancel_left, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hr d hd e he) (by positivity)

private def intervalMass (U V : ℕ) : ℝ := ∑ n ∈ Ioc U V, (n : ℝ)⁻¹

private def coeff (U V d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℤ) * intervalMass (U / d) (V / d) / intervalMass U V

private def X (L : ℝ) : ℕ := ⌊exp (3 * L)⌋₊
private def Y (L : ℝ) : ℕ := ⌊exp (8 * L)⌋₊
private def U (L : ℝ) : ℕ := ⌊exp (15 / 4 * L)⌋₊
private def V (L : ℝ) : ℕ := ⌊exp (11 / 2 * L)⌋₊
private def W (L : ℝ) : ℕ := ⌊exp (L / 2)⌋₊
private def long (L : ℝ) := divWeight (Ioc 0 (V L)) (coeff (U L) (V L))
private def short (L : ℝ) := divWeight (Ioc 0 (W L)) (coeff 0 (W L))
private def band (L : ℝ) := Ioc (X L) (Y L)
private def eta (L : ℝ) := 1 / (6 * L)
private def scale (L : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (1 + eta L)
private def pole (L : ℝ) (z : ℂ) := Complex.exp (8 * (L : ℂ) * (1 - z)) / (1 - z)
private def near (L v : ℝ) (z : ℂ) : Prop :=
  riemannZeta z = 0 ∧ |z.im| ≤ exp L ∧ L * (1 - z.re) < v

private lemma intervalMass_nonneg (a b : ℕ) : 0 ≤ intervalMass a b :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma intervalMass_zero (n : ℕ) : intervalMass 0 n = (harmonic n : ℝ) := by
  rw [intervalMass, ← Finset.Icc_add_one_left_eq_Ioc, zero_add, harmonic_eq_sum_Icc]
  push_cast
  rfl

private lemma intervalMass_sub {a b : ℕ} (hab : a ≤ b) :
    intervalMass a b = (harmonic b : ℝ) - harmonic a := by
  rw [← intervalMass_zero, ← intervalMass_zero, eq_sub_iff_add_eq, add_comm]
  exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hab

private lemma long_mass {L : ℝ} (hL : 17 ≤ L) : 7 / 4 * L - 1 ≤ intervalMass (U L) (V L) := by
  have huv : U L ≤ V L := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  rw [intervalMass_sub huv]
  have hl := log_le_harmonic_floor (exp (11 / 2 * L)) (exp_pos _).le
  have hu := harmonic_floor_le_one_add_log (exp (15 / 4 * L)) (one_le_exp (by linarith))
  rw [log_exp] at hl hu
  unfold U V
  linarith only [hl, hu]

private lemma short_mass {L : ℝ} : L / 2 ≤ intervalMass 0 (W L) := by
  rw [intervalMass_zero]
  simpa only [log_exp, W] using log_le_harmonic_floor (exp (L / 2)) (exp_pos _).le

private lemma sum_inv_sq_le_two (N : ℕ) : ∑ m ∈ Ioc 0 N, 1 / (m : ℝ) ^ 2 ≤ 2 := by
  refine (hasSum_zeta_two.summable.sum_le_tsum (Ioc 0 N) (fun _ _ => by positivity)).trans ?_
  rw [hasSum_zeta_two.tsum_eq]
  nlinarith [pi_lt_d2, pi_pos]

private lemma sum_harmonic_div_le (N : ℕ) :
    ∑ d ∈ Ioc 0 N, intervalMass 0 (N / d) ≤ 2 * N := by
  have h (d : ℕ) (hd : d ∈ Ioc 0 N) :
      intervalMass 0 (N / d) = ∑ m ∈ Ioc 0 N, if d ≤ N / m then (m : ℝ)⁻¹ else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [mem_Ioc, mem_filter]
    have hd0 := (mem_Ioc.mp hd).1
    by_cases hm : 0 < m
    · rw [Nat.le_div_iff_mul_le hd0, Nat.le_div_iff_mul_le hm, Nat.mul_comm d m]
      exact ⟨fun hg => ⟨⟨hg.1, (Nat.le_mul_of_pos_right _ hd0).trans hg.2⟩, hg.2⟩,
        fun hg => ⟨hg.1.1, hg.2⟩⟩
    · simp [hm]
  rw [Finset.sum_congr rfl h, Finset.sum_comm, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (Nat.cast_nonneg N))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm0 := (mem_Ioc.mp hm).1
  have hm' : 0 < (m : ℝ) := by positivity
  have he : (Ioc 0 N).filter (fun d => d ≤ N / m) = Ioc 0 (N / m) := by
    ext d
    simp only [mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans (Nat.div_le_self N m)⟩, h.2⟩⟩
  rw [← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
  have hdiv : (↑(N / m) : ℝ) * m ≤ N := by exact_mod_cast Nat.div_mul_le_self N m
  field_simp
  exact hdiv

private lemma coeff_l1 {a b : ℕ} (hab : 2 ≤ intervalMass a b) :
    ∑ d ∈ Ioc 0 b, |coeff a b d| ≤ b := by
  have hm : 0 < intervalMass a b := by linarith
  calc
    _ ≤ ∑ d ∈ Ioc 0 b, intervalMass 0 (b / d) / intervalMass a b := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [coeff, abs_div, abs_mul, abs_of_pos hm, abs_of_nonneg (intervalMass_nonneg _ _)]
      apply div_le_div_of_nonneg_right _ hm.le
      have hμ : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      refine (mul_le_of_le_one_left (intervalMass_nonneg _ _) hμ).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2⟩)
        (fun _ _ _ => by positivity)
    _ ≤ b := by
      rw [← Finset.sum_div, div_le_iff₀ hm, mul_comm]
      exact (sum_harmonic_div_le b).trans (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

private lemma coeff_bounds {L : ℝ} (hL : 17 ≤ L) :
    (∑ d ∈ Ioc 0 (V L), |coeff (U L) (V L) d|) ≤ exp (11 / 2 * L) ∧
    (∑ d ∈ Ioc 0 (W L), |coeff 0 (W L) d|) ≤ exp (L / 2) := by
  constructor
  · exact (coeff_l1 ((show 2 ≤ 7 / 4 * L - 1 by linarith).trans (long_mass hL))).trans
      (Nat.floor_le (exp_pos _).le)
  · exact (coeff_l1 ((show 2 ≤ L / 2 by linarith).trans short_mass)).trans
      (Nat.floor_le (exp_pos _).le)

private def core (n : ℕ) := ∏ p ∈ n.primeFactors, p

private def bucket (a b k : ℕ) := ∑ n ∈ Ioc a b with core n = k, (n : ℝ)⁻¹

private def mob (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℤ)

private lemma mob_sum (n : ℕ) : ∑ d ∈ n.divisors, mob d = if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.one_apply (R := ℝ), ← ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.coe_mul_zeta_apply]
  simp [mob, ArithmeticFunction.intCoe_apply]

private lemma mob_dvd_squarefree {m k : ℕ} (hm : Squarefree m) :
    (∑ d ∈ m.divisors with k ∣ d, mob d) = if m = k then mob k else 0 := by
  by_cases h : k ∣ m
  · obtain ⟨j, rfl⟩ := h
    have hk := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm.ne_zero)
    have hj := right_ne_zero_of_mul hm.ne_zero
    have hkj := Nat.coprime_of_squarefree_mul hm
    have he : (∑ d ∈ (k * j).divisors with k ∣ d, mob d) =
        mob k * ∑ e ∈ j.divisors, mob e := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun e _ => k * e) ?_ ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors he), hm.ne_zero⟩, dvd_mul_right _ _⟩
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hk h
      · intro d hd
        obtain ⟨h₁, e, rfl⟩ := mem_filter.mp hd
        exact ⟨e, Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hk).mp
          (Nat.dvd_of_mem_divisors h₁), hj⟩, rfl⟩
      · intro e he
        unfold mob
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          (hkj.of_dvd_right (Nat.dvd_of_mem_divisors he)), Int.cast_mul]
    rw [he, mob_sum]
    by_cases hj1 : j = 1
    · simp [hj1]
    have hne : k * j ≠ k := fun he => hj1 (Nat.eq_of_mul_eq_mul_left hk (by simpa using he))
    simp [hne, hj1]
  · rw [ite_eq_right (show m ≠ k by rintro rfl; exact h dvd_rfl)]
    exact Finset.sum_eq_zero fun d hd => False.elim (h ((mem_filter.mp hd).2.trans
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)))

private lemma mob_dvd {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∑ d ∈ n.divisors with k ∣ d, mob d) = if core n = k then mob k else 0 := by
  rw [← mob_dvd_squarefree (show Squarefree (core n) from Nat.squarefree_prod_primeFactors n)]
  symm
  refine Finset.sum_subset (Finset.filter_subset_filter _
    (Nat.divisors_subset_of_dvd hn.ne' (Nat.prod_primeFactors_dvd n))) ?_
  intro d hd hno
  obtain ⟨hd', hkd⟩ := mem_filter.mp hd
  have hnsq : ¬ Squarefree d := by
    intro hsq
    apply hno
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, (Nat.squarefree_prod_primeFactors n).ne_zero⟩,
      hkd⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd') hn.ne')
  simp [mob, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]

private lemma harmonic_multiples {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    (∑ n ∈ Ioc a b with d ∣ n, (n : ℝ)⁻¹) = intervalMass (a / d) (b / d) / d := by
  rw [intervalMass, Finset.sum_div]
  symm
  refine Finset.sum_bij (fun m _ => m * d) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp ha,
      (Nat.le_div_iff_mul_le hd).mp hb⟩, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  · intro n hn
    obtain ⟨hn', m, rfl⟩ := mem_filter.mp hn
    rw [Nat.mul_comm d m] at hn' ⊢
    exact ⟨m, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (mem_Ioc.mp hn').1,
      (Nat.le_div_iff_mul_le hd).mpr (mem_Ioc.mp hn').2⟩, rfl⟩
  · intro m _
    rw [Nat.cast_mul, div_eq_mul_inv, mul_inv]

private def projection (a b k : ℕ) :=
  ∑ d ∈ Ioc 0 b with k ∣ d, coeff a b d / d

private lemma projection_eq (a b k : ℕ) :
    projection a b k = mob k * bucket a b k / intervalMass a b := by
  have h (d : ℕ) (hd : d ∈ (Ioc 0 b).filter (fun j => k ∣ j)) :
      coeff a b d / d =
        (∑ n ∈ Ioc a b, if d ∣ n then (n : ℝ)⁻¹ * mob d else 0) / intervalMass a b := by
    rw [← Finset.sum_filter, ← Finset.sum_mul, harmonic_multiples (mem_Ioc.mp
      (mem_filter.mp hd).1).1]
    unfold coeff mob
    ring
  rw [projection, Finset.sum_congr rfl h, ← Finset.sum_div, Finset.sum_comm, bucket,
    Finset.sum_filter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  have he : ((Ioc 0 b).filter (fun j => k ∣ j)).filter (fun j => j ∣ n) =
      n.divisors.filter (fun j => k ∣ j) := by
    ext j
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hn0.ne'⟩, h.1.2⟩, fun h =>
      ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn0, (Nat.le_of_dvd hn0 h.1.1).trans (mem_Ioc.mp hn).2⟩,
        h.2⟩, h.1.1⟩⟩
  rw [← Finset.sum_filter, he, ← Finset.mul_sum, mob_dvd hn0]
  split <;> ring

private lemma residue_projection (a b c f : ℕ) :
    residue (Ioc 0 b) (Ioc 0 f) (coeff a b) (coeff c f) =
      ∑ k ∈ Ioc 0 f, (k.totient : ℝ) * projection a b k * projection c f k := by
  let A (d : ℕ) := coeff a b d / d
  let B (e : ℕ) := coeff c f e / e
  have he (d : ℕ) (hd : d ∈ Ioc 0 b) (e : ℕ) (he : e ∈ Ioc 0 f) :
      coeff a b d * coeff c f e / Nat.lcm d e =
        ∑ k ∈ Ioc 0 f, (k.totient : ℝ) * (if k ∣ d then A d else 0) *
          (if k ∣ e then B e else 0) := by
    have hd0 := (mem_Ioc.mp hd).1
    have he0 := (mem_Ioc.mp he).1
    have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd0
    have hl : 0 < (Nat.lcm d e : ℝ) := by exact_mod_cast Nat.lcm_pos hd0 he0
    have hde : (Nat.gcd d e : ℝ) * Nat.lcm d e = (d : ℝ) * e := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    have hset : (Ioc 0 f).filter (fun k => k ∣ d ∧ k ∣ e) = (Nat.gcd d e).divisors := by
      ext k
      rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      refine ⟨fun h => ⟨h.2, hg.ne'⟩, fun h => ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h.1.2 he0,
        (Nat.le_of_dvd he0 h.1.2).trans (mem_Ioc.mp he).2⟩, h.1⟩⟩
    symm
    calc
      _ = ∑ k ∈ (Nat.gcd d e).divisors, (k.totient : ℝ) * A d * B e := by
        rw [← hset, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkd : k ∣ d <;> by_cases hke : k ∣ e <;> simp [hkd, hke]
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
        unfold A B
        field_simp
        linear_combination (coeff a b d * coeff c f e) * hde
  unfold residue
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl (he d hd)]
  simp only [projection, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, A, B]
  conv_lhs =>
    arg 2
    ext d
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma bucket_nonneg (a b k : ℕ) : 0 ≤ bucket a b k :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma bucket_bound {k : ℕ} (hk : 0 < k) (b : ℕ) :
    (k.totient : ℝ) * bucket 0 b k ≤ 1 := by
  by_cases hb : b = 0
  · simp [bucket, hb]
  let N := k ^ b
  let J := (Ioc 0 b).filter (fun n => core n = k)
  let q (n : ℕ) := k * (N / n)
  have hN : 0 < N := pow_pos hk _
  have hdiv (n : ℕ) (hn : n ∈ J) : n ∣ N := by
    obtain ⟨hn', hnk⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnb⟩ := mem_Ioc.mp hn'
    have h₁ : n ∣ core n ^ n := Nat.dvd_prod_primeFactors_pow_self hn0.ne'
    rw [hnk] at h₁
    exact h₁.trans (pow_dvd_pow _ hnb)
  have hqn (n : ℕ) (hn : n ∈ J) : q n * n = k * N := by
    unfold q
    rw [mul_assoc, Nat.div_mul_cancel (hdiv n hn)]
  have hq (n : ℕ) (hn : n ∈ J) : q n ∈ N.divisors := by
    have hkn : k ∣ n := (mem_filter.mp hn).2 ▸ Nat.prod_primeFactors_dvd n
    exact Nat.mem_divisors.mpr ⟨(mul_dvd_mul hkn (dvd_refl (N / n))).trans
      (dvd_of_eq (Nat.mul_div_cancel' (hdiv n hn))), hN.ne'⟩
  have hinj : Set.InjOn q (J : Set ℕ) := by
    intro n hn m hm hnm
    have he := (hqn n hn).trans (hqn m hm).symm
    rw [hnm] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors (hq m hm)) he
  have he (n : ℕ) (hn : n ∈ J) :
      (k.totient : ℝ) * (n : ℝ)⁻¹ = ((q n).totient : ℝ) / N := by
    have hnf := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hf : (q n).primeFactors = k.primeFactors := by
      apply Finset.Subset.antisymm
      · have h := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (hq n hn)) hN.ne'
        rwa [show N = k ^ b from rfl, Nat.primeFactors_pow k hb] at h
      · exact Nat.primeFactors_mono (dvd_mul_right _ _)
          (Nat.pos_of_mem_divisors (hq n hn)).ne'
    have htot : (q n).totient * n = k.totient * N := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < ∏ p ∈ k.primeFactors, p from
        Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors k).ne_zero)
      have ht := Nat.totient_mul_prod_primeFactors (q n)
      rw [hf] at ht
      rw [mul_right_comm, ht, mul_right_comm (k.totient), Nat.totient_mul_prod_primeFactors,
        mul_right_comm (q n), mul_right_comm k _ N, hqn n hn]
    rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast htot.symm
  unfold bucket
  rw [Finset.mul_sum, Finset.sum_congr rfl he, ← Finset.sum_div]
  have hsub : J.image q ⊆ N.divisors := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact hq n hn
  rw [div_le_iff₀ (by positivity), one_mul]
  change (∑ n ∈ J, ((q n).totient : ℝ)) ≤ _
  rw [← Finset.sum_image hinj (f := fun m : ℕ => (m.totient : ℝ))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [← Nat.cast_sum, Nat.sum_totient]

private lemma residue_le_bucket_sum (a b c f : ℕ) (hab : 0 < intervalMass a b)
    (hf : 0 < intervalMass c f) :
    0 ≤ residue (Ioc 0 b) (Ioc 0 f) (coeff a b) (coeff c f) ∧
    residue (Ioc 0 b) (Ioc 0 f) (coeff a b) (coeff c f) ≤
      (∑ k ∈ Ioc 0 f, bucket a b k) / intervalMass a b / intervalMass c f := by
  rw [residue_projection, Finset.sum_div, Finset.sum_div]
  have he (k : ℕ) : (k.totient : ℝ) * projection a b k * projection c f k =
      (mob k ^ 2 * (k.totient * bucket c f k)) * bucket a b k /
        intervalMass a b / intervalMass c f := by
    rw [projection_eq, projection_eq]
    ring
  simp only [he]
  constructor
  · refine Finset.sum_nonneg fun k _ => ?_
    have := bucket_nonneg c f k
    have := bucket_nonneg a b k
    positivity
  · refine Finset.sum_le_sum fun k hk => ?_
    have hm : mob k ^ 2 ≤ 1 := by
      have h : |mob k| ≤ 1 := by unfold mob; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    have hle : bucket c f k ≤ bucket 0 f k := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro n hn
      obtain ⟨hn', hk'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hn').1,
        (mem_Ioc.mp hn').2⟩, hk'⟩
    have hkk := (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k.totient)).trans
      (bucket_bound (mem_Ioc.mp hk).1 f)
    have hkb := bucket_nonneg c f k
    apply div_le_div_of_nonneg_right _ hf.le
    apply div_le_div_of_nonneg_right _ hab.le
    exact mul_le_of_le_one_left (bucket_nonneg _ _ _)
      ((mul_le_mul hm hkk (by positivity) zero_le_one).trans (by norm_num))

private lemma bucket_sum (a b f : ℕ) :
    (∑ k ∈ Ioc 0 f, bucket a b k) = ∑ n ∈ Ioc a b with core n ≤ f, (n : ℝ)⁻¹ := by
  simp only [bucket, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn : 0 < core n := Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors n).ne_zero
  simp [Finset.sum_ite_eq, mem_Ioc, hn]

private lemma core_large_square {L : ℝ} {n : ℕ} (hn : n ∈ Ioc (U L) (V L))
    (hcore : core n ≤ W L) :
    ∃ a ∈ Ioc 0 (V L), a ^ 2 ∣ n ∧ exp (13 / 8 * L) ≤ a := by
  have hn0 := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
  obtain ⟨d, a, hd, ha, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hn0
  have hdvd : d ∣ n := by rw [← he]; exact dvd_mul_left _ _
  have hd' : d ∣ core n := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdvd hn0.ne')
  have hdw : d ≤ W L := (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.squarefree_prod_primeFactors n).ne_zero) hd').trans hcore
  have hdw' := (Nat.le_floor_iff (exp_pos (L / 2)).le).mp hdw
  have has : a ^ 2 ∣ n := ⟨d, he.symm⟩
  have had := (dvd_pow_self a (by decide : 2 ≠ 0)).trans has
  refine ⟨a, mem_Ioc.mpr ⟨ha, (Nat.le_of_dvd hn0 had).trans (mem_Ioc.mp hn).2⟩, has, ?_⟩
  have hne : exp (15 / 4 * L) < n := (Nat.floor_lt (exp_pos _).le).mp (mem_Ioc.mp hn).1
  rw [← he, Nat.cast_mul, Nat.cast_pow] at hne
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (exp_pos (L / 2))
  rw [sq, ← exp_add, ← exp_add, show 13 / 8 * L + 13 / 8 * L + L / 2 = 15 / 4 * L by ring]
  exact hne.le.trans (mul_le_mul_of_nonneg_left hdw' (by positivity))

private lemma small_core_mass (L : ℝ) :
    (∑ k ∈ Ioc 0 (W L), bucket (U L) (V L) k) * exp (13 / 8 * L) ≤
      intervalMass 0 (V L) ^ 2 := by
  let I := Ioc 0 (V L)
  let F := (Ioc (U L) (V L)).filter (fun n => core n ≤ W L)
  let f (n a : ℕ) : ℝ := if a ^ 2 ∣ n then (n : ℝ)⁻¹ * a else 0
  have hf (n a : ℕ) : 0 ≤ f n a := by unfold f; split <;> positivity
  have hFI : F ⊆ I := fun _ hn => mem_Ioc.mpr
    ⟨Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hn).1).1, (mem_Ioc.mp (mem_filter.mp hn).1).2⟩
  rw [bucket_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ n ∈ F, ∑ a ∈ I, f n a := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨a, ha, had, he⟩ := core_large_square (mem_filter.mp hn).1 (mem_filter.mp hn).2
      refine le_trans ?_ (Finset.single_le_sum (fun a _ => hf n a) (show a ∈ I from ha))
      rw [show f n a = _ from ite_eq_left had]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ∑ n ∈ I, ∑ a ∈ I, f n a :=
      Finset.sum_le_sum_of_subset_of_nonneg hFI (fun n _ _ => Finset.sum_nonneg fun a _ => hf n a)
    _ = ∑ a ∈ I, ∑ n ∈ I, f n a := Finset.sum_comm
    _ ≤ _ := by
      rw [sq, intervalMass, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha0 := (mem_Ioc.mp ha).1
      have hle : intervalMass (0 / a ^ 2) (V L / a ^ 2) ≤ intervalMass 0 (V L) := by
        rw [Nat.zero_div]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Ioc.mpr
          ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans (Nat.div_le_self _ _)⟩)
          (fun _ _ _ => by positivity)
      unfold f I
      rw [← Finset.sum_filter, ← Finset.sum_mul, harmonic_multiples (pow_pos ha0 2), Nat.cast_pow]
      change _ ≤ intervalMass 0 (V L) * (a : ℝ)⁻¹
      rw [← div_eq_mul_inv]
      field_simp
      exact hle

private lemma cross_residue {L : ℝ} (hL : 17 ≤ L) :
    |residue (Ioc 0 (V L)) (Ioc 0 (W L)) (coeff (U L) (V L)) (coeff 0 (W L))| ≤
      48 / exp (13 / 8 * L) := by
  have hl : 0 < L := by linarith
  have h₁ : 3 / 2 * L ≤ intervalMass (U L) (V L) := by linarith [long_mass hL]
  have h₂ := short_mass (L := L)
  have h₃ : intervalMass 0 (V L) ≤ 6 * L := by
    rw [intervalMass_zero, V]
    have h := harmonic_floor_le_one_add_log (exp (11 / 2 * L)) (one_le_exp (by linarith))
    rw [log_exp] at h
    linarith
  have hm : 0 < intervalMass (U L) (V L) := by linarith
  have hn : 0 < intervalMass 0 (W L) := by linarith
  obtain ⟨hpos, h⟩ := residue_le_bucket_sum _ _ _ _ hm hn
  rw [abs_of_nonneg hpos]
  refine h.trans ?_
  rw [div_le_iff₀ hn, div_le_iff₀ hm, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (exp_pos _)]
  refine (small_core_mass L).trans ?_
  calc
    _ ≤ (6 * L) ^ 2 := pow_le_pow_left₀ (intervalMass_nonneg _ _) h₃ _
    _ = 48 * (L / 2) * (3 / 2 * L) := by ring
    _ ≤ _ := by gcongr

open MathlibExt.Analysis.Ramanujan.Part1Ch7.Entry1Powersum MeasureTheory

private lemma power_tail {r : ℂ} (hr : r.re ≤ 0) {n : ℕ} (hn : 1 < n) :
    ‖powerSumTail 1 r n‖ ≤ (n : ℝ) ^ r.re / (n : ℝ) ^ 2 := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hr' : r.re - 3 < -1 := by linarith
  rw [powerSumTail_eq_integral]
  norm_num
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hr' hn0) ?_).trans ?_
  · refine (ae_restrict_mem measurableSet_Ioi).mono ?_
    intro x hx
    have hx' : 0 < x := hn0.trans hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_real]
    simp only [Complex.sub_re, Complex.re_ofNat]
    exact mul_le_of_le_one_right (by positivity)
      ((norm_bernoulliKernel_three_le x).trans (by norm_num))
  · rw [integral_Ioi_rpow_of_lt hr' hn0, show r.re - 3 + 1 = r.re - 2 by ring,
      ← neg_div_neg_eq, neg_neg, Real.rpow_sub hn0, Real.rpow_two]
    exact div_le_self (by positivity) (by linarith)

private lemma power_sum_integer {r : ℂ} (hr : -1 < r.re) (hr' : r.re ≤ 0)
    {n : ℕ} (hn : 1 < n) (hsize : (‖r‖ + 2) ^ 3 ≤ (n : ℝ) ^ 2) :
    ‖chapter7PowerSum r n - (riemannZeta (-r) + (n : ℂ) ^ (r + 1) / (r + 1))‖ ≤
      2 * (n : ℝ) ^ r.re := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hnr : ‖r‖ ≤ (n : ℝ) := by
    apply le_of_sq_le_sq _ hn0.le
    nlinarith [norm_nonneg r, sq_nonneg ‖r‖, pow_nonneg (norm_nonneg r) 3]
  have hfac : ‖powerSumRemainderFactor 1 r‖ ≤ (n : ℝ) ^ 2 := by
    have h₁ : ‖r - 1‖ ≤ ‖r‖ + 2 := (norm_sub_le _ _).trans (by simp)
    have h₂ : ‖r - 2‖ ≤ ‖r‖ + 2 := (norm_sub_le _ _).trans (by simp)
    norm_num [powerSumRemainderFactor, chapter7FallingGammaRatio, Finset.prod_range_succ,
      Nat.factorial, norm_div, norm_mul]
    calc
      _ ≤ (‖r‖ + 2) * (‖r‖ + 2) * (‖r‖ + 2) / 6 := by gcongr; linarith
      _ ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have hrem : ‖powerSumRemainderFactor 1 r * powerSumTail 1 r n‖ ≤ (n : ℝ) ^ r.re := by
    rw [norm_mul]
    refine (mul_le_mul hfac (power_tail hr' hn) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]
  have hsmall : ‖chapter7Entry1Term r n 0‖ ≤ (n : ℝ) ^ r.re / 2 := by
    norm_num [chapter7Entry1Term, chapter7NatCpow, chapter7FallingGammaRatio, bernoulli_two,
      norm_mul, norm_div, Complex.norm_natCast_cpow_of_pos (show 0 < n by omega)]
    rw [show r.re - 2 + 1 = r.re - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
    calc
      _ ≤ (1 / 12 : ℝ) * n * ((n : ℝ) ^ r.re / n) := by gcongr
      _ ≤ (n : ℝ) ^ r.re / 2 := by field_simp; norm_num
  have h1 : r ≠ -1 := by intro he; rw [he] at hr; simp at hr
  rw [chapter7PowerSum_exact_expansion r 1 n h1 one_pos (by norm_num; linarith) hn,
    Finset.sum_range_one]
  have hc (t : ℂ) : chapter7NatCpow n t = (n : ℂ) ^ t := rfl
  rw [hc, hc]
  rw [show ∀ a b c d : ℂ, a + b + c - d - a = (b + c) - d from fun a b c d => by ring]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hrem).trans ?_)
  rw [norm_div, Complex.norm_two, Complex.norm_natCast_cpow_of_pos (show 0 < n by omega)]
  linarith

private lemma power_sum_real {r : ℂ} (hr : -1 < r.re) (hr' : r.re ≤ 0)
    {x : ℝ} (hx : 4 ≤ x) (hsize : 4 * (‖r‖ + 2) ^ 3 ≤ x ^ 2) :
    ‖chapter7PowerSum r ⌊x⌋₊ - (riemannZeta (-r) + (x : ℂ) ^ (r + 1) / (r + 1))‖ ≤
      6 * x ^ r.re := by
  let n := ⌊x⌋₊
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn2 : 1 < n := by exact_mod_cast (show 1 < (n : ℝ) by linarith)
  have hn0 : 0 < (n : ℝ) := by positivity
  have hsize' : (‖r‖ + 2) ^ 3 ≤ (n : ℝ) ^ 2 := by
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ x) (by positivity : 0 ≤ 2 * (n : ℝ)) |>.mpr
      (by linarith : x ≤ 2 * (n : ℝ))]
  have hmv : ‖(x : ℂ) ^ (r + 1) / (r + 1) - (n : ℂ) ^ (r + 1) / (r + 1)‖ ≤
      (n : ℝ) ^ r.re := by
    have h1 : r ≠ -1 := by intro he; rw [he] at hr; simp at hr
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t : ℝ => (t : ℂ) ^ (r + 1) / (r + 1)) (f' := fun t : ℝ => (t : ℂ) ^ r)
      (a := (n : ℝ)) (b := x) (C := (n : ℝ) ^ r.re)
      (fun t ht => (hasDerivAt_ofReal_cpow_const' (hn0.trans_le ht.1).ne' h1).hasDerivWithinAt)
      (fun t ht => by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hn0.trans_le ht.1)]
        exact Real.rpow_le_rpow_of_nonpos hn0 ht.1 hr') x ⟨hnx, le_rfl⟩
    rw [Complex.ofReal_natCast] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hpow : (n : ℝ) ^ r.re ≤ 2 * x ^ r.re := by
    have hx0 : 0 < x := by linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < x / 2)
      (by linarith : x / 2 ≤ (n : ℝ)) hr').trans ?_
    rw [div_rpow hx0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -r.re ≤ 1)).trans (by simp)
  have hi := power_sum_integer hr hr' hn2 hsize'
  let f := fun y : ℂ => y ^ (r + 1) / (r + 1)
  change ‖chapter7PowerSum r n - (riemannZeta (-r) + f x)‖ ≤ _
  rw [show chapter7PowerSum r n - (riemannZeta (-r) + f x) =
    (chapter7PowerSum r n - (riemannZeta (-r) + f n)) - (f x - f n) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add hi hmv).trans (by linarith))

private lemma sum_multiples_power (A : ℝ) (r : ℂ) {k : ℕ} (hk : 0 < k) :
    (∑ n ∈ Ioc 0 ⌊exp A⌋₊ with k ∣ n, (n : ℂ) ^ r) =
      (k : ℂ) ^ r * chapter7PowerSum r ⌊exp A / k⌋₊ := by
  rw [Nat.floor_div_natCast, chapter7PowerSum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun i _ => i * k) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi0, hi1⟩ := Finset.mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hi0 hk, (Nat.le_div_iff_mul_le hk).mp hi1⟩,
      dvd_mul_left _ _⟩
  · intro i _ j _ hij
    exact Nat.eq_of_mul_eq_mul_right hk hij
  · intro n hn
    obtain ⟨hn', hkn⟩ := mem_filter.mp hn
    obtain ⟨hn0, hn1⟩ := mem_Ioc.mp hn'
    obtain ⟨i, rfl⟩ := hkn
    rw [Nat.mul_comm k i] at hn0 hn1 ⊢
    exact ⟨i, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right hn0, (Nat.le_div_iff_mul_le hk).mpr hn1⟩,
      rfl⟩
  · intro i _
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, mul_comm]
    rfl

private lemma level_large {L : ℝ} (hL : 17 ≤ L) : 1000000 ≤ exp L := by
  calc
    _ ≤ (2.7 : ℝ) ^ 14 := by norm_num
    _ ≤ exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ ≤ _ := by rw [← exp_nat_mul]; exact exp_le_exp.mpr (by norm_num; linarith)

private def primitive (A : ℝ) (r : ℂ) : ℂ := Complex.exp ((A : ℂ) * (r + 1)) / (r + 1)

private lemma multiples_error {L A : ℝ} (hL : 17 ≤ L) {r : ℂ} (hlo : -1 < r.re)
    (hhi : r.re ≤ 0) (hr : ‖r‖ + 2 ≤ 4 * exp L) {k : ℕ} (hk : 0 < k)
    (hk' : (k : ℝ) ≤ exp (A - 2 * L)) :
    ‖kernelError (Ioc 0 ⌊exp A⌋₊) (fun n => (n : ℂ) ^ r) (primitive A r) k -
      (k : ℂ) ^ r * riemannZeta (-r)‖ ≤ 6 * exp (A * r.re) := by
  have hk0 : 0 < (k : ℝ) := by positivity
  let x := exp A / k
  have hx0 : 0 < x := by unfold x; positivity
  have hxk : (k : ℝ) * x = exp A := mul_div_cancel₀ _ hk0.ne'
  have hx : exp L ^ 2 ≤ x := by
    rw [exp_sub] at hk'
    rw [show (exp L) ^ 2 = exp (2 * L) by rw [two_mul, exp_add, sq]]
    exact (le_div_iff₀ hk0).mpr (by rw [mul_comm]; exact (le_div_iff₀ (exp_pos _)).mp hk')
  have hl := level_large hL
  have hx4 : 4 ≤ x := by nlinarith
  have hx' : 4 * (‖r‖ + 2) ^ 3 ≤ x ^ 2 := by
    calc
      _ ≤ 4 * (4 * exp L) ^ 3 := by gcongr
      _ = 256 * exp L ^ 3 := by ring
      _ ≤ exp L * exp L ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (exp L ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hp : (k : ℂ) ^ r * ((x : ℂ) ^ (r + 1) / (r + 1)) = primitive A r / k := by
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hmul : (exp A : ℂ) ^ (r + 1) = (k : ℂ) ^ (r + 1) * (x : ℂ) ^ (r + 1) := by
      rw [← hxk, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hk0.le hx0.le,
        Complex.ofReal_natCast]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos A).ne'),
      ← Complex.ofReal_log (exp_pos A).le, log_exp, Complex.cpow_add _ _ hkC,
      Complex.cpow_one] at hmul
    unfold primitive
    rw [hmul]
    field_simp
  have ht := power_sum_real hlo hhi hx4 hx'
  have he : (k : ℝ) ^ r.re * x ^ r.re = exp (A * r.re) := by
    rw [← Real.mul_rpow hk0.le hx0.le, hxk, Real.rpow_def_of_pos (exp_pos A), log_exp]
  rw [kernelError, sum_multiples_power A r hk, ← hp]
  rw [show ∀ a b c d : ℂ, a * b - a * c - a * d = a * (b - (d + c)) from fun _ _ _ _ => by ring,
    norm_mul, Complex.norm_natCast_cpow_of_pos hk]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (by rw [mul_left_comm, he])

private lemma near_re {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) : 91 / 100 < z.re ∧ z.re < 1 := by
  have hl : 0 < L := by linarith
  refine ⟨lt_of_mul_lt_mul_left ?_ hl.le, lt_of_not_ge fun h =>
    riemannZeta_ne_zero_of_one_le_re h hz.1⟩
  linarith only [hz.2.2, hv]

private lemma pole_distance {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) : 1 / 20 ≤ ‖1 - z‖ := by
  by_contra! hd
  have hr := near_re hL hv hz
  have hzn : ‖z‖ ≤ 2 := by
    have h := norm_sub_norm_le z 1
    rw [norm_sub_rev, norm_one] at h
    linarith
  have hu : ‖chapter7PowerSum (-z) 16‖ ≤ 16 := by
    unfold chapter7PowerSum
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Icc 1 16, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        change ‖(n : ℂ) ^ (-z)‖ ≤ _
        have hn1 := (mem_Icc.mp hn).1
        rw [Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)
      _ = _ := by norm_num [Finset.sum_const, Nat.card_Icc]
  have hs : (‖-z‖ + 2) ^ 3 ≤ (↑(16 : ℕ) : ℝ) ^ 2 := by
    rw [norm_neg]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : ‖z‖ + 2 ≤ 4) 3).trans (by norm_num)
  have he := power_sum_integer (r := -z) (by rw [Complex.neg_re]; linarith)
    (by rw [Complex.neg_re]; linarith) (by decide) hs
  rw [neg_neg, hz.1, zero_add, neg_add_eq_sub, Complex.neg_re] at he
  have hp := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : 1 ≤ (↑(16 : ℕ) : ℝ))
    (by linarith : -z.re ≤ 0)
  have h20 : ‖(↑(16 : ℕ) : ℂ) ^ (1 - z) / (1 - z)‖ ≤ 20 := by
    have h := norm_sub_norm_le ((↑(16 : ℕ) : ℂ) ^ (1 - z) / (1 - z))
      (chapter7PowerSum (-z) 16)
    rw [norm_sub_rev] at h
    exact (sub_le_iff_le_add.mp (h.trans he)).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 2)) hu).trans (by norm_num))
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (fun heq => riemannZeta_one_ne_zero (heq.symm ▸ hz.1))
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz1), Complex.norm_natCast_cpow_of_pos
    (by decide : 0 < 16), Complex.sub_re, Complex.one_re] at h20
  have hh := Real.one_le_rpow (by norm_num : 1 ≤ (↑(16 : ℕ) : ℝ)) (sub_nonneg.mpr hr.2.le)
  linarith

private lemma cross_pole {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) :
    ‖(residue (Ioc 0 (V L)) (Ioc 0 (W L)) (coeff (U L) (V L)) (coeff 0 (W L)) : ℂ) *
      pole L z‖ ≤ 1 / 200 := by
  have hp : ‖pole L z‖ ≤ exp (3 / 4 * L) / (1 / 20) := by
    rw [pole, norm_div, Complex.norm_exp]
    refine (div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) (pole_distance hL hv hz))
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofNat,
      Complex.re_ofNat, Complex.sub_re, Complex.one_re, Complex.mul_im]
    linarith only [hL, hv, hz.2.2]
  have he : 1000000 ≤ exp (7 / 8 * L) := by
    calc
      _ ≤ (2.7 : ℝ) ^ 14 := by norm_num
      _ ≤ exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ ≤ _ := by rw [← exp_nat_mul]; exact exp_le_exp.mpr (by norm_num; linarith)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (cross_residue hL) hp (norm_nonneg _) (by positivity)).trans ?_
  rw [show 13 / 8 * L = 7 / 8 * L + 3 / 4 * L by ring, exp_add]
  field_simp
  rw [show 7 * L / 8 = 7 / 8 * L by ring]
  linarith

private lemma near_norm {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) : ‖z‖ ≤ 1 + exp L := by
  have hr := near_re hL hv hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_pos (by linarith : 0 < z.re)]
  exact add_le_add hr.2.le hz.2.1

private lemma zeta_truncation {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) {k : ℕ} (hk : 0 < k) (hk' : (k : ℝ) ≤ exp (6 * L)) :
    ‖kernelError (Ioc 0 (Y L)) (fun n => (n : ℂ) ^ (-z)) (pole L z) k‖ ≤
      1 / 25 / exp (6 * L) := by
  have h := near_re hL hv hz
  have hl := level_large hL
  have he := multiples_error (A := 8 * L) hL (r := -z)
    (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_re]; linarith)
    (by rw [norm_neg]; linarith [near_norm hL hv hz]) hk
    (by rw [show 8 * L - 2 * L = 6 * L by ring]; exact hk')
  have hp : primitive (8 * L) (-z) = pole L z := by
    unfold primitive pole
    push_cast
    rw [neg_add_eq_sub]
  rw [neg_neg, hz.1, mul_zero, sub_zero, hp] at he
  refine he.trans ?_
  rw [le_div_iff₀ (exp_pos _), mul_assoc, ← exp_add, Complex.neg_re]
  have h' : 8 * L * -z.re + 6 * L ≤ -L := by nlinarith [h.1]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h') (by norm_num : (0 : ℝ) ≤ 6)).trans ?_
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

private lemma lcm_bound {d e : ℕ} {A B : ℝ} (hd : d ∈ Ioc 0 ⌊exp A⌋₊)
    (he : e ∈ Ioc 0 ⌊exp B⌋₊) : (Nat.lcm d e : ℝ) ≤ exp (A + B) := by
  obtain ⟨hd0, hd1⟩ := mem_Ioc.mp hd
  obtain ⟨he0, he1⟩ := mem_Ioc.mp he
  rw [exp_add]
  have h : Nat.lcm d e ≤ d * e := Nat.le_of_dvd (Nat.mul_pos hd0 he0)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  exact (show (Nat.lcm d e : ℝ) ≤ (d : ℝ) * e by exact_mod_cast h).trans
    (mul_le_mul (Nat.le_floor_iff (exp_pos _).le |>.mp hd1)
      (Nat.le_floor_iff (exp_pos _).le |>.mp he1) (by positivity) (by positivity))

private lemma harmonic_discrepancy {x : ℝ} (hx : 4 ≤ x) :
    |(harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant| ≤ 4 / (3 * x) := by
  let n := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn : n ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hn0)
  have h₁ := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have h₂ := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq] at h₁
  rw [eulerMascheroniSeq', ite_eq_right hn] at h₂
  have hlog : log (n + 1 : ℝ) - log n ≤ 4 / (3 * x) := by
    rw [← log_div (by positivity) hn0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  change |(harmonic n : ℝ) - _ - _| ≤ _
  exact abs_le.mpr ⟨by linarith [log_le_log hx0 hxn.le], by linarith [log_le_log hn0 hnx]⟩

private lemma coeff_approx {L : ℝ} (hL : 17 ≤ L) {d : ℕ} (hd : d ∈ Ioc 0 (X L)) :
    |coeff (U L) (V L) d - ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
      (7 / 4 * L) / intervalMass (U L) (V L)| ≤
      2 * d / exp (15 / 4 * L) / intervalMass (U L) (V L) := by
  obtain ⟨hd0, hd1⟩ := mem_Ioc.mp hd
  have hdp : 0 < (d : ℝ) := by positivity
  have hd' : (d : ℝ) ≤ exp (3 * L) := (Nat.le_floor_iff (exp_pos _).le).mp hd1
  have huv : U L ≤ V L := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  let x := exp (15 / 4 * L) / d
  let y := exp (11 / 2 * L) / d
  have he : 4 ≤ exp (3 / 4 * L) := by
    linarith only [Real.add_one_le_exp (3 / 4 * L), hL]
  have hx : 4 ≤ x := by
    rw [show x = exp (15 / 4 * L) / d from rfl, le_div_iff₀ hdp]
    refine (mul_le_mul he hd' hdp.le (exp_pos _).le).trans ?_
    rw [← exp_add, show 3 / 4 * L + 3 * L = 15 / 4 * L by ring]
  have hxy : 2 * x ≤ y := by
    unfold x y
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hdp.le
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp (7 / 4 * L) by
      linarith [Real.add_one_le_exp (7 / 4 * L)]) (exp_pos _).le).trans ?_
    rw [← exp_add, show 7 / 4 * L + 15 / 4 * L = 11 / 2 * L by ring]
  have hy : 4 ≤ y := by linarith
  have hdiff : log y - log x = 7 / 4 * L := by
    unfold x y
    rw [log_div (exp_pos _).ne' hdp.ne', log_div (exp_pos _).ne' hdp.ne', log_exp, log_exp]
    ring
  have hdis : |intervalMass (U L / d) (V L / d) - 7 / 4 * L| ≤ 2 * d / exp (15 / 4 * L) := by
    rw [intervalMass_sub (Nat.div_le_div_right huv), ← hdiff]
    have he₁ : ⌊x⌋₊ = U L / d := Nat.floor_div_natCast _ _
    have he₂ : ⌊y⌋₊ = V L / d := Nat.floor_div_natCast _ _
    rw [← he₁, ← he₂, show (harmonic ⌊y⌋₊ : ℝ) - harmonic ⌊x⌋₊ - (log y - log x) =
      ((harmonic ⌊y⌋₊ : ℝ) - log y - eulerMascheroniConstant) -
      ((harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant) by ring]
    refine (abs_sub _ _).trans ((add_le_add (harmonic_discrepancy hy)
      (harmonic_discrepancy hx)).trans ?_)
    have hx0 : 0 < x := by linarith
    have h : 4 / (3 * y) ≤ 4 / (3 * (2 * x)) := by gcongr
    refine (add_le_add_left h _).trans ?_
    unfold x
    field_simp
    norm_num
  have hmass : 0 < intervalMass (U L) (V L) := by linarith [long_mass hL]
  rw [coeff, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hmass]
  refine div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) ?_).trans hdis) hmass.le
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private lemma long_pointwise {L : ℝ} (hL : 17 ≤ L) {n : ℕ} (hn : n ∈ Ioc 0 (X L))
    (hn1 : n ≠ 1) : |long L n| ≤
      2 * n * (1 + 3 * L) / exp (15 / 4 * L) / intervalMass (U L) (V L) := by
  have hn0 := (mem_Ioc.mp hn).1
  have hnv : n ≤ V L := (mem_Ioc.mp hn).2.trans (Nat.floor_mono (exp_le_exp.mpr (by linarith)))
  have hd (d : ℕ) (hd : d ∈ n.divisors) : d ∈ Ioc 0 (X L) :=
    mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hn0
      (Nat.dvd_of_mem_divisors hd)).trans (mem_Ioc.mp hn).2⟩
  have hf : (Ioc 0 (V L)).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hn0.ne'⟩, fun h => ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hn0,
      (Nat.le_of_dvd hn0 h.1).trans hnv⟩, h.1⟩⟩
  have hmu : ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) = 0 := by
    rw [← Int.cast_sum]
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, hn1,
      ite_false] at h
    exact_mod_cast h
  have hdn : ∑ d ∈ n.divisors, (d : ℝ) ≤ n * (1 + 3 * L) := by
    have hs : ∑ d ∈ n.divisors, (d : ℝ) = (n : ℝ) * ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
      rw [← Nat.sum_div_divisors n (fun d => (d : ℝ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd' => ?_
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd') (by
        have := Nat.pos_of_mem_divisors hd'; positivity), div_eq_mul_inv]
    rw [hs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (show n.divisors ⊆ Ioc 0 (X L) from
      fun _ h => hd _ h) (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
    change intervalMass 0 (X L) ≤ _
    rw [intervalMass_zero]
    simpa only [X, log_exp] using harmonic_floor_le_one_add_log (exp (3 * L))
      (one_le_exp (by linarith))
  have hm : 0 < intervalMass (U L) (V L) := by linarith [long_mass hL]
  rw [long, divWeight, ← Finset.sum_filter, hf]
  let c := 7 / 4 * L
  let H := intervalMass (U L) (V L)
  have hz : (∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * c / H) = 0 := by
    rw [← Finset.sum_div, ← Finset.sum_mul, hmu, zero_mul, zero_div]
  rw [← sub_zero (∑ d ∈ n.divisors, coeff (U L) (V L) d), ← hz, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun d hd' => coeff_approx hL (hd d hd'))).trans ?_)
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, mul_assoc]
  gcongr

private lemma coeff_one {a b : ℕ} (hb : 0 < b) (hm : 0 < intervalMass a b) :
    divWeight (Ioc 0 b) (coeff a b) 1 = 1 := by
  unfold divWeight
  rw [Finset.sum_eq_single 1]
  · simp [coeff, hm.ne']
  · intro d _ hd
    simp [hd]
  · exact fun h => (h (mem_Ioc.mpr ⟨one_pos, hb⟩)).elim

private lemma short_average {L : ℝ} (hL : 17 ≤ L) :
    ∑ n ∈ Ioc 0 (X L), |short L n| ≤ exp (3 * L) * (1 + L / 2) := by
  have hm : 0 < intervalMass 0 (W L) := by linarith [short_mass (L := L)]
  have hc (d : ℕ) : |coeff 0 (W L) d| ≤ 1 := by
    have hμ : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [coeff, Nat.zero_div, abs_div, abs_mul, abs_of_nonneg (intervalMass_nonneg _ _),
      abs_of_pos hm, div_le_iff₀ hm, one_mul]
    refine (mul_le_of_le_one_left (intervalMass_nonneg _ _) hμ).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans (Nat.div_le_self _ _)⟩)
      (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ n ∈ Ioc 0 (X L), ∑ d ∈ Ioc 0 (W L), if d ∣ n then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun n _ => ?_
      unfold short divWeight
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun d _ => ?_
      by_cases hd : d ∣ n <;> simp [hd, hc]
    _ ≤ exp (3 * L) * intervalMass 0 (W L) := by
      rw [Finset.sum_comm, intervalMass, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      rw [Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div, ← div_eq_mul_inv]
      have hd0 := (mem_Ioc.mp hd).1
      rw [le_div_iff₀ (by positivity)]
      exact (show ((X L / d : ℕ) : ℝ) * d ≤ (X L : ℝ) by
        exact_mod_cast Nat.div_mul_le_self (X L) d).trans (Nat.floor_le (exp_pos _).le)
    _ ≤ _ := by
      rw [intervalMass_zero]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      simpa only [W, log_exp] using harmonic_floor_le_one_add_log (exp (L / 2))
        (one_le_exp (by linarith))

private lemma low_numeric {L : ℝ} (hL : 17 ≤ L) :
    4 * (1 + L / 2) * exp (-(12 / 25 * L)) ≤ 3 / 200 := by
  have hb : 2800 ≤ exp 8 := by
    calc
      _ ≤ (2.7 : ℝ) ^ 8 := by norm_num
      _ ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = _ := by rw [← exp_nat_mul]; norm_num
  have he := add_one_le_exp (12 / 25 * L - 8)
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h : 2800 * (12 / 25 * L - 8 + 1) ≤ exp (12 / 25 * L) := by
    refine (mul_le_mul hb he (by linarith) (exp_pos _).le).trans ?_
    rw [← exp_add, add_sub_cancel]
  linarith

private lemma low_detector {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) :
    ‖detector (Ioc 0 (X L)) (long L) (short L) z - 1‖ ≤ 3 / 200 := by
  have hL' : 0 < L := by linarith
  have hx : 0 < X L := Nat.floor_pos.mpr (one_le_exp (by linarith))
  have hv' : 0 < V L := Nat.floor_pos.mpr (one_le_exp (by linarith))
  have hw : 0 < W L := Nat.floor_pos.mpr (one_le_exp (by linarith))
  have hmass : 0 < intervalMass (U L) (V L) := by linarith [long_mass hL]
  have h₁ : long L 1 = 1 := coeff_one hv' hmass
  have h₂ : short L 1 = 1 := coeff_one hw (by linarith [short_mass (L := L)])
  let I := Ioc 0 (X L)
  let D := 4 * exp (27 / 100 * L) / exp (15 / 4 * L)
  have hd : 0 ≤ D := by unfold D; positivity
  have hbound (n : ℕ) (hn : n ∈ I.erase 1) :
      ‖(long L n : ℂ) * short L n * (n : ℂ) ^ (-z)‖ ≤ D * |short L n| := by
    obtain ⟨hne, hn'⟩ := mem_erase.mp hn
    obtain ⟨hn0, hnx⟩ := mem_Ioc.mp hn'
    have hnp : 0 < (n : ℝ) := by positivity
    have hnle : (n : ℝ) ≤ exp (3 * L) := (Nat.le_floor_iff (exp_pos _).le).mp hnx
    have hp : (n : ℝ) * (n : ℝ) ^ (-z.re) ≤ exp (27 / 100 * L) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnp, Real.rpow_def_of_pos hnp, exp_le_exp]
      have hln := log_le_log hnp hnle
      rw [log_exp] at hln
      have hr := near_re hL hv hz
      nlinarith [mul_le_mul_of_nonneg_right hln (by linarith : 0 ≤ 1 + -z.re),
        mul_le_mul_of_nonneg_left hr.1.le hL'.le]
    have hmul : 2 * (1 + 3 * L) / intervalMass (U L) (V L) ≤ 4 := by
      rw [div_le_iff₀ hmass]
      linarith [long_mass hL]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn0, Complex.neg_re, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right (long_pointwise hL hn' hne) (by positivity)).trans ?_
    rw [show 2 * (n : ℝ) * (1 + 3 * L) / exp (15 / 4 * L) / intervalMass (U L) (V L) *
        (n : ℝ) ^ (-z.re) = (2 * (1 + 3 * L) / intervalMass (U L) (V L)) *
        ((n : ℝ) * (n : ℝ) ^ (-z.re)) / exp (15 / 4 * L) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul hmul hp (by positivity) (by norm_num))
      (exp_pos _).le
  unfold detector
  rw [← Finset.sum_erase_add _ _ (show 1 ∈ Ioc 0 (X L) from mem_Ioc.mpr ⟨one_pos, hx⟩),
    h₁, h₂, Complex.ofReal_one, one_mul, one_mul, Nat.cast_one, Complex.one_cpow,
    add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbound).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset 1 I) (fun _ _ _ => abs_nonneg _)).trans (short_average hL)) hd).trans ?_
  refine le_trans (le_of_eq ?_) (low_numeric hL)
  unfold D
  rw [div_eq_mul_inv, ← exp_neg]
  rw [show -(12 / 25 * L) = 27 / 100 * L + -(15 / 4 * L) + 3 * L by ring,
    exp_add, exp_add]
  ring

private lemma high_detector {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) :
    ‖detector (Ioc 0 (Y L)) (long L) (short L) z‖ ≤ 9 / 200 := by
  let P := (residue (Ioc 0 (V L)) (Ioc 0 (W L)) (coeff (U L) (V L)) (coeff 0 (W L)) : ℂ) *
    pole L z
  have hP : ‖P‖ ≤ 1 / 200 := cross_pole hL hv hz
  have he := sieve_error_le (Ioc 0 (V L)) (Ioc 0 (W L)) (Ioc 0 (Y L))
    (coeff (U L) (V L)) (coeff 0 (W L)) (fun n => (n : ℂ) ^ (-z)) (pole L z)
    (1 / 25 / exp (6 * L)) (fun d hd e he => zeta_truncation hL hv hz
      (Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1) (by
        simpa only [show 11 / 2 * L + L / 2 = 6 * L by ring] using
          lcm_bound (A := 11 / 2 * L) (B := L / 2) hd he))
  have h : ‖detector (Ioc 0 (Y L)) (long L) (short L) z - P‖ ≤ 1 / 25 := by
    refine he.trans ?_
    have hb := coeff_bounds hL
    calc
      _ ≤ exp (11 / 2 * L) * exp (L / 2) * (1 / 25 / exp (6 * L)) := by
        gcongr
        · exact hb.1
        · exact hb.2
      _ = _ := by
        rw [← exp_add, show 11 / 2 * L + L / 2 = 6 * L by ring]
        field_simp
  linarith only [h, hP, norm_sub_norm_le (detector (Ioc 0 (Y L)) (long L) (short L) z) P]

private lemma detects_zero {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z : ℂ} (hz : near L v z) :
    (detector (band L) (long L) (short L) z).re ≤ -(47 / 50) := by
  have hxy : X L ≤ Y L := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  have hdecomp : detector (Ioc 0 (X L)) (long L) (short L) z +
      detector (band L) (long L) (short L) z = detector (Ioc 0 (Y L)) (long L) (short L) z := by
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hxy
  have hlo := (Complex.abs_re_le_norm _).trans (low_detector hL hv hz)
  rw [Complex.sub_re, Complex.one_re] at hlo
  have hhi := (Complex.re_le_norm _).trans (high_detector hL hv hz)
  rw [← hdecomp, Complex.add_re] at hhi
  linarith only [hhi, (abs_le.mp hlo).1]

private def primesTo (b : ℕ) := (Ioc 0 b).filter Nat.Prime

private lemma log_recip_tail {b : ℕ} (hb : 1 ≤ b) :
    ∑ n ∈ Ioc 1 b, log n / ((n : ℝ) * (n - 1 : ℝ)) ≤ 3 / 2 := by
  let g (n : ℕ) := log n / ((n : ℝ) * (n - 1 : ℝ))
  let f (n : ℕ) := 1 / (n : ℝ) ^ 2
  have hu : (∑ n ∈ Ioc 1 b, g n) + log ((b : ℝ) + 1) / b ≤
      log 2 + ∑ n ∈ Ioc 1 b, f n := by
    induction b, hb using Nat.le_induction with
    | base => norm_num
    | succ b hb ih =>
      have hb' : 0 < (b : ℝ) := by positivity
      have he (h : ℕ → ℝ) : ∑ n ∈ Ioc 1 (b + 1), h n = (∑ n ∈ Ioc 1 b, h n) + h (b + 1) := by
        have hs : Ioc b (b + 1) = {b + 1} := by ext; simp
        rw [← Finset.sum_Ioc_consecutive h hb (Nat.le_succ b), hs, Finset.sum_singleton]
      rw [he g, he f]
      have h : g (b + 1) + log ((↑(b + 1 : ℕ) : ℝ) + 1) / ↑(b + 1 : ℕ) ≤
          log (b + 1 : ℝ) / b + f (b + 1) := by
        have hd := log_le_sub_one_of_pos
          (by positivity : (0 : ℝ) < ((b : ℝ) + 1 + 1) / (b + 1))
        rw [log_div (by positivity) (by positivity)] at hd
        unfold g f
        push_cast
        rw [add_sub_cancel_right]
        have hd' := mul_le_mul_of_nonneg_right hd (show 0 ≤ (1 : ℝ) / (b + 1) by positivity)
        field_simp at hd' ⊢
        linarith [mul_le_mul_of_nonneg_left hd' hb'.le]
      linarith only [ih, h]
  have ht := hasSum_zeta_two.summable.sum_le_tsum (Ioc 0 b) (fun _ _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq, ← Finset.sum_Ioc_consecutive _ (by decide : 0 ≤ 1) hb,
    show Ioc 0 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
    Nat.cast_one, one_pow, div_one] at ht
  change (∑ n ∈ Ioc 1 b, g n) ≤ _
  have hpos : 0 ≤ log ((b : ℝ) + 1) / b := div_nonneg
    (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) b])) (by positivity)
  change 1 + (∑ n ∈ Ioc 1 b, f n) ≤ _ at ht
  nlinarith only [hu, ht, hpos, pi_lt_d2, pi_pos, log_two_lt_d9]

private lemma prime_log_over_p {b : ℕ} (hb : 1 ≤ b) :
    (∑ p ∈ primesTo b, log p / p) ≤ log b + 3 / 2 := by
  have hb' : 0 < (b : ℝ) := by positivity
  have htheta : (∑ p ∈ primesTo b, log p) ≤ 3 / 2 * b := by
    have ht := Chebyshev.theta_le_log4_mul_x hb'.le
    rw [Chebyshev.theta, Nat.floor_natCast] at ht
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ hb'.le)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hd (n : ℕ) (hn : n ∈ Ioc 0 b) :
      (∑ p ∈ primesTo b, if p ∣ n then log p else 0) ≤ log b := by
    have hn0 := (mem_Ioc.mp hn).1
    have hs : (primesTo b).filter (fun p => p ∣ n) = n.primeFactors := by
      ext p
      simp only [primesTo, mem_filter, mem_Ioc, Nat.mem_primeFactors]
      exact ⟨fun h => ⟨h.1.2, h.2, hn0.ne'⟩, fun h => ⟨⟨⟨h.1.pos,
        (Nat.le_of_dvd hn0 h.2.1).trans (mem_Ioc.mp hn).2⟩, h.1⟩, h.2.1⟩⟩
    have hne (p : ℕ) (hp : p ∈ n.primeFactors) : (p : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Finset.sum_filter, hs, ← Real.log_prod (f := fun p : ℕ => (p : ℝ)) hne,
      ← Nat.cast_prod]
    exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (Nat.squarefree_prod_primeFactors n).ne_zero)) (Nat.cast_le.mpr
        ((Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)).trans (mem_Ioc.mp hn).2))
  have hsum := Finset.sum_le_sum hd
  rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at hsum
  apply le_of_mul_le_mul_left _ hb'
  rw [Finset.mul_sum, mul_add]
  refine le_trans ?_ (add_le_add hsum (show (∑ p ∈ primesTo b, log p) ≤ b * (3 / 2) by
    rwa [mul_comm]))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp0 := (mem_filter.mp hp).2.pos
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
  have hle := Nat.lt_floor_add_one ((b : ℝ) / p)
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hle
  have h := mul_le_mul_of_nonneg_right hle.le (log_natCast_nonneg p)
  rw [div_mul_eq_mul_div, add_mul, one_mul] at h
  rw [← mul_div_assoc]
  exact h

private lemma prime_shift_bound {b : ℕ} (hb : 1 ≤ b) :
    (∑ p ∈ primesTo b, log p / ((p : ℝ) - 1)) ≤ log b + 3 := by
  have hs : primesTo b ⊆ Ioc 1 b := by
    intro p hp
    exact mem_Ioc.mpr ⟨(mem_filter.mp hp).2.one_lt, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have ht := (Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun n : ℕ =>
    log n / ((n : ℝ) * (n - 1 : ℝ))) (fun n hn _ => div_nonneg (log_natCast_nonneg _)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (mem_Ioc.mp hn).1.le))))).trans
        (log_recip_tail hb)
  refine le_trans (le_of_eq ?_) ((add_le_add (prime_log_over_p hb) ht).trans (by linarith))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  have hp' : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  ring

/- The quadratic form at exponent `s` is the expected square of the sieve polynomial
on independent prime subsets with inclusion probabilities `p ^ (-s)`. -/
private def primeAtom (s : ℝ) (P S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, (p : ℝ) ^ (-s)) * ∏ p ∈ P \ S, (1 - (p : ℝ) ^ (-s))

private def primePolynomial (b : ℕ) (a : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 b, if d.primeFactors ⊆ S then a d else 0

private def tiltedForm (s : ℝ) (b : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 b, ∑ e ∈ Ioc 0 b, a d * a e * (Nat.lcm d e : ℝ) ^ (-s)

private lemma primeAtom_marginal (s : ℝ) {P Q : Finset ℕ} (hQ : Q ⊆ P) :
    (∑ S ∈ P.powerset, if Q ⊆ S then primeAtom s P S else 0) =
      ∏ p ∈ Q, (p : ℝ) ^ (-s) := by
  let f (p : ℕ) := (p : ℝ) ^ (-s)
  let g (p : ℕ) := if p ∈ Q then 0 else 1 - f p
  calc
    _ = ∑ S ∈ P.powerset, (∏ p ∈ S, f p) * ∏ p ∈ P \ S, g p := by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hs : Q ⊆ S
      · rw [ite_eq_left hs, primeAtom]
        refine congrArg ((∏ p ∈ S, f p) * ·) (Finset.prod_congr rfl fun p hp => ?_)
        exact (ite_eq_right (fun h => (mem_sdiff.mp hp).2 (hs h))).symm
      · obtain ⟨p, hp, hps⟩ := Finset.not_subset.mp hs
        rw [ite_eq_right hs, Finset.prod_eq_zero (mem_sdiff.mpr ⟨hQ hp, hps⟩)
          (show g p = 0 by simp [g, hp]), mul_zero]
    _ = ∏ p ∈ P, (f p + g p) := (Finset.prod_add f g P).symm
    _ = ∏ p ∈ Q, (f p + g p) := by
      exact (Finset.prod_subset hQ (fun p _ hp => by simp [g, hp])).symm
    _ = _ := Finset.prod_congr rfl fun p hp => by simp [g, hp, f]

private lemma prime_support_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    (∏ p ∈ d.primeFactors ∪ e.primeFactors, p) = Nat.lcm d e := by
  have hk := (Nat.lcm_pos (Nat.pos_of_ne_zero hd.ne_zero) (Nat.pos_of_ne_zero he.ne_zero)).ne'
  apply Nat.dvd_antisymm
  · have hsub : d.primeFactors ∪ e.primeFactors ⊆ (Nat.lcm d e).primeFactors :=
      Finset.union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left d e) hk)
        (Nat.primeFactors_mono (Nat.dvd_lcm_right d e) hk)
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  · apply Nat.lcm_dvd
    · exact (dvd_of_eq (Nat.prod_primeFactors_of_squarefree hd).symm).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left)
    · exact (dvd_of_eq (Nat.prod_primeFactors_of_squarefree he).symm).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right)

private lemma prime_support_subset {d b : ℕ} (hd : d ∈ Ioc 0 b) : d.primeFactors ⊆ primesTo b := by
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,
    (Nat.le_of_dvd (mem_Ioc.mp hd).1 (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Ioc.mp hd).2⟩, h⟩

private lemma prod_nat_rpow (P : Finset ℕ) (x : ℝ) :
    (∏ p ∈ P, (p : ℝ) ^ x) = (↑(∏ p ∈ P, p) : ℝ) ^ x := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), ih]

private lemma tiltedForm_eq (s : ℝ) (b : ℕ) (a : ℕ → ℝ)
    (ha : ∀ d ∈ Ioc 0 b, ¬Squarefree d → a d = 0) :
    tiltedForm s b a = ∑ S ∈ (primesTo b).powerset,
      primePolynomial b a S ^ 2 * primeAtom s (primesTo b) S := by
  symm
  unfold primePolynomial tiltedForm
  simp only [sq, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd' : Squarefree d
  · by_cases he' : Squarefree e
    · have hQ := Finset.union_subset (prime_support_subset hd) (prime_support_subset he)
      have h := primeAtom_marginal s hQ
      rw [prod_nat_rpow, prime_support_lcm hd' he'] at h
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h₁ : d.primeFactors ⊆ S <;> by_cases h₂ : e.primeFactors ⊆ S <;>
        simp [Finset.union_subset_iff, h₁, h₂]
    · simp [ha e he he']
  · simp [ha d hd hd']

private lemma primeAtom_nonneg {s : ℝ} (hs : 0 ≤ s) (b : ℕ) (S : Finset ℕ) :
    0 ≤ primeAtom s (primesTo b) S := by
  unfold primeAtom
  refine mul_nonneg (Finset.prod_nonneg fun p _ => by positivity)
    (Finset.prod_nonneg fun p hp => sub_nonneg.mpr ?_)
  have h := (mem_filter.mp (mem_sdiff.mp hp).1).2.one_lt
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h.le) (by linarith)

private lemma tiltedForm_one (b : ℕ) (a : ℕ → ℝ) :
    tiltedForm 1 b a = residue (Ioc 0 b) (Ioc 0 b) a a := by
  simp only [tiltedForm, residue, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one, div_eq_mul_inv]

private lemma prime_complement_le (t : ℝ) {p : ℕ} (hp : p.Prime) :
    1 - (p : ℝ) ^ (-(1 + t)) ≤
      (1 - (p : ℝ) ^ (-(1 : ℝ))) * exp (t * (log p / ((p : ℝ) - 1))) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p : ℝ) := by linarith
  have hpd : 0 < (p : ℝ) - 1 := by linarith
  have ht' := add_one_le_exp (log p * -t)
  have hn : 0 ≤ 1 - (p : ℝ) ^ (-(1 : ℝ)) := sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hn)
  rw [neg_add, Real.rpow_add hp0, Real.rpow_neg hp0.le, Real.rpow_one,
    Real.rpow_def_of_pos hp0 (-t)]
  field_simp
  rw [mul_neg] at ht'
  linarith only [ht']

private lemma primeAtom_le {t : ℝ} (ht : 0 < t) {b : ℕ} {S : Finset ℕ} (hS : S ⊆ primesTo b) :
    primeAtom (1 + t) (primesTo b) S ≤ primeAtom 1 (primesTo b) S *
      exp (t * (∑ p ∈ primesTo b, log p / ((p : ℝ) - 1))) := by
  let P := primesTo b
  let g (p : ℕ) := log p / ((p : ℝ) - 1)
  have hp (p : ℕ) (h : p ∈ P) := (mem_filter.mp h).2
  have hgn (p : ℕ) (h : p ∈ P) : 0 ≤ g p :=
    div_nonneg (log_natCast_nonneg p) (sub_nonneg.mpr (by exact_mod_cast (hp p h).one_lt.le))
  have hsub : ∑ p ∈ P \ S, g p ≤ ∑ p ∈ P, g p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p h _ => hgn p h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsub ht.le)) (primeAtom_nonneg zero_le_one b S))
  unfold primeAtom
  rw [mul_assoc, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine mul_le_mul ?_ ?_ ?_ (Finset.prod_nonneg fun _ _ => by positivity)
  · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p h => ?_
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hp p (hS h)).one_lt.le) (by linarith)
  · refine Finset.prod_le_prod₀ ?_ (fun p h => prime_complement_le t (hp p (mem_sdiff.mp h).1))
    intro p h
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (hp p (mem_sdiff.mp h).1).one_lt.le) (by linarith))
  · refine Finset.prod_nonneg fun p h => sub_nonneg.mpr ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (hp p (mem_sdiff.mp h).1).one_lt.le) (by linarith)

private lemma tiltedForm_le {t : ℝ} (ht : 0 < t) (b : ℕ) (a : ℕ → ℝ)
    (ha : ∀ d ∈ Ioc 0 b, ¬Squarefree d → a d = 0) :
    0 ≤ tiltedForm (1 + t) b a ∧ tiltedForm (1 + t) b a ≤
      exp (t * (∑ p ∈ primesTo b, log p / ((p : ℝ) - 1))) * residue (Ioc 0 b) (Ioc 0 b) a a := by
  rw [← tiltedForm_one, tiltedForm_eq (1 + t) b a ha, tiltedForm_eq 1 b a ha]
  constructor
  · exact Finset.sum_nonneg fun S _ =>
      mul_nonneg (sq_nonneg _) (primeAtom_nonneg (by positivity) _ _)
  · rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (primeAtom_le ht (mem_powerset.mp hS)) (sq_nonneg _)

private def pSeries (s : ℝ) := ∑' n : ℕ, (n : ℝ) ^ (-s)

private lemma pSeries_bound {t : ℝ} (ht : 0 < t) : pSeries (1 + t) ≤ 1 + 1 / t := by
  have he : -(1 + t) < -1 := by linarith
  let f (x : ℝ) := x ^ (-(1 + t))
  have ha : AntitoneOn f (Set.Ici (↑(1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    have hx' : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < ↑(1 : ℕ)) hx
    exact Real.rpow_le_rpow_of_nonpos hx' hxy (by linarith)
  have htail := ha.tsum_comp_add_le_integral 1
    (integrableOn_Ioi_rpow_of_lt he (by norm_num)) (fun x hx =>
      Real.rpow_nonneg (le_trans (Nat.cast_nonneg _) (le_of_lt hx)) _)
  unfold f at htail
  rw [integral_Ioi_rpow_of_lt he (by norm_num), Nat.cast_one, Real.one_rpow,
    show -(1 + t) + 1 = -t by ring, neg_div_neg_eq] at htail
  have hs := Real.summable_nat_rpow.mpr he
  rw [pSeries, ← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.cast_zero, Nat.cast_one, Real.zero_rpow (by linarith : -(1 + t) ≠ 0),
    Real.one_rpow, zero_add]
  exact add_le_add_right htail _

private lemma hasSum_multiples_rpow {s : ℝ} (hs : 1 < s) {k : ℕ} (hk : 0 < k) :
    HasSum (fun n : ℕ => if k ∣ n then (n : ℝ) ^ (-s) else 0)
      ((k : ℝ) ^ (-s) * pSeries s) := by
  have hinj : Function.Injective (fun n : ℕ => k * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hk h
  rw [← hinj.hasSum_iff]
  · have h : HasSum (fun n : ℕ => (n : ℝ) ^ (-s)) (pSeries s) :=
      (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).hasSum
    simpa only [Function.comp_def, dvd_mul_right, ite_true, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] using h.mul_left ((k : ℝ) ^ (-s))
  · intro n hn
    exact ite_eq_right (fun h => hn (by obtain ⟨i, rfl⟩ := h; exact ⟨i, rfl⟩))

private lemma hasSum_divisor_square {s : ℝ} (hs : 1 < s) (b : ℕ) (a : ℕ → ℝ) :
    HasSum (fun n : ℕ => divWeight (Ioc 0 b) a n ^ 2 / (n : ℝ) ^ s)
      (pSeries s * tiltedForm s b a) := by
  have h : HasSum (fun n : ℕ => ∑ d ∈ Ioc 0 b, ∑ e ∈ Ioc 0 b,
      a d * a e * (if Nat.lcm d e ∣ n then (n : ℝ) ^ (-s) else 0))
      (∑ d ∈ Ioc 0 b, ∑ e ∈ Ioc 0 b, a d * a e *
        ((Nat.lcm d e : ℝ) ^ (-s) * pSeries s)) :=
    hasSum_sum fun d hd => hasSum_sum fun e he => (hasSum_multiples_rpow hs
      (Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1)).mul_left _
  convert h using 1
  · funext n
    rw [divWeight, sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hd : d ∣ n <;> by_cases he : e ∣ n <;>
      simp [Nat.lcm_dvd_iff, hd, he, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  · rw [tiltedForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring

private lemma divisor_square_tilt {b : ℕ} (a : ℕ → ℝ)
    (ha : ∀ d ∈ Ioc 0 b, ¬Squarefree d → a d = 0) {t : ℝ} (ht : 0 < t) (I : Finset ℕ) :
    (∑ n ∈ I, divWeight (Ioc 0 b) a n ^ 2 / (n : ℝ) ^ (1 + t)) ≤
      (1 + 1 / t) * exp (t * (∑ p ∈ primesTo b, log p / ((p : ℝ) - 1))) *
        residue (Ioc 0 b) (Ioc 0 b) a a := by
  have h := hasSum_divisor_square (by linarith : 1 < 1 + t) b a
  have hfin := h.summable.sum_le_tsum I (fun _ _ => by positivity)
  rw [h.tsum_eq] at hfin
  obtain ⟨hpos, htilt⟩ := tiltedForm_le ht b a ha
  rw [mul_assoc (1 + 1 / t)]
  exact hfin.trans (mul_le_mul (pSeries_bound ht) htilt hpos (by positivity))

private lemma sharp_long_mass {L : ℝ} (hL : 17 ≤ L) :
    7 / 4 * L - 1 / 100 ≤ intervalMass (U L) (V L) := by
  have hl := level_large hL
  have hd (x : ℝ) (hx : L ≤ x) :
      |(harmonic ⌊exp x⌋₊ : ℝ) - x - eulerMascheroniConstant| ≤ 1 / 200 := by
    have hxe := hl.trans (exp_le_exp.mpr hx)
    have h := harmonic_discrepancy (by linarith : 4 ≤ exp x)
    rw [log_exp] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have huv : U L ≤ V L := Nat.floor_mono (exp_le_exp.mpr (by linarith))
  rw [intervalMass_sub huv, U, V]
  linarith only [(abs_le.mp (hd (11 / 2 * L) (by linarith))).1,
    (abs_le.mp (hd (15 / 4 * L) (by linarith))).2]

private lemma long_tilt_factor {L : ℝ} (hL : 17 ≤ L) :
    (1 + 1 / eta L) * exp (eta L * (log (V L) + 3)) ≤ 9 * intervalMass (U L) (V L) := by
  have hl : 0 < L := by linarith
  have hv : 0 < (V L : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr (one_le_exp (by linarith)))
  have hv' := log_le_log hv (show (V L : ℝ) ≤ exp (11 / 2 * L) from Nat.floor_le (by positivity))
  rw [log_exp] at hv'
  have h₁ : eta L * (log (V L) + 3) ≤ 19 / 20 := by
    rw [eta, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h₂ : exp (19 / 20) ≤ 259 / 100 := by
    have h := add_one_le_exp (1 / 20)
    have h' := mul_le_mul_of_nonneg_left h (exp_pos (19 / 20)).le
    rw [← exp_add, show 19 / 20 + 1 / 20 = (1 : ℝ) by norm_num] at h'
    linarith only [h', exp_one_lt_d9]
  have h₃ : 1 / eta L = 6 * L := by unfold eta; field_simp
  rw [h₃]
  refine (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr h₁).trans h₂) (by positivity)).trans ?_
  linarith only [sharp_long_mass hL, hL]

private lemma long_energy {L : ℝ} (hL : 17 ≤ L) :
    ∑ n ∈ band L, long L n ^ 2 / scale L n ≤ 8 := by
  have hL' : 0 < L := by linarith
  have hv : 1 ≤ V L := Nat.floor_pos.mpr (one_le_exp (by linarith))
  have hm : 0 < intervalMass (U L) (V L) := by linarith [long_mass hL]
  have ha : ∀ d ∈ Ioc 0 (V L), ¬Squarefree d → coeff (U L) (V L) d = 0 := by
    intro d _ hd
    simp [coeff, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  have he := divisor_square_tilt _ ha (t := eta L) (by unfold eta; positivity)
    (insert 1 (band L))
  have hne : 1 ∉ band L := by
    have hx : 1 ≤ X L := Nat.floor_pos.mpr (one_le_exp (by linarith))
    exact fun hn => hx.not_gt (mem_Ioc.mp hn).1
  have h₁ : long L 1 = 1 := coeff_one (by omega) hm
  change (∑ n ∈ insert 1 (band L), long L n ^ 2 / scale L n) ≤ _ at he
  rw [Finset.sum_insert hne, h₁, show scale L 1 = 1 by simp [scale], one_pow, div_one] at he
  obtain ⟨hpos, hr⟩ := residue_le_bucket_sum _ _ _ _ hm hm
  have hsum : (∑ k ∈ Ioc 0 (V L), bucket (U L) (V L) k) ≤ intervalMass (U L) (V L) := by
    rw [bucket_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have hr' := hr.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum hm.le) hm.le)
  rw [div_self hm.ne'] at hr'
  have heta : 0 < eta L := by unfold eta; positivity
  have htilt := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (prime_shift_bound hv) heta.le))
    (by positivity : 0 ≤ 1 + 1 / eta L)).trans (long_tilt_factor hL)
  have h := he.trans (mul_le_mul htilt hr' hpos (by positivity))
  rw [mul_one_div, mul_div_cancel_right₀ _ hm.ne'] at h
  linarith

private def shortResidue (L : ℝ) :=
  residue (Ioc 0 (W L)) (Ioc 0 (W L)) (coeff 0 (W L)) (coeff 0 (W L))

private lemma short_residue_bounds {L : ℝ} (hL : 17 ≤ L) :
    0 ≤ shortResidue L ∧ shortResidue L ≤ 2 / L := by
  have hL' : 0 < L := by linarith
  have hm : 0 < intervalMass 0 (W L) := by linarith [short_mass (L := L)]
  obtain ⟨h₁, h₂⟩ := residue_le_bucket_sum _ _ _ _ hm hm
  refine ⟨h₁, h₂.trans ?_⟩
  rw [bucket_sum]
  have h : (∑ n ∈ Ioc 0 (W L) with core n ≤ W L, (n : ℝ)⁻¹) ≤ intervalMass 0 (W L) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hm.le) hm.le).trans ?_
  rw [div_self hm.ne', div_le_div_iff₀ hm hL']
  linarith [short_mass (L := L)]

private def shift (L : ℝ) (z : ℂ) := 1 + (eta L : ℂ) / 2 - z

private def atEnd (L c : ℝ) (z : ℂ) := Complex.exp (shift L z * (c * L : ℝ))

private def cauchy (p u : ℂ → ℂ) (z w : ℂ) := u z * conj (u w) / (p z + conj (p w))

private def mainKernel (L : ℝ) (z w : ℂ) :=
  cauchy (shift L) (atEnd L 8) z w - cauchy (shift L) (atEnd L 3) z w

private def gramTerm (L : ℝ) (z w : ℂ) (n : ℕ) :=
  (scale L n : ℂ) * ((n : ℂ) ^ (-z) * conj ((n : ℂ) ^ (-w)))

private def gram (L : ℝ) (z w : ℂ) :=
  ∑ n ∈ band L, (short L n : ℂ) * short L n * gramTerm L z w n

private def form (s : Finset ℂ) (K : ℂ → ℂ → ℂ) : ℝ :=
  ∑ z ∈ s, zetaOrder z * ∑ w ∈ s, zetaOrder w * (K z w).re

private lemma gram_power (L : ℝ) (z w : ℂ) {n : ℕ} (hn : 0 < n) :
    gramTerm L z w n = (n : ℂ) ^ (shift L z + conj (shift L w) - 1) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : conj ((n : ℂ) ^ (-w)) = (n : ℂ) ^ conj (-w) := by
    rw [Complex.cpow_conj _ _ (by simp [Complex.natCast_arg, Real.pi_ne_zero.symm]),
      map_natCast]
  rw [gramTerm, scale, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    hc, ← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne]
  congr 1
  simp [shift, map_ofNat]
  ring

private lemma gram_primitive (L c : ℝ) (z w : ℂ) :
    primitive (c * L) (shift L z + conj (shift L w) - 1) =
      cauchy (shift L) (atEnd L c) z w := by
  rw [primitive, sub_add_cancel, cauchy, atEnd, atEnd, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, ← Complex.exp_add]
  congr 2
  ring

private lemma gram_truncation {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z w : ℂ} (hz : near L v z) (hw : near L v w) {k : ℕ} (hk : 0 < k)
    (hk' : (k : ℝ) ≤ exp L) :
    ‖kernelError (band L) (gramTerm L z w) (mainKernel L z w) k‖ ≤ 1 / 100 / exp L := by
  let r := shift L z + conj (shift L w) - 1
  have hL0 : 0 < L := by linarith
  have heta : 0 < eta L ∧ eta L ≤ 1 / 100 := by
    unfold eta
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hr : -1 < r.re ∧ r.re ≤ -(4 / 5) := by
    simp only [r, shift, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.conj_re,
      Complex.div_ofNat_re, Complex.ofReal_re]
    have hz' := near_re hL hv hz
    have hw' := near_re hL hv hw
    constructor <;> linarith
  have hl := level_large hL
  have hrn : ‖r‖ + 2 ≤ 4 * exp L := by
    have hr' : r = 1 + (eta L : ℂ) - z - conj w := by
      simp [r, shift, map_ofNat]
      ring
    rw [hr']
    have hh := norm_add_le (1 : ℂ) (eta L : ℂ)
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos heta.1] at hh
    have ht := norm_sub_le (1 + (eta L : ℂ) - z) (conj w)
    rw [RCLike.norm_conj] at ht
    linarith [norm_sub_le (1 + (eta L : ℂ)) z, near_norm hL hv hz, near_norm hL hv hw]
  let f (n : ℕ) := (n : ℂ) ^ r
  let S (c : ℝ) := kernelError (Ioc 0 ⌊exp (c * L)⌋₊) f (primitive (c * L) r) k -
    (k : ℂ) ^ r * riemannZeta (-r)
  have bound (c : ℝ) (hc : 3 ≤ c) : ‖S c‖ ≤ 6 * exp (-(2 * L)) := by
    have hcl : 3 * L ≤ c * L := mul_le_mul_of_nonneg_right hc hL0.le
    refine (multiples_error (A := c * L) hL hr.1 (by linarith [hr.2]) hrn hk
      (hk'.trans (exp_le_exp.mpr (by linarith)))).trans ?_
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 3 * L),
      mul_le_mul_of_nonpos_right hcl (by linarith [hr.2] : r.re ≤ 0)]
  have he : kernelError (band L) (gramTerm L z w) (mainKernel L z w) k = S 8 - S 3 := by
    have hxy : X L ≤ Y L := Nat.floor_mono (exp_le_exp.mpr (by linarith))
    have hf : (∑ n ∈ band L with k ∣ n, gramTerm L z w n) = ∑ n ∈ band L with k ∣ n, f n := by
      exact Finset.sum_congr rfl fun n hn => gram_power L z w
        (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hn).1).1)
    have hs : (∑ n ∈ Ioc 0 (X L) with k ∣ n, f n) + (∑ n ∈ band L with k ∣ n, f n) =
        ∑ n ∈ Ioc 0 (Y L) with k ∣ n, f n := by
      simp only [Finset.sum_filter]
      exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hxy
    unfold X Y at hs
    unfold S kernelError mainKernel
    rw [hf, ← hs, show primitive (8 * L) r = _ from gram_primitive L 8 z w,
      show primitive (3 * L) r = _ from gram_primitive L 3 z w]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (bound 8 (by norm_num)) (bound 3 le_rfl)).trans ?_)
  rw [le_div_iff₀ (exp_pos L), add_mul, mul_assoc, ← exp_add, show -(2 * L) + L = -L by ring,
    exp_neg]
  field_simp
  linarith

private lemma gram_error {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    {z w : ℂ} (hz : near L v z) (hw : near L v w) :
    ‖gram L z w - shortResidue L * mainKernel L z w‖ ≤ 1 / 100 := by
  refine (sieve_error_le (Ioc 0 (W L)) (Ioc 0 (W L)) (band L)
    (coeff 0 (W L)) (coeff 0 (W L)) (gramTerm L z w) (mainKernel L z w)
    (1 / 100 / exp L) (fun d hd e he => gram_truncation hL hv hz hw
      (Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1) (by
        simpa only [add_halves] using lcm_bound (A := L / 2) (B := L / 2) hd he))).trans ?_
  have hb := (coeff_bounds hL).2
  calc
    _ ≤ exp (L / 2) * exp (L / 2) * (1 / 100 / exp L) := by gcongr
    _ = _ := by rw [← exp_add, add_halves]; field_simp

private lemma form_rank_one (s : Finset ℂ) (f : ℂ → ℂ) :
    form s (fun z w => f z * conj (f w)) = ‖∑ z ∈ s, (zetaOrder z : ℂ) * f z‖ ^ 2 := by
  let t := ∑ z ∈ s, (zetaOrder z : ℂ) * f z
  have h : ‖t‖ ^ 2 = (t * conj t).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h]
  unfold form t
  rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, mul_assoc, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]

private lemma gram_form (L : ℝ) (s : Finset ℂ) :
    (∑ n ∈ band L, scale L n * short L n ^ 2 * ‖sample s n‖ ^ 2) = form s (gram L) := by
  have hr (n : ℕ) : ‖sample s n‖ ^ 2 =
      form s (fun z w => (n : ℂ) ^ (-z) * conj ((n : ℂ) ^ (-w))) :=
    (form_rank_one s (fun z => (n : ℂ) ^ (-z))).symm
  simp only [hr, form, gram, gramTerm, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [mul_assoc, Complex.re_ofReal_mul]
  ring

open MeasureTheory

private lemma cauchy_positive (s : Finset ℂ) (p u : ℂ → ℂ) (hp : ∀ z ∈ s, 0 < (p z).re) :
    0 ≤ form s (cauchy p u) := by
  let F (z w : ℂ) (t : ℝ) := u z * conj (u w) * Complex.exp ((p z + conj (p w)) * t)
  have hpos (z : ℂ) (hz : z ∈ s) (w : ℂ) (hw : w ∈ s) : 0 < (p z + conj (p w)).re := by
    simpa only [Complex.add_re, Complex.conj_re] using add_pos (hp z hz) (hp w hw)
  have hi (z : ℂ) (hz : z ∈ s) (w : ℂ) (hw : w ∈ s) : IntegrableOn (F z w) (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (hpos z hz w hw) 0).const_mul _
  have he (z : ℂ) (hz : z ∈ s) (w : ℂ) (hw : w ∈ s) :
      (∫ t in Set.Iic (0 : ℝ), (F z w t).re) = (cauchy p u z w).re := by
    change (∫ t in Set.Iic (0 : ℝ), RCLike.re (F z w t)) = _
    rw [integral_re (hi z hz w hw), RCLike.re_to_complex]
    unfold F cauchy
    rw [integral_const_mul, integral_exp_mul_complex_Iic (hpos z hz w hw)]
    simp [div_eq_mul_inv]
  have hri (z : ℂ) (hz : z ∈ s) (w : ℂ) (hw : w ∈ s) :
      IntegrableOn (fun t : ℝ => zetaOrder w * (F z w t).re) (Set.Iic 0) :=
    (hi z hz w hw).re.const_mul _
  have heq : form s (cauchy p u) = ∫ t in Set.Iic (0 : ℝ), form s (fun z w => F z w t) := by
    unfold form
    rw [integral_finsetSum s (fun z hz => (integrable_finsetSum s (hri z hz)).const_mul _)]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [integral_const_mul, integral_finsetSum s (hri z hz)]
    refine congrArg (zetaOrder z * ·) (Finset.sum_congr rfl fun w hw => ?_)
    rw [integral_const_mul, he z hz w hw]
  rw [heq]
  apply integral_nonneg
  intro t
  let f (z : ℂ) := u z * Complex.exp (p z * t)
  have hF : (fun z w => F z w t) = fun z w => f z * conj (f w) := by
    funext z w
    unfold F f
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, add_mul,
      Complex.exp_add, mul_mul_mul_comm]
  change 0 ≤ form s (fun z w => F z w t)
  rw [hF, form_rank_one]
  exact sq_nonneg _

private lemma riemannZeta_local_zero_bound_sieve {q L t : ℝ} (hq : 1 / 6 ≤ q)
    (hq' : q / L ≤ 1 / 10) (ht : |t| ≤ Real.exp L) (hL : 17 ≤ L)
    (S : Finset ℂ) (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re) :
    ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) *
      (1 / (1 + ((q / L : ℝ) : ℂ) + t * Complex.I - z)).re ≤ 7 * L := by
  exact riemannZeta_local_zero_bound hq hq' ht hL S hS

private lemma shift_re_pos {L v : ℝ} (hL : 17 ≤ L) {z : ℂ} (hz : near L v z) :
    0 < (shift L z).re := by
  have h1 : z.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz.1
  have he : 0 < eta L := by
    have : 0 < L := by linarith
    unfold eta
    positivity
  simp only [shift, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
    Complex.ofReal_re]
  linarith

private lemma poisson_bound {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    (s : Finset ℂ) (hs : ∀ z ∈ s, near L v z) {z : ℂ} (hz : z ∈ s) :
    ∑ w ∈ s, zetaOrder w * ((shift L z + conj (shift L w))⁻¹).re ≤ 7 * L := by
  have hs' (w : ℂ) (hw : w ∈ s) : riemannZeta w = 0 ∧ 0 < w.re :=
    ⟨(hs w hw).1, by linarith [(near_re hL hv (hs w hw)).1]⟩
  let q := 1 / 6 + L * (1 - z.re)
  have hL0 : 0 < L := by linarith
  have hq : 1 / 6 ≤ q := le_add_of_nonneg_right
    (mul_nonneg hL0.le (sub_nonneg.mpr (near_re hL hv (hs z hz)).2.le))
  have hq' : q / L ≤ 1 / 10 := by
    rw [div_le_iff₀ hL0]
    unfold q
    linarith only [hL, (hs z hz).2.2, hv]
  refine le_trans (le_of_eq ?_) (riemannZeta_local_zero_bound_sieve hq hq' (hs z hz).2.1 hL s hs')
  refine Finset.sum_congr rfl fun w _ => ?_
  have hqL : q / L = eta L + 1 - z.re := by unfold q eta; field_simp; ring
  have h : shift L z + conj (shift L w) =
      conj (1 + ((q / L : ℝ) : ℂ) + z.im * Complex.I - w) := by
    rw [hqL]
    apply Complex.ext <;> simp [shift, map_ofNat]
    ring
  rw [h, ← map_inv₀, Complex.conj_re, one_div]
  rfl

private lemma end_norm {L v : ℝ} (hL : 17 ≤ L) {z w : ℂ} (hz : near L v z) (hw : near L v w) :
    ‖atEnd L 8 z * conj (atEnd L 8 w)‖ ≤ 107 / 28 * exp (16 * v) := by
  have hE : exp (4 / 3) ≤ 107 / 28 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num)
    rw [← exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (4 / 3) = ↑(4 : ℕ) * 1 by norm_num,
      exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4).trans (by norm_num)
  rw [norm_mul, RCLike.norm_conj]
  unfold atEnd
  rw [Complex.norm_exp, Complex.norm_exp, ← exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hE (exp_pos (16 * v)).le)
  rw [← exp_add, exp_le_exp]
  simp only [shift, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.one_re,
    Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hη : eta L * L = 1 / 6 := by
    have : 0 < L := by linarith
    unfold eta
    field_simp
  linarith only [hη, hz.2.2, hw.2.2]

private lemma cauchy_pair (p u : ℂ → ℂ) (z w : ℂ) :
    (cauchy p u z w).re + (cauchy (fun j => conj (p j)) u z w).re =
      2 * (u z * conj (u w)).re * ((p z + conj (p w))⁻¹).re := by
  have he : conj (p z) + conj (conj (p w)) = conj (p z + conj (p w)) := (map_add _ _ _).symm
  unfold cauchy
  rw [he, div_eq_mul_inv, div_eq_mul_inv, ← map_inv₀]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma reflected_form {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    (s : Finset ℂ) (hs : ∀ z ∈ s, near L v z) :
    form s (mainKernel L) ≤ 107 / 2 * L * exp (16 * v) * ∑ z ∈ s, zetaOrder z := by
  let p := shift L
  let u := atEnd L 8
  let q := fun z => conj (p z)
  have hp (z : ℂ) (hz : z ∈ s) : 0 < (p z).re := shift_re_pos hL (hs z hz)
  have hq (z : ℂ) (hz : z ∈ s) : 0 < (q z).re := by simpa [q] using hp z hz
  have hform : form s (mainKernel L) = form s (cauchy p u) - form s (cauchy p (atEnd L 3)) := by
    simp only [form, mainKernel, p, u, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
  rw [hform]
  refine le_trans (sub_le_self _ (cauchy_positive s p _ hp)) ?_
  refine le_trans (le_add_of_nonneg_right (cauchy_positive s q u hq)) ?_
  unfold form
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [← mul_add, mul_comm _ (zetaOrder z)]
  apply mul_le_mul_of_nonneg_left _ (zetaOrder_nonneg _)
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ 2 * (107 / 28 * exp (16 * v)) *
        ∑ w ∈ s, zetaOrder w * ((p z + conj (p w))⁻¹).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      rw [← mul_add, cauchy_pair p u z w, mul_left_comm _ (zetaOrder w)]
      have hpos : 0 ≤ ((p z + conj (p w))⁻¹).re := by
        rw [Complex.inv_re, Complex.add_re, Complex.conj_re]
        exact div_nonneg (add_pos (hp z hz) (hp w hw)).le (Complex.normSq_nonneg _)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans
          (end_norm hL (hs z hz) (hs w hw))) (by norm_num : (0 : ℝ) ≤ 2)) hpos) (zetaOrder_nonneg _)
    _ ≤ 2 * (107 / 28 * exp (16 * v)) * (7 * L) :=
      mul_le_mul_of_nonneg_left (poisson_bound hL hv s hs hz) (by positivity)
    _ = _ := by ring

private lemma sample_bound {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    (s : Finset ℂ) (hs : ∀ z ∈ s, near L v z) :
    (∑ n ∈ band L, scale L n * short L n ^ 2 * ‖sample s n‖ ^ 2) ≤
      107 * exp (16 * v) * (∑ z ∈ s, zetaOrder z) + (∑ z ∈ s, zetaOrder z) ^ 2 / 100 := by
  let M := ∑ z ∈ s, zetaOrder z
  have hM : 0 ≤ M := Finset.sum_nonneg fun z _ => zetaOrder_nonneg z
  have h : 0 < L := by linarith
  rw [gram_form]
  calc
    _ ≤ shortResidue L * form s (mainKernel L) + M ^ 2 / 100 := by
      unfold form M
      rw [sq, Finset.sum_mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w hw => ?_
      have he := (Complex.re_le_norm _).trans (gram_error hL hv (hs z hz) (hs w hw))
      rw [Complex.sub_re, Complex.re_ofReal_mul] at he
      linarith only
        [mul_le_mul_of_nonneg_left he (mul_nonneg (zetaOrder_nonneg z) (zetaOrder_nonneg w))]
    _ ≤ 2 / L * (107 / 2 * L * exp (16 * v) * M) + M ^ 2 / 100 := by
      have hr := short_residue_bounds hL
      exact add_le_add_left ((mul_le_mul_of_nonneg_left (reflected_form hL hv s hs) hr.1).trans
        (mul_le_mul_of_nonneg_right hr.2 (by positivity))) _
    _ = _ := by change _ = 107 * exp (16 * v) * M + M ^ 2 / 100; field_simp

/-- For $L ≥ 17$ and $v < 0.09L$, every finite set of zeta zeros $z$ satisfying
$|\Im z| ≤ e^L$ and $L(1-\Re z)<v$ has total multiplicity at most $1100e^{16v}$.

This explicit bound for the Riemann zeta function is formalized here. The source below states the
general log-free zero-density estimate for Dirichlet $L$-functions, with effective implied
constants.

Source: [T. Tao, *254A, Notes 7: Linnik's theorem on primes in arithmetic progressions*
(Theorem 7, log-free grand density estimate)][tao2015linnik]. -/
public theorem zero_density_sieve {L v : ℝ} (hL : 17 ≤ L) (hv : v < 9 / 100 * L)
    (s : Finset ℂ) (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ |z.im| ≤ exp L ∧ L * (1 - z.re) < v) :
    ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) ≤ 1100 * exp (16 * v) := by
  let M := ∑ z ∈ s, zetaOrder z
  have hM : 0 ≤ M := Finset.sum_nonneg fun z _ => zetaOrder_nonneg z
  change M ≤ _
  rcases hM.eq_or_lt with he | hpos
  · rw [← he]; positivity
  have hdet :
      47 / 50 * M ≤ -(∑ z ∈ s, zetaOrder z * (detector (band L) (long L) (short L) z).re) := by
    unfold M
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun z hz => ?_
    linarith only [mul_le_mul_of_nonneg_left (detects_zero hL hv (hs z hz)) (zetaOrder_nonneg z)]
  have hh (n : ℕ) (hn : n ∈ band L) : 0 < scale L n := by
    have hn' := Nat.zero_lt_of_lt (mem_Ioc.mp hn).1
    unfold scale
    positivity
  have hsq := pow_le_pow_left₀ (by positivity) hdet 2
  rw [neg_sq] at hsq
  have hd := hsq.trans (dual_mean_square (band L) s (long L) (short L) (scale L) hh)
  have h := hd.trans (mul_le_mul (long_energy hL) (sample_bound hL hv s hs)
    (Finset.sum_nonneg fun n hn => mul_nonneg (mul_nonneg (hh n hn).le (sq_nonneg _))
      (sq_nonneg _)) (by norm_num))
  apply le_of_mul_le_mul_left _ hpos
  change (47 / 50 * M) ^ 2 ≤ 8 * (107 * exp (16 * v) * M + M ^ 2 / 100) at h
  nlinarith only [h, sq_nonneg M]

end MetaMathlibExt
