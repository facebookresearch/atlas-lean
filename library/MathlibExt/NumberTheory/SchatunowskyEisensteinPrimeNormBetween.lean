/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.CentralBinomLog
import MathlibExt.NumberTheory.DistinctEisensteinPrimes
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Theta

/-!
# Bertrand's postulate for Eisenstein integers

We follow the strategy of `SchatunowskyImaginaryQuadraticGaussianIntExistsPrimeNormBetween`:
find a split rational prime in the interval, except at small norms. The character argument
adapts the one in `DistinctEisensteinPrimesExistsPrimeModEqFiveBetween` with the opposite sign.
We use the full factorials, leaving the prime 3 among the small primes. For `N = 6m`, summing
the weight against the von Mangoldt function gives the log of the ratio of central binomial
coefficients at `3m` and `m`, plus a twisted sum of logarithms. The twist uses the character
from `DistinctEisensteinPrimes` to cancel the inert primes in `(N/2, N]`. Without split primes
there, the main term `N * log 4 / 3` would be bounded by `2 * θ(N/7)` up to lower-order terms.

As in `SchatunowskyImaginaryQuadraticEisensteinQuadPrimeNormPowLtQuadPrimorialNorm`, the inertia
degree gives the norm of a prime ideal; principality then gives the required element.
-/

open NumberField

namespace MetaMathlibExt

section Interval

open Finset ArithmeticFunction MathlibExt.NumberTheory.CharModThree

-- Alternating the logarithms at residues 1 and 2 leaves a loss of at most one logarithm.
private lemma chi_log_lower (n : ℕ) :
    (if n % 3 = 1 then 0 else -Real.log n) ≤ ∑ i ∈ Ioc 0 n, chi i * Real.log i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    refine le_trans ?_ (add_le_add_left ih _)
    have hmono : Real.log n ≤ Real.log (n + 1 : ℕ) := by
      rcases n with _ | n
      · simp
      · exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ _)
    unfold chi
    split_ifs <;> first | omega | (simp only [neg_mul, one_mul, zero_mul]; linarith)

private lemma twist_lower (N : ℕ) :
    -Real.log N ≤ ∑ d ∈ Ioc 0 N, Λ d * (chi d * (if N / d % 3 = 1 then 1 else 0)) := by
  let c : ArithmeticFunction ℝ := ⟨chi, by norm_num [chi]⟩
  let f : ArithmeticFunction ℝ := ⟨fun d => Λ d * chi d, by simp⟩
  have hterm (i : ℕ) : (f * c) i = chi i * Real.log i := by
    rw [ArithmeticFunction.mul_apply, ← vonMangoldt_sum,
      ← Nat.sum_divisorsAntidiagonal (fun d _ => Λ d), mul_sum]
    refine sum_congr rfl fun ⟨d, j⟩ hd => ?_
    change Λ d * chi d * chi j = chi i * Λ d
    rw [mul_assoc, ← chi_mul, (Nat.mem_divisorsAntidiagonal.mp hd).1, mul_comm]
  have h := sum_Ioc_mul_eq_sum_sum f c N
  change _ = ∑ d ∈ Ioc 0 N, Λ d * chi d * ∑ i ∈ Ioc 0 (N / d), chi i at h
  simp_rw [hterm, sum_chi, mul_assoc] at h
  rw [← h]
  refine le_trans ?_ (chi_log_lower N)
  split <;> simp [Real.log_natCast_nonneg]

-- A factorial at scale 1/k, with the sum extended by zero to a common endpoint.
private lemma log_factorial_scaled (N k : ℕ) :
    Real.log (N / k).factorial = ∑ d ∈ Ioc 0 N, Λ d * (N / d / k : ℕ) := by
  have h := sum_Ioc_mul_zeta_eq_sum Λ (N / k)
  simp only [vonMangoldt_mul_zeta, log_apply, Real.sum_log_eq_log_factorial] at h
  rw [h]
  have hdiv (d : ℕ) : N / d / k = N / k / d := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d, ← Nat.div_div_eq_div_mul]
  simp_rw [hdiv]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N k)) fun d hd hnot => ?_
  have hlt : N / k < d := lt_of_not_ge fun hle => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, hle⟩)
  simp [Nat.div_eq_of_lt hlt]

/-- The difference of the two binomial weights plus the character twist, at quotient `q`. -/
private noncomputable def splitWeight (q d : ℕ) : ℝ :=
  (q : ℝ) - 2 * (q / 2 : ℕ) - (q / 3 : ℕ) + 2 * (q / 6 : ℕ) +
    chi d * (if q % 3 = 1 then 1 else 0)

private lemma splitWeight_lower (m : ℕ) (hm : 4 ≤ 3 * m) :
    2 * m * Real.log 4 - 2 * Real.log (6 * m : ℕ) ≤
      ∑ d ∈ Ioc 0 (6 * m), Λ d * splitWeight (6 * m / d) d := by
  have hf := log_factorial_scaled (6 * m) 1
  simp only [Nat.div_one] at hf
  simp only [splitWeight, mul_add, mul_sub, mul_left_comm (Λ _) (2 : ℝ),
    sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hf, ← log_factorial_scaled]
  rw [show 6 * m / 2 = 3 * m by omega, show 6 * m / 3 = 2 * m by omega,
    show 6 * m / 6 = m by omega]
  have hlo := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ (3 * m))
    (show (4 : ℝ) ^ (3 * m) ≤ (3 * m : ℕ) * ((3 * m).centralBinom : ℝ) by
      exact_mod_cast (Nat.four_pow_lt_mul_centralBinom (3 * m) hm).le)
  have hhi := Real.log_le_log (show (0 : ℝ) < m.centralBinom by
    exact_mod_cast Nat.centralBinom_pos m) (show (m.centralBinom : ℝ) ≤ (4 : ℝ) ^ m by
      exact_mod_cast Nat.centralBinom_le_four_pow m)
  have hlog := Real.log_le_log (show (0 : ℝ) < (3 * m : ℕ) by
    exact_mod_cast (show 0 < 3 * m by omega))
    (show ((3 * m : ℕ) : ℝ) ≤ (6 * m : ℕ) by exact_mod_cast (show 3 * m ≤ 6 * m by omega))
  rw [Real.log_pow, Real.log_mul (by exact_mod_cast (show 3 * m ≠ 0 by omega))
    (by exact_mod_cast (Nat.centralBinom_pos _).ne'), log_centralBinom,
    show 2 * (3 * m) = 6 * m by omega] at hlo
  rw [Real.log_pow, log_centralBinom] at hhi
  have ht := twist_lower (6 * m)
  push_cast at hlo hhi hlog ht ⊢
  linarith only [hlo, hhi, hlog, ht]

-- The untwisted part is 1 at residue 1 and -1 at residue 4 modulo 6.
private lemma splitWeight_bound (q d : ℕ) :
    splitWeight q d ≤ 2 ∧ (0 < splitWeight q d → q % 6 = 1 ∧ d % 3 ≠ 2) := by
  have h : (q : ℝ) - 2 * (q / 2 : ℕ) - (q / 3 : ℕ) + 2 * (q / 6 : ℕ) =
      if q % 6 = 1 then 1 else if q % 6 = 4 then -1 else 0 := by
    have hz : (q : ℤ) - 2 * (q / 2 : ℕ) - (q / 3 : ℕ) + 2 * (q / 6 : ℕ) =
        if q % 6 = 1 then 1 else if q % 6 = 4 then -1 else 0 := by
      split_ifs <;> omega
    have hc := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at hc
    exact hc
  rw [splitWeight, h]
  unfold chi
  split_ifs <;> first | omega | norm_num
  all_goals omega

-- A prime with positive weight and quotient below 7 must lie in the desired interval,
-- apart from the single possible split prime in the rounding strip (3m, x].
private lemma splitWeight_upper {m x : ℕ} (hm : 4 ≤ 3 * m) (hlo : 3 * m ≤ x)
    (hhi : x ≤ 3 * m + 2)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ x < p ∧ p ≤ 2 * x) :
    ∑ d ∈ Ioc 0 (6 * m), Λ d * splitWeight (6 * m / d) d ≤
      2 * (Chebyshev.theta (6 * m / 7 : ℕ) +
        (Chebyshev.psi (6 * m : ℕ) - Chebyshev.theta (6 * m : ℕ)) + Real.log (6 * m : ℕ)) := by
  have hsmall (d : ℕ) (hd : d ∈ Ioc 0 (6 * m)) (hp : d.Prime)
      (hw : 0 < splitWeight (6 * m / d) d) : d ≤ 6 * m / 7 ∨ d = 3 * m + 1 := by
    refine or_iff_not_imp_left.mpr fun hlarge => ?_
    obtain ⟨hq, hr⟩ := (splitWeight_bound _ _).2 hw
    have hlt : 6 * m / d < 7 := by
      rw [Nat.div_lt_iff_lt_mul (mem_Ioc.mp hd).1, Nat.mul_comm 7 d]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).mp (lt_of_not_ge hlarge)
    have hquot (q : ℕ) (hl : q < 7) (hr : q % 6 = 1) : q < 2 := by omega
    have hlow := (Nat.div_lt_iff_lt_mul (mem_Ioc.mp hd).1).mp (hquot _ hlt hq)
    have hr' : d % 3 = 1 := by
      have h3 : ¬ 3 ∣ d := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
        omega
      omega
    have hle : d ≤ x := le_of_not_gt fun hx =>
      hno ⟨d, hp, hr', hx, (mem_Ioc.mp hd).2.trans (by omega)⟩
    omega
  have hθ : Chebyshev.theta (6 * m / 7 : ℕ) =
      ∑ d ∈ Ioc 0 (6 * m), if d.Prime ∧ d ≤ 6 * m / 7 then Λ d else 0 := by
    rw [Chebyshev.theta, Nat.floor_natCast, ← sum_filter]
    refine sum_congr ?_ fun d hd => (vonMangoldt_apply_prime (mem_filter.mp hd).2.1).symm
    ext d
    simp only [mem_filter, mem_Ioc]
    grind
  have hedge : Λ (3 * m + 1) ≤ Real.log (6 * m : ℕ) :=
    vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
      (by exact_mod_cast (show 3 * m + 1 ≤ 6 * m by omega)))
  have hs : Λ (3 * m + 1) = ∑ d ∈ Ioc 0 (6 * m), if d = 3 * m + 1 then Λ d else 0 := by
    rw [sum_ite_eq', ite_eq_left (mem_Ioc.mpr ⟨by omega, by omega⟩)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right hedge _) (by norm_num))
  rw [hθ, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter _ (fun d => Λ d),
    hs, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  by_cases hw : 0 < splitWeight (6 * m / d) d
  · have hb := mul_le_mul_of_nonneg_left (splitWeight_bound (6 * m / d) d).1 hΛ
    by_cases hp : d.Prime
    · rcases hsmall d hd hp hw with h | h
      · rw [ite_eq_left (And.intro hp h)]
        split_ifs <;> linarith only [hb, hΛ]
      · rw [ite_eq_left h]
        split_ifs <;> linarith only [hb, hΛ]
    · rw [ite_eq_left hp]
      split_ifs <;> linarith only [hb, hΛ]
  · exact (mul_nonpos_of_nonneg_of_nonpos hΛ (le_of_not_gt hw)).trans (by positivity)

open MathlibExt.NumberTheory.BreuschWanted.Internal in
private lemma split_prime_interval (x : ℕ) (hx : 4 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 1 ∧ x < p ∧ p ≤ 2 * x := by
  by_contra hno
  -- Without a suitable prime, every member of this chain would be at most x.
  have hx' : 8891479 ≤ x := by
    let ps := [7, 13, 19, 37, 73, 139, 277, 547, 1093, 2179, 4357, 8713, 17419,
      34819, 69499, 138967, 277903, 555739, 1111447, 2222893, 4445767, 8891479]
    have hc : (4 :: ps).IsChain (fun a p => p.Prime ∧ p % 3 = 1 ∧ p ≤ 2 * a) := by
      norm_num [ps, List.isChain_cons_cons]
    refine hc.cons_induction (· ≤ x) ps ?_ hx 8891479 (by unfold ps; decide)
    rintro a p ⟨hp, hr, hle⟩ ha
    exact le_of_not_gt fun h => hno ⟨p, hp, hr, h, by omega⟩
  let m := x / 3
  have hm : 4 ≤ 3 * m := by dsimp [m]; omega
  have hb := (splitWeight_lower m hm).trans
    (splitWeight_upper hm (by dsimp [m]; omega) (by dsimp [m]; omega) hno)
  have hN : (10 ^ 7 : ℝ) ≤ (6 * m : ℕ) := by
    exact_mod_cast (show 10 ^ 7 ≤ 6 * m by dsimp [m]; omega)
  have h1 : (1 : ℝ) ≤ (6 * m : ℕ) := by linarith
  have hlog := log_le_sqrt06 (6 * m : ℕ) hN
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (6 * m))
  have hmul := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (6 * m : ℕ))
  have hlog' := le_mul_of_one_le_left (Real.log_natCast_nonneg (6 * m)) (Real.one_le_sqrt.mpr h1)
  have hpow := Chebyshev.psi_sub_theta_le h1
  have hθ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (6 * m / 7))
  have hdiv := mul_le_mul_of_nonneg_left
    (show ((6 * m / 7 : ℕ) : ℝ) * 7 ≤ (6 * m : ℕ) by exact_mod_cast Nat.div_mul_le_self _ _)
    (show 0 ≤ Real.log 4 by positivity)
  have h4 : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log2_gt]
  have hmain := mul_le_mul_of_nonneg_left h4.le (Nat.cast_nonneg (α := ℝ) m)
  push_cast at hb hN hsq hmul hlog' hpow hdiv
  linarith only [hb, hN, hsq, hmul, hlog', hpow, hθ, hdiv, hmain]

end Interval

section Norms

open Ideal IsCyclotomicExtension.Rat Finset

variable {K : Type*} [fld : Field K] [nf : NumberField K] [hK : IsCyclotomicExtension {3} ℚ K]

-- The two embeddings are conjugate, so taking the absolute norm does not change the sign.
private lemma norm_of_integer (z : 𝓞 K) :
    Algebra.norm ℚ (z : K) = (absNorm (span {z}) : ℚ) := by
  classical
  have hcomplex : IsTotallyComplex K := isTotallyComplex K (n := 3) (by decide)
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hne : φ ≠ ComplexEmbedding.conjugate φ := fun he =>
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.mpr he.symm)
  have hall : ({φ, ComplexEmbedding.conjugate φ} : Finset (K →+* ℂ)) = univ := by
    apply eq_univ_of_card
    rw [card_pair hne, Embeddings.card, finrank 3 K]
    decide
  have hn := Algebra.norm_eq_prod_embeddings ℚ ℂ (z : K)
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f (z : K))
    (fun σ => σ (z : K)) (fun _ => rfl), ← hall, prod_pair hne,
    ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj, eq_ratCast] at hn
  have hr := congrArg Complex.re hn
  rw [Complex.ratCast_re, Complex.ofReal_re] at hr
  have hpos : 0 ≤ Algebra.norm ℚ (z : K) := by
    rw [← Rat.cast_nonneg (K := ℝ), hr]
    exact Complex.normSq_nonneg _
  rw [absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int,
    abs_of_nonneg hpos]

private lemma prime_of_order (p : ℕ) (hp : p.Prime) (hne : p ≠ 3) :
    ∃ ρ : 𝓞 K, Prime ρ ∧ absNorm (span {ρ}) = p ^ orderOf (p : ZMod 3) := by
  have hpid : IsPrincipalIdealRing (𝓞 K) := three_pid K
  have hfact : Fact p.Prime := ⟨hp⟩
  have hpi := Nat.prime_iff_prime_int.mp hp
  have hmax : (span {(p : ℤ)}).IsMaximal :=
    ((span_singleton_prime hpi.ne_zero).mpr hpi).isMaximal
      (span_singleton_eq_bot.not.mpr hpi.ne_zero)
  obtain ⟨P, hP, hlie⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (span {(p : ℤ)})
  have hprime : P.IsPrime := hP.isPrime
  have hnorm : absNorm P = p ^ orderOf (p : ZMod 3) := by
    rw [← pow_inertiaDeg p P, inertiaDeg_eq_of_not_dvd p K P (m := 3)
      (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hne)]
  have hbot : P ≠ ⊥ := absNorm_eq_zero_iff.not.mp (hnorm ▸ pow_ne_zero _ hp.ne_zero)
  exact ⟨_, Submodule.IsPrincipal.prime_generator_of_isPrime P hbot,
    by rw [Ideal.span_singleton_generator, hnorm]⟩

end Norms

/-- **Bertrand's postulate for Eisenstein integers.** Let $\mathcal{O}$ be the ring of integers of
the cyclotomic field $\mathbb{Q}(\zeta_3)$, and let $N$ be the field norm from $\mathbb{Q}(\zeta_3)$
to $\mathbb{Q}$. For every prime element $\pi$ of $\mathcal{O}$ there is a prime element $\rho$ of
$\mathcal{O}$ with $N(\pi) < N(\rho) \le 2N(\pi)$.

Source: Hirofumi Nakai, Ken Sasaki and Konoka Yoshida, *Schatunowsky-type Theorems for Imaginary
Quadratic Integer Rings of Class Number One*, INTEGERS 26 (2026), Article A110, Lemma 3
(`integers-2026-A110-lem-3`). -/
public theorem eisenstein_exists_prime_norm_between
    {π : 𝓞 (CyclotomicField 3 ℚ)} (hπ : Prime π) :
    ∃ ρ : 𝓞 (CyclotomicField 3 ℚ), Prime ρ ∧
      Algebra.norm ℚ (π : CyclotomicField 3 ℚ) < Algebra.norm ℚ (ρ : CyclotomicField 3 ℚ) ∧
      Algebra.norm ℚ (ρ : CyclotomicField 3 ℚ) ≤ 2 * Algebra.norm ℚ (π : CyclotomicField 3 ℚ) := by
  have hcycl : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
    convert CyclotomicField.isCyclotomicExtension 3 ℚ using 1
    exact Subsingleton.elim _ _
  let x := Ideal.absNorm (Ideal.span {π})
  have h₀ : x ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hπ.ne_zero)
  have h₁ : x ≠ 1 :=
    Ideal.absNorm_eq_one_iff.not.mpr (Ideal.span_singleton_eq_top.not.mpr hπ.not_isUnit)
  obtain ⟨p, hp, hne, hlo, hhi⟩ : ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧
      x < p ^ orderOf (p : ZMod 3) ∧ p ^ orderOf (p : ZMod 3) ≤ 2 * x := by
    by_cases hx : 4 ≤ x
    · obtain ⟨p, hp, hr, hlo, hhi⟩ := split_prime_interval x hx
      refine ⟨p, hp, by omega, ?_⟩
      have he : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod p 3, hr, Nat.cast_one]
      simpa [he] using And.intro hlo hhi
    · refine ⟨2, Nat.prime_two, by decide, ?_⟩
      have he : orderOf ((2 : ℕ) : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
      rw [he]
      omega
  obtain ⟨ρ, hρ, hn⟩ := prime_of_order (K := CyclotomicField 3 ℚ) p hp hne
  refine ⟨ρ, hρ, ?_⟩
  rw [norm_of_integer π, norm_of_integer ρ, hn]
  exact_mod_cast And.intro hlo hhi

end MetaMathlibExt
