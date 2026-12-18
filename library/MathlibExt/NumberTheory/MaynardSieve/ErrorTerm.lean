/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import MathlibExt.NumberTheory.MaynardSieve.ShiftDiscrepancy
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.PrimeCounting
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The level-of-distribution error term in Maynard's Lemma 5.2

Under the Elliott–Halberstam estimate at a level $\theta' > \vartheta$, the sum over squarefree
moduli $q \le N^{\vartheta}$ of $\tau(q)^c$ times the absolute shifted discrepancy `shiftDisc` in
a residue class coprime to $q$ is $O(N / (\log N)^A)$ for every $A > 0$, uniformly in the choice
of the residue classes.

This follows the treatment of the error terms in Maynard's proof of his Lemma 5.2 (displays
(5.19) and (5.20): Cauchy–Schwarz, the trivial bound and the level of distribution). There the
error term is $E(N, q)$ of display (5.16), with the prime indicator over the unshifted interval,
weighted by $\tau_{3k}(q)$, under the level of distribution (1.3). The signed, shifted von
Mangoldt discrepancy and the weight $\tau(q)^c$ are derived here, and the hypothesis is the dyadic
Elliott–Halberstam estimate of Polymath8b.

## References

* [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2, (5.16), (5.19),
  (5.20))][maynard2015smallgaps]
* [D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
  primes* (Claim 2.2)][polymath2014variants]
-/

/-!
## A divisor moment over squarefree moduli

A polylogarithmic bound for $\sum_{q \le Q} \mu(q)^2 \tau(q)^c / \varphi(q)$, from the Euler
product over the primes up to $Q$ and Chebyshev's bound for the reciprocals of the primes.

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2,
(5.20))][maynard2015smallgaps], which uses such a sum with $\tau_{3k}(r)^2$; this bound is derived
here. -/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

private theorem factorization_eq_one {q p : ℕ} (hq : Squarefree q) (hp : p ∈ q.primeFactors) :
    q.factorization p = 1 := by
  have h1 := hq.natFactorization_le_one p
  rw [← Nat.support_factorization] at hp
  have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  omega

private theorem card_divisors_pow_div_totient_eq {q : ℕ} (hq : Squarefree q) (c : ℕ) :
    (q.divisors.card : ℝ) ^ c / Nat.totient q =
      ∏ p ∈ q.primeFactors, (2 : ℝ) ^ c / ((p : ℝ) - 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hτ : (q.divisors.card : ℝ) = ∏ _p ∈ q.primeFactors, (2 : ℝ) := by
    rw [Nat.card_divisors hq0]
    push_cast
    exact Finset.prod_congr rfl fun p hp ↦ by rw [factorization_eq_one hq hp]; norm_num
  have hφ : (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.totient_eq_prod_factorization hq0, Finsupp.prod, Nat.support_factorization]
    push_cast
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [factorization_eq_one hq hp, Nat.cast_sub hp1]
    simp
  rw [hτ, hφ, ← Finset.prod_pow, ← Finset.prod_div_distrib]

private theorem term_nonneg {p : ℕ} (hp : p.Prime) (c : ℕ) : 0 ≤ (2 : ℝ) ^ c / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply div_nonneg (by positivity); linarith

private theorem sum_le_prod (c Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ c / Nat.totient q ≤
      ∏ p ∈ Nat.primesLE Q, (1 + (2 : ℝ) ^ c / ((p : ℝ) - 1)) := by
  rw [Finset.prod_one_add]
  have hL : ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ c / Nat.totient q =
      ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, (2 : ℝ) ^ c / ((p : ℝ) - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hq
    · have hμ : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
      rw [hμ, one_mul, card_divisors_pow_div_totient_eq hq]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  have hinj : Set.InjOn Nat.primeFactors (((Icc 1 Q).filter Squarefree : Finset ℕ) : Set ℕ) := by
    intro m hm n hn hmn
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm hn
    rw [← Nat.prod_primeFactors_of_squarefree hm.2, ← Nat.prod_primeFactors_of_squarefree hn.2,
      hmn]
  have himg : ∑ t ∈ ((Icc 1 Q).filter Squarefree).image Nat.primeFactors,
      ∏ p ∈ t, (2 : ℝ) ^ c / ((p : ℝ) - 1) =
        ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, (2 : ℝ) ^ c / ((p : ℝ) - 1) :=
    Finset.sum_image hinj
  rw [hL, ← himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hq.1.2,
      Nat.prime_of_mem_primeFactors hp⟩
  · intro t ht _
    rw [Finset.mem_powerset] at ht
    exact Finset.prod_nonneg fun p hp ↦ term_nonneg (Nat.prime_of_mem_primesLE (ht hp)) c

private theorem prod_le_exp (c Q : ℕ) :
    ∏ p ∈ Nat.primesLE Q, (1 + (2 : ℝ) ^ c / ((p : ℝ) - 1)) ≤
      Real.exp (2 ^ (c + 1) * ∑ p ∈ Nat.primesLE Q, (p : ℝ)⁻¹) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
  · have := term_nonneg (Nat.prime_of_mem_primesLE hp) c; linarith
  · refine le_trans (by rw [add_comm]; exact Real.add_one_le_exp _) (Real.exp_le_exp.mpr ?_)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    rw [pow_succ, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    have := pow_pos (two_pos (α := ℝ)) c
    nlinarith

private theorem sum_inv_primesLE_two_le : ∑ p ∈ Nat.primesLE 2, (p : ℝ)⁻¹ ≤ 1 := by
  have hsub : Nat.primesLE 2 ⊆ {2} := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    have := hp'.2.two_le
    rw [Finset.mem_singleton]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
  norm_num

private theorem sum_inv_primesLE_two_pow_two_pow (k : ℕ) :
    ∑ p ∈ Nat.primesLE (2 ^ 2 ^ k), (p : ℝ)⁻¹ ≤ 1 + 16 * k := by
  induction k with
  | zero => simpa using sum_inv_primesLE_two_le
  | succ k ih =>
    have hsub : Nat.primesLE (2 ^ 2 ^ k) ⊆ Nat.primesLE (2 ^ 2 ^ (k + 1)) :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
    rw [← Finset.sum_sdiff hsub]
    have hy : (1 : ℝ) < ((2 ^ 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_lt_two_pow (by positivity)
    have hz : (1 : ℝ) ≤ ((2 ^ 2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_two_pow
    have hblock := Nat.sum_primesLE_sdiff_inv_le_log_div hy hz
    rw [Nat.floor_natCast, Nat.floor_natCast] at hblock
    have hlog : 8 * Real.log ((2 ^ 2 ^ (k + 1) : ℕ) : ℝ) / Real.log ((2 ^ 2 ^ k : ℕ) : ℝ) = 16 := by
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      push_cast
      rw [Real.log_pow, Real.log_pow, pow_succ]
      push_cast
      field_simp
      ring
    push_cast
    linarith

private theorem sum_inv_primesLE_le {Q : ℕ} :
    ∑ p ∈ Nat.primesLE Q, (p : ℝ)⁻¹ ≤ 1 + 16 * (Nat.log 2 (Nat.log 2 Q) + 1 : ℕ) := by
  refine le_trans ?_ (sum_inv_primesLE_two_pow_two_pow _)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono ?_) fun _ _ _ ↦ by positivity
  have h1 := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) Q).le
  have h2 := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Nat.log 2 Q))
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

/-- **Polylogarithmic bound for a divisor moment over squarefree moduli.** For every natural
number $c$ there are real numbers $C \ge 0$ and $B \ge 0$ such that for every natural number
$Q \ge 2$,
$$\sum_{q=1}^{Q} \mu(q)^2 \, \frac{\tau(q)^c}{\varphi(q)} \le C (\log Q)^B,$$
where $\mu$ is the Möbius function, $\tau(q)$ is the number of positive divisors of $q$ and
$\varphi$ is Euler's totient function.

The proof bounds the sum by the Euler product $\prod_{p \le Q} (1 + 2^c/(p-1))$ and uses
Chebyshev's bound $\sum_{y < p \le y^2} 1/p \le 16$.

Source: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2,
(5.20))][maynard2015smallgaps], which bounds such a sum with $\tau_{3k}(r)^2$ in place of
$\tau(q)^c$; this bound and its proof are derived here. -/
private theorem exists_sum_moebius_sq_mul_card_divisors_pow_div_totient_le (c : ℕ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ Q : ℕ, 2 ≤ Q →
      ∑ q ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
          (q.divisors.card : ℝ) ^ c / Nat.totient q ≤ C * Real.log Q ^ B := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := 2 ^ (c + 5) / Real.log 2
  refine ⟨Real.exp (2 ^ (c + 1)) * (2 / Real.log 2) ^ t, t, by positivity, by positivity,
    fun Q hQ ↦ ?_⟩
  set k := Nat.log 2 (Nat.log 2 Q) + 1
  have hpos : 0 < Nat.log 2 Q := Nat.log_pos (by norm_num) hQ
  have hk : ((2 : ℝ) ^ k) ≤ 2 / Real.log 2 * Real.log Q := by
    have h1 : 2 ^ k ≤ 2 * Nat.log 2 Q := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hpos.ne')
    have h2 : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ Real.log Q := by
      have hp : 2 ^ Nat.log 2 Q ≤ Q := Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity : 0 < ((2 ^ Nat.log 2 Q : ℕ) : ℝ))
        (show ((2 ^ Nat.log 2 Q : ℕ) : ℝ) ≤ (Q : ℝ) by exact_mod_cast hp)
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] using hlog
    have h1' : (2 : ℝ) ^ k ≤ 2 * Nat.log 2 Q := by exact_mod_cast h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith
  have hexp : Real.exp (2 ^ (c + 5) * k) = ((2 : ℝ) ^ k) ^ t := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    simp only [t]
    field_simp
  calc _ ≤ _ := sum_le_prod c Q
    _ ≤ _ := prod_le_exp c Q
    _ ≤ Real.exp (2 ^ (c + 1) * (1 + 16 * (k : ℕ))) := by
        gcongr
        exact sum_inv_primesLE_le
    _ = Real.exp (2 ^ (c + 1)) * ((2 : ℝ) ^ k) ^ t := by
        rw [← hexp, ← Real.exp_add]
        congr 1
        rw [pow_add, pow_add]
        ring
    _ ≤ Real.exp (2 ^ (c + 1)) * (2 / Real.log 2 * Real.log Q) ^ t := by
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (Real.log_natCast_nonneg Q)]
        ring

end MathlibExt.NumberTheory.MaynardSieve

end

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter MathlibExt.NumberTheory.PrimeDistribution WantedExt.NumberTheory.Polymath8b

private theorem eventually_small_term {ϑ : ℝ} (hϑ : ϑ < 1) (h : ℕ) (A' : ℝ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ϑ * (2 * (h + 1) * (2 * Real.log N)) ≤
      N / Real.log N ^ A' := by
  have hε : (0 : ℝ) < 1 / (4 * (h + 1)) := by positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop (A' + 1) (show 0 < 1 - ϑ by linarith)).bound hε
  refine (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (p := fun x : ℝ ↦ x ^ ϑ * (2 * (h + 1) * (2 * Real.log x)) ≤ x / Real.log x ^ A') ?_
  filter_upwards [hlo, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  have hsplit : Real.log x ^ (A' + 1) = Real.log x ^ A' * Real.log x :=
    Real.rpow_add_one hl.ne' A'
  have hxx : x ^ ϑ * x ^ (1 - ϑ) = x := by
    rw [← Real.rpow_add hx0]; simp
  rw [le_div_iff₀ (by positivity)]
  have hb : 4 * (h + 1) * (Real.log x ^ A' * Real.log x) ≤ x ^ (1 - ϑ) := by
    rw [← hsplit]
    have h4 : (0 : ℝ) < 4 * (h + 1) := by positivity
    calc _ ≤ 4 * (h + 1) * (1 / (4 * (h + 1)) * x ^ (1 - ϑ)) := by gcongr
      _ = x ^ (1 - ϑ) := by field_simp
  have hϑpos : 0 ≤ x ^ ϑ := by positivity
  calc x ^ ϑ * (2 * (h + 1) * (2 * Real.log x)) * Real.log x ^ A' =
        x ^ ϑ * (4 * (h + 1) * (Real.log x ^ A' * Real.log x)) := by ring
    _ ≤ x ^ ϑ * x ^ (1 - ϑ) := by gcongr
    _ = x := hxx

private theorem moebius_sq_le_one (q : ℕ) :
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
  have := ArithmeticFunction.abs_moebius_le_one (n := q)
  have h' : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
  nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ),
    sq_abs ((ArithmeticFunction.moebius q : ℤ) : ℝ)]

private theorem weighted_term_le (N h c : ℕ) {q : ℕ} (hq0 : 0 < q) (hqN : q ≤ N) (a : ℕ) :
    (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ c) ^ 2 *
        |shiftDisc N h q a| ≤
      4 * Real.log (2 * N + 2 * h) * N * (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ (2 * c) / Nat.totient q) := by
  generalize hμ : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = μ2
  generalize hτ : (q.divisors.card : ℝ) = τ
  have hμ0 : 0 ≤ μ2 := hμ ▸ sq_nonneg _
  have hμ1 : μ2 ≤ 1 := hμ ▸ moebius_sq_le_one q
  have hτ0 : 0 ≤ τ := hτ ▸ Nat.cast_nonneg _
  have hτc : 0 ≤ τ ^ (2 * c) := by positivity
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hφQ : (Nat.totient q : ℝ) ≤ N := by exact_mod_cast (Nat.totient_le q).trans hqN
  have hL0 : 0 ≤ Real.log (2 * N + 2 * h) := by
    simpa using Real.log_natCast_nonneg (2 * N + 2 * h)
  have he := abs_shiftDisc_le N h hq0 a
  have he0 : 0 ≤ |shiftDisc N h q a| := abs_nonneg _
  have hsq : (μ2 * τ ^ c) ^ 2 ≤ μ2 * τ ^ (2 * c) := by
    calc (μ2 * τ ^ c) ^ 2 = μ2 ^ 2 * τ ^ (2 * c) := by ring
      _ ≤ μ2 * τ ^ (2 * c) := mul_le_mul_of_nonneg_right (by nlinarith) hτc
  have hX : μ2 * τ ^ (2 * c) ≤ N * (μ2 * τ ^ (2 * c) / Nat.totient q) := by
    rw [mul_div_assoc', le_div_iff₀ hφ, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_left hφQ (by positivity)
  have hY : 0 ≤ μ2 * τ ^ (2 * c) / Nat.totient q := by positivity
  calc _ ≤ μ2 * τ ^ (2 * c) *
        (2 * (N / Nat.totient q + 1) * Real.log (2 * N + 2 * h)) :=
          mul_le_mul hsq he he0 (by positivity)
    _ = 2 * Real.log (2 * N + 2 * h) *
          (N * (μ2 * τ ^ (2 * c) / Nat.totient q) + μ2 * τ ^ (2 * c)) := by
        field_simp
    _ ≤ 2 * Real.log (2 * N + 2 * h) *
          (N * (μ2 * τ ^ (2 * c) / Nat.totient q) + N * (μ2 * τ ^ (2 * c) / Nat.totient q)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hX _) (by positivity)
    _ = _ := by ring

private theorem final_bound {X C₁ CE B A ℓ N : ℝ} (hX : 0 ≤ X) (hC₁ : 0 ≤ C₁) (hCE : 0 ≤ CE)
    (hN : 0 ≤ N) (hℓ : 0 < ℓ)
    (hXsq : X ^ 2 ≤ (8 * C₁ * N * ℓ ^ (B + 1)) * ((2 * CE + 1) * N / ℓ ^ (2 * A + B + 1))) :
    X ≤ (8 * C₁ * (2 * CE + 1) + 1) * N / ℓ ^ A := by
  have hpowA : ℓ ^ (2 * A + B + 1) = (ℓ ^ A) ^ 2 * ℓ ^ (B + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le, ← Real.rpow_add hℓ]
    congr 1; push_cast; ring
  have hℓA : 0 < ℓ ^ A := by positivity
  have hℓB : 0 < ℓ ^ (B + 1) := by positivity
  set K := 8 * C₁ * (2 * CE + 1)
  have hK0 : 0 ≤ K := by positivity
  rw [← pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero]
  calc _ ≤ _ := hXsq
    _ = K * N ^ 2 / (ℓ ^ A) ^ 2 := by
        rw [hpowA]; field_simp; ring
    _ ≤ (K + 1) ^ 2 * N ^ 2 / (ℓ ^ A) ^ 2 := by
        gcongr; nlinarith
    _ = _ := by ring

/-- **The level-of-distribution error term for the shifted discrepancies.** Let
$0 < \vartheta < \theta' \le 1$ and assume the Elliott–Halberstam estimate at level $\theta'$.
Let $h$ and $c$ be natural numbers and let $A > 0$ be real. Then there is a real number $C$ such
that for every sufficiently large natural number $N$ and every $a : \mathbb{N} \to \mathbb{N}$
with $\gcd(a(q), q) = 1$ for every $q$,
$$\sum_{1 \le q \le N^{\vartheta}} \mu(q)^2 \, \tau(q)^c \, |E(N, h, q, a(q))| \le
\frac{C N}{(\log N)^A},$$
where $E$ is the shifted discrepancy `shiftDisc`, $\mu$ is the Möbius function and $\tau(q)$ is
the number of positive divisors of $q$. The constant $C$ does not depend on $N$ or on $a$.

The proof combines the Cauchy–Schwarz inequality, the trivial bound for each discrepancy, a
polylogarithmic bound for $\sum_{q} \mu(q)^2 \tau(q)^{2c} / \varphi(q)$ and the
Elliott–Halberstam estimate for the modulus cutoff $\lfloor x^{\vartheta} \rfloor$.

Sources: [J. Maynard, *Small gaps between primes* (proof of Lemma 5.2,
(5.19)–(5.20))][maynard2015smallgaps] for the method; [D. H. J. Polymath, *Variants of the Selberg
sieve, and bounded intervals containing many primes* (Claim 2.2)][polymath2014variants] for the
hypothesis. This version, for the signed, shifted von Mangoldt discrepancy `shiftDisc` with the
weight $\tau(q)^c$, is derived here.

Source claims: Maynard bounds
$\sum_{r < R^2 W} \mu(r)^2 \tau_{3k}(r) E(N, r)$ for his error term $E(N, r)$ of display (5.16),
which counts primes with the prime indicator over the unshifted interval $N \le n < 2N$ and is $1$
plus a supremum of absolute errors, assuming level of distribution in the form of his display
(1.3). -/
theorem sum_moebius_sq_mul_card_divisors_pow_mul_abs_shiftDisc_le {ϑ θ' : ℝ} (hϑ : 0 < ϑ)
    (hϑθ : ϑ < θ') (hθ : θ' ≤ 1) (hEH : ElliottHalberstamAt θ') (h c : ℕ) {A : ℝ}
    (hA : 0 < A) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ c * |shiftDisc N h q (a q)| ≤ C * N / Real.log N ^ A := by
  obtain ⟨C₁, B, hC₁, hB, hmom⟩ :=
    exists_sum_moebius_sq_mul_card_divisors_pow_div_totient_le (2 * c)
  have hA' : 1 ≤ 2 * A + B + 1 := by linarith
  have hQ : SubpowerBound (fun x ↦ ((⌊x ^ ϑ⌋₊ : ℕ) : ℝ)) (fun x ↦ x ^ θ') := by
    intro δ hδ
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul,
      ← Real.rpow_add hx0]
    exact (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  obtain ⟨CE, hCE, hE⟩ := hEH (fun x ↦ ⌊x ^ ϑ⌋₊) hQ (2 * A + B + 1) hA'
  have hE' : ∀ᶠ N : ℕ in atTop,
      averagedDiscrepancy (dyadicVonMangoldt ((N : ℝ) + h)) ⌊((N : ℝ) + h) ^ ϑ⌋₊ ≤
        CE * ((N : ℝ) + h) / Real.log ((N : ℝ) + h) ^ (2 * A + B + 1) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).eventually hE
  refine ⟨8 * C₁ * (2 * CE + 1) + 1, ?_⟩
  filter_upwards [hE', eventually_small_term (show ϑ < 1 by linarith) h (2 * A + B + 1),
    eventually_ge_atTop (max 4 h)] with N hEN hsN hN a ha
  have hN4 : 4 ≤ N := le_of_max_le_left hN
  have hNh : h ≤ N := le_of_max_le_right hN
  have hNpos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hN0 : (0 : ℝ) < N := by linarith
  have hℓpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hL0 : 0 ≤ Real.log (2 * N + 2 * h) := by
    simpa using Real.log_natCast_nonneg (2 * N + 2 * h)
  have hLℓ : Real.log (2 * N + 2 * h) ≤ 2 * Real.log N := by
    have h1 : (2 * N + 2 * h : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (2 * N + 2 * h : ℕ) ≤ N ^ 2 := by nlinarith
      exact_mod_cast this
    calc Real.log (2 * N + 2 * h) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have hQ₀N : ⌊(N : ℝ) ^ ϑ⌋₊ ≤ N := by
    refine Nat.floor_le_of_le ?_
    calc (N : ℝ) ^ ϑ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hQ₀Q : ⌊(N : ℝ) ^ ϑ⌋₊ ≤ ⌊((N : ℝ) + h) ^ ϑ⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) hϑ.le)
  have hsumE : ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, |shiftDisc N h q (a q)| ≤
      (2 * CE + 1) * N / Real.log N ^ (2 * A + B + 1) := by
    have hred := sum_abs_shiftDisc_le_averagedDiscrepancy hNpos h hQ₀Q a ha
    have h1 : CE * ((N : ℝ) + h) / Real.log ((N : ℝ) + h) ^ (2 * A + B + 1) ≤
        CE * (2 * N) / Real.log N ^ (2 * A + B + 1) := by
      have hNh' : (h : ℝ) ≤ N := by exact_mod_cast hNh
      gcongr
      · linarith
      · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have h2 : (⌊(N : ℝ) ^ ϑ⌋₊ : ℝ) * (2 * (h + 1) * Real.log (2 * N + 2 * h)) ≤
        (N : ℝ) ^ ϑ * (2 * (h + 1) * (2 * Real.log N)) := by
      gcongr
      exact Nat.floor_le (by positivity)
    calc _ ≤ _ := hred
      _ ≤ CE * (2 * N) / Real.log N ^ (2 * A + B + 1) + N / Real.log N ^ (2 * A + B + 1) := by
          linarith
      _ = _ := by ring
  have hsumW : ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊,
      (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ c) ^ 2 *
        |shiftDisc N h q (a q)| ≤ 8 * C₁ * N * Real.log N ^ (B + 1) := by
    have hS : ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
        (q.divisors.card : ℝ) ^ (2 * c) / Nat.totient q ≤ C₁ * Real.log N ^ B := by
      refine le_trans ?_ (hmom N (by omega))
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hQ₀N)
        fun q _ _ ↦ ?_
      have := sq_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)
      positivity
    calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, 4 * Real.log (2 * N + 2 * h) * N *
          (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
            (q.divisors.card : ℝ) ^ (2 * c) / Nat.totient q) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.mem_Icc] at hq
          exact weighted_term_le N h c hq.1 (hq.2.trans hQ₀N) (a q)
      _ = 4 * Real.log (2 * N + 2 * h) * N *
          ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
            (q.divisors.card : ℝ) ^ (2 * c) / Nat.totient q := by rw [Finset.mul_sum]
      _ ≤ 4 * (2 * Real.log N) * N * (C₁ * Real.log N ^ B) := by gcongr
      _ = 8 * C₁ * N * Real.log N ^ (B + 1) := by
          rw [Real.rpow_add_one hℓpos.ne']; ring
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊)
    (r := fun q ↦ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
      (q.divisors.card : ℝ) ^ c * |shiftDisc N h q (a q)|)
    (f := fun q ↦ (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
      (q.divisors.card : ℝ) ^ c) ^ 2 * |shiftDisc N h q (a q)|)
    (g := fun q ↦ |shiftDisc N h q (a q)|)
    (fun q _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun q _ ↦ abs_nonneg _)
    (fun q _ ↦ le_of_eq (by ring))
  have hE0 : 0 ≤ ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ϑ⌋₊, |shiftDisc N h q (a q)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine final_bound (B := B) (Finset.sum_nonneg fun q _ ↦ ?_) hC₁ hCE.le hN0.le hℓpos ?_
  · have := sq_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)
    have := abs_nonneg (shiftDisc N h q (a q))
    positivity
  · exact hCS.trans (mul_le_mul hsumW hsumE hE0 (by positivity))

end MathlibExt.NumberTheory.MaynardSieve
