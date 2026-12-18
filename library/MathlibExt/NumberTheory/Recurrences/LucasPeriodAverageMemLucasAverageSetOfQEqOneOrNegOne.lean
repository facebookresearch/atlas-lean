/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodLcm
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMemLucasPeriodSetOfTwoThreeSmooth
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetTwoPowOfPTwoModFour
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicPeriodFour
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfFourDvd
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Integral averages of Lucas sequences with `Q = ±1`

For the Lucas sequence `U` with parameters `(P, Q)` and `Q = 1` or `Q = -1`, this module proves
that explicit moduli lie in the average set `S'(U)` and have integral averages:
`mem_lucasAverageSet_of_q_eq_one` for `Q = 1` and `mem_lucasAverageSet_of_q_eq_neg_one` for
`Q = -1`. Both keep their wanted statements, and are derived from the general theorems
`mem_lucasAverageSet_of_q_eq_one_of_dvd_discr` and
`mem_lucasAverageSet_of_q_eq_neg_one_of_dvd_discr`, which drop the hypotheses on `t` that the
proofs do not use.

## Implementation notes

The parts made of powers of `2` and `3` come from `mem_lucasPeriodSet_of_two_three_smooth`,
`isLeast_lucasAverageSet_of_three_dvd`, `isLeast_lucasAverageSet_of_four_dvd`,
`lucasAverageSet_two_pow_of_p_two_mod_four` and `lucasAverageSet_two_pow_of_p_zero_mod_four`.
The other prime factors are added one at a time. Modulo an odd prime `ℓ` dividing the
discriminant, `P ≡ 2 r` and `Q ≡ r ^ 2` for `r = P / 2`, so `U (k + 1) ≡ (k + 1) r ^ k` and the
period of `U` modulo `ℓ` divides `ℓ` (`Q = 1`, `ℓ ∣ P - 2`), `2 ℓ` (`Q = 1`, `ℓ ∣ P + 2`) or
`4 ℓ` (`Q = -1`); then `mul_mem_lucasPeriodSet_of_primeFactors` (a prime already present) and
`lucasUPeriod_lcm` (a new prime) give membership in the period set `S(U)`. Divisibility of the
sums is checked one prime power at a time: a prime not dividing `P - Q - 1` by
`secondOrder_sum_formula`; a prime power dividing a member of `S'(U)` that divides the modulus by
`lcm_mem_lucasAverageSet`; and the primes dividing `P - 2` (for `Q = 1`), or `3` when `3 ∣ P`
(for `Q = -1`), by splitting the sum into blocks whose length is a multiple of the period. For
`Q = -1` and `P ≠ 0` the pair is nondegenerate, as the theorems used require.

## References

* [M. Křížek and L. Somer, *Period Lengths Modulo n and Average of Terms of Second Order Linear
  Recurrences* (Corollaries 2.5 and 2.6, pp. 29–30)][krizek2024periodlengths]
-/

namespace MetaMathlibExt

section Tools

variable (params : LucasSequenceParams)

-- Shifting a recurrence by `m` steps: `w (k + m) = U m w (k + 1) + (U (m + 1) - P U m) w k`.
private theorem shift_eq (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k)
    (m k : ℕ) :
    w (k + m) = lucasU params m * w (k + 1) +
      (lucasU params (m + 1) - params.p * lucasU params m) * w k := by
  induction m using Nat.twoStepInduction with
  | zero => simp [lucasU_zero, lucasU_one]
  | one =>
    have h2 : lucasU params 2 = params.p := by simp [lucasU_add_two, lucasU_zero, lucasU_one]
    simp [h2, lucasU_one]
  | more m ih₀ ih₁ =>
    have h2 := lucasU_add_two params m
    have h3 := lucasU_add_two params (m + 1)
    rw [show m + 1 + 2 = m + 2 + 1 from rfl] at h3
    rw [show m + 1 + 1 = m + 2 from rfl] at ih₁
    rw [show k + (m + 2) = k + m + 2 by omega, hw, show k + m + 1 = k + (m + 1) by omega, ih₁, ih₀]
    linear_combination (-(w (k + 1)) + params.p * w k) * h2 - w k * h3

-- Splitting a sum over `Icc 1 (a + b)` at `a`.
private theorem sum_Icc_add (f : ℕ → ℤ) (a b : ℕ) :
    ∑ i ∈ Finset.Icc 1 (a + b), f i =
      ∑ i ∈ Finset.Icc 1 a, f i + ∑ i ∈ Finset.Icc 1 b, f (a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega), add_assoc, Nat.add_assoc]

-- The sum of the first `g N` terms, as `g` blocks of `N` terms.
private theorem sum_Icc_mul_eq (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) (g N : ℕ) :
    ∑ i ∈ Finset.Icc 1 (g * N), w i =
      (∑ r ∈ Finset.range g, (lucasU params (r * N + 1) - params.p * lucasU params (r * N))) *
          ∑ i ∈ Finset.Icc 1 N, w i +
        (∑ r ∈ Finset.range g, lucasU params (r * N)) * ∑ i ∈ Finset.Icc 1 N, w (i + 1) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul, sum_Icc_add, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    have hblock : ∑ i ∈ Finset.Icc 1 N, w (g * N + i) =
        lucasU params (g * N) * ∑ i ∈ Finset.Icc 1 N, w (i + 1) +
          (lucasU params (g * N + 1) - params.p * lucasU params (g * N)) *
            ∑ i ∈ Finset.Icc 1 N, w i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_comm (g * N) i]
      exact shift_eq params w hw (g * N) i
    rw [hblock]
    ring

-- A shifted recurrence is a recurrence.
private theorem shift_rec (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    ∀ k, w (k + 2 + 1) = params.p * w (k + 1 + 1) - params.q * w (k + 1) := fun k => by
  rw [show k + 2 + 1 = k + 1 + 2 by omega]
  exact hw (k + 1)

-- If `x` divides every sum of `N` terms, it divides every sum of `g N` terms.
private theorem dvd_sum_Icc_mul (N : ℕ) (x : ℤ)
    (hx : ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      x ∣ ∑ i ∈ Finset.Icc 1 N, w i)
    (g : ℕ) (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    x ∣ ∑ i ∈ Finset.Icc 1 (g * N), w i := by
  rw [sum_Icc_mul_eq params w hw]
  exact dvd_add (dvd_mul_of_dvd_right (hx w hw) _)
    (dvd_mul_of_dvd_right (hx (fun k => w (k + 1)) (shift_rec params w hw)) _)

-- If `π(g) ∣ N` and `x` divides every sum of `N` terms, then `g x` divides every sum of `g N`
-- terms: the `g` blocks agree modulo `g`.
private theorem mul_dvd_sum_Icc_mul (g N : ℕ) (hg : lucasUPeriod params g ∣ N) (x : ℤ)
    (hx : ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      x ∣ ∑ i ∈ Finset.Icc 1 N, w i)
    (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (g : ℤ) * x ∣ ∑ i ∈ Finset.Icc 1 (g * N), w i := by
  have hret (r : ℕ) : (g : ℤ) ∣ lucasU params (r * N) ∧ (g : ℤ) ∣ lucasU params (r * N + 1) - 1 :=
    (lucasUPeriod_dvd_iff params g (r * N)).mp (hg.trans (dvd_mul_left N r))
  have hA : (g : ℤ) ∣ ∑ r ∈ Finset.range g,
      (lucasU params (r * N + 1) - params.p * lucasU params (r * N)) := by
    have h : ∑ r ∈ Finset.range g,
        (lucasU params (r * N + 1) - params.p * lucasU params (r * N)) =
        ∑ r ∈ Finset.range g, ((lucasU params (r * N + 1) - 1) -
          params.p * lucasU params (r * N)) + g := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [h]
    exact dvd_add (Finset.dvd_sum fun r _ =>
      dvd_sub (hret r).2 (dvd_mul_of_dvd_right (hret r).1 _)) dvd_rfl
  have hB : (g : ℤ) ∣ ∑ r ∈ Finset.range g, lucasU params (r * N) :=
    Finset.dvd_sum fun r _ => (hret r).1
  rw [sum_Icc_mul_eq params w hw]
  exact dvd_add (mul_dvd_mul hA (hx w hw))
    (mul_dvd_mul hB (hx (fun k => w (k + 1)) (shift_rec params w hw)))

-- Divisibility checked one prime power at a time.
private theorem natCast_dvd_of_prime_pow_dvd (n : ℕ) (z : ℤ)
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ n → ((p ^ k : ℕ) : ℤ) ∣ z) : (n : ℤ) ∣ z := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  exact fun p k hp hpk => Int.natCast_dvd.mp (h p k hp hpk)

-- A member of the period set whose sums are divisible prime power by prime power lies in the
-- average set and has integral averages.
private theorem mem_lucasAverageSet_of_prime_pow (n : ℕ) (hn : n ∈ lucasPeriodSet params)
    (h : ∀ p k : ℕ, p.Prime → p ^ k ∣ n → ∀ w : ℕ → ℤ,
      (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      ((p ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i) :
    n ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params n := by
  have havg : lucasAllAveragesIntegral params n := fun w hw =>
    natCast_dvd_of_prime_pow_dvd n _ fun p k hp hpk => h p k hp hpk w hw
  exact ⟨⟨hn, havg _ (lucasU_add_two params)⟩, havg⟩

-- A prime power of a member of the period set, coprime to `P - Q - 1`, divides every sum.
private theorem prime_pow_dvd_sum_of_not_dvd (hD : params.p ^ 2 - 4 * params.q ≠ 0)
    (hd : params.p - params.q - 1 ≠ 0) (n : ℕ) (hn : n ∈ lucasPeriodSet params) (p k : ℕ)
    (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ params.p - params.q - 1) (hpk : p ^ k ∣ n) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    ((p ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i := by
  have hsum := ((secondOrder_sum_formula params hD w hw).1 hd)
  have hnd : (n : ℤ) ∣ (params.p - params.q - 1) * ∑ i ∈ Finset.Icc 1 n, w i := by
    rw [hsum.1 n]
    exact hsum.2 n n hn.1 hn.2.1 hn.2.2
  have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (params.p - params.q - 1) := by
    push_cast
    exact ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hpd).pow_left
  exact hcop.dvd_of_dvd_mul_left ((Int.natCast_dvd_natCast.mpr hpk).trans hnd)

-- A divisor of `n` in the average set divides every sum of `n` terms.
private theorem dvd_sum_of_mem_lucasAverageSet (m n : ℕ) (hm : m ∈ lucasAverageSet params)
    (hmn : m ∣ n) (w : ℕ → ℤ) (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (m : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i :=
  (lcm_mem_lucasAverageSet params m m n hm hm hmn).2.2.2.2.2 w hw

-- Building members of the period set one prime at a time: a repeated prime by Corollary 2.3, a
-- new prime `ℓ` by the period of a least common multiple, provided `π(ℓ) ∣ ℓ n₀`.
private theorem mul_mem_lucasPeriodSet_of_prime_periods (n₀ : ℕ)
    (hn₀ : n₀ ∈ lucasPeriodSet params) (t : ℕ) (ht : 0 < t) (htq : IsCoprime (t : ℤ) params.q)
    (hper : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → lucasUPeriod params ℓ ∣ ℓ * n₀) :
    t * n₀ ∈ lucasPeriodSet params := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.lt_or_ge t 2 with h1 | h2
    · obtain rfl : t = 1 := by omega
      simpa using hn₀
    have hℓ : t.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨t', ht'⟩ := Nat.minFac_dvd t
    set ℓ := t.minFac with hℓdef
    clear_value ℓ
    subst ht'
    have ht'pos : 0 < t' := Nat.pos_of_mul_pos_left ht
    have ht'lt : t' < ℓ * t' := lt_mul_left ht'pos hℓ.one_lt
    have ht'q : IsCoprime (t' : ℤ) params.q :=
      htq.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_left t' ℓ))
    have hIH : t' * n₀ ∈ lucasPeriodSet params :=
      ih t' ht'lt ht'pos ht'q fun ℓ' hℓ' hdvd => hper ℓ' hℓ' (hdvd.trans (dvd_mul_left t' ℓ))
    rw [Nat.mul_assoc]
    by_cases hdiv : ℓ ∣ t' * n₀
    · exact (mul_mem_lucasPeriodSet_of_primeFactors params ℓ (t' * n₀) hℓ.pos hIH
        fun ℓ' hℓ' h => (Nat.prime_dvd_prime_iff_eq hℓ' hℓ).mp h ▸ hdiv).1
    · have hcop : Nat.Coprime ℓ (t' * n₀) := (Nat.Prime.coprime_iff_not_dvd hℓ).mpr hdiv
      have hℓq : IsCoprime (ℓ : ℤ) params.q :=
        htq.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_right ℓ t'))
      have hprodq : IsCoprime ((ℓ * (t' * n₀) : ℕ) : ℤ) params.q := by
        push_cast
        exact hℓq.mul_left hIH.2.1
      have hlcm := (lucasUPeriod_lcm params ℓ (t' * n₀) hℓ.pos hIH.1 hprodq).1
      rw [hcop.lcm_eq_mul] at hlcm
      refine ⟨Nat.mul_pos hℓ.pos hIH.1, hprodq, ?_⟩
      rw [hlcm]
      refine Nat.lcm_dvd ?_ (hIH.2.2.trans (dvd_mul_left _ _))
      exact (hper ℓ hℓ (dvd_mul_right ℓ t')).trans (Nat.mul_dvd_mul_left _ (dvd_mul_left n₀ t'))

-- Over a ring where `P = 2 r` and `Q = r ^ 2`, `U (k + 1) = (k + 1) r ^ k`.
private theorem lucasU_succ_eq_of_double_root {R : Type*} [CommRing R] (r : R)
    (hP : (params.p : R) = 2 * r) (hQ : (params.q : R) = r ^ 2) (k : ℕ) :
    (lucasU params (k + 1) : R) = (k + 1) * r ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lucasU_one]
  | one =>
    have h2 : lucasU params 2 = params.p := by simp [lucasU_add_two, lucasU_zero, lucasU_one]
    rw [h2, hP]
    push_cast
    ring
  | more k ih₀ ih₁ =>
    rw [show k + 2 + 1 = k + 1 + 2 by omega, lucasU_add_two]
    push_cast
    rw [ih₁, ih₀, hP, hQ]
    push_cast
    ring

-- The period modulo `m` divides `N` when `U N ≡ 0` and `U (N + 1) ≡ 1` in `ZMod m`.
private theorem lucasUPeriod_dvd_of_zmod (m N : ℕ)
    (h0 : (lucasU params N : ZMod m) = 0) (h1 : (lucasU params (N + 1) : ZMod m) = 1) :
    lucasUPeriod params m ∣ N := by
  refine (lucasUPeriod_dvd_iff params m N).mpr ⟨?_, ?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h0
  · exact (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ m).mp (by simpa using h1.symm)

end Tools


section QEqOne

variable (params : LucasSequenceParams)

-- A nondegenerate pair with `Q = 1` has `P ≠ 2` and `P ≠ -2`, since `x ^ 2 ∓ 2 x + 1` has a
-- double root `±1`.
private theorem p_ne_two_of_q_eq_one (hq : params.q = 1)
    (hnd : IsNondegenerateLucasPair params.p params.q) : params.p ≠ 2 ∧ params.p ≠ -2 := by
  refine ⟨fun hp => hnd.2 1 1 (by rw [hp]; norm_num) (by rw [hq]; norm_num) ?_,
    fun hp => hnd.2 (-1) (-1) (by rw [hp]; norm_num) (by rw [hq]; norm_num) ?_⟩ <;>
  · rw [div_self (by norm_num)]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, one_pow 1⟩

-- With `Q = 1` and `m ∣ P - 2`, `U k ≡ k (mod m)`, so `π(m) ∣ m`.
private theorem lucasUPeriod_dvd_of_dvd_p_sub_two (hq : params.q = 1) (m : ℕ) (hm : 0 < m)
    (hmP : (m : ℤ) ∣ params.p - 2) : lucasUPeriod params m ∣ m := by
  have hP : (params.p : ZMod m) = 2 * 1 := by
    rw [mul_one, show (2 : ZMod m) = ((2 : ℤ) : ZMod m) by norm_num]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr (by rw [← neg_sub]; exact hmP.neg_right)
  have hQ : (params.q : ZMod m) = 1 ^ 2 := by rw [hq]; simp
  have hU := lucasU_succ_eq_of_double_root params (R := ZMod m) 1 hP hQ
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine lucasUPeriod_dvd_of_zmod params _ _ ?_ ?_
  · rw [hU k, one_pow, mul_one]
    exact_mod_cast ZMod.natCast_self (k + 1)
  · rw [hU (k + 1), one_pow, mul_one]
    have h := ZMod.natCast_self (k + 1)
    push_cast at h ⊢
    rw [h, zero_add]

-- With `Q = 1` and `m ∣ P + 2`, `U k ≡ (-1) ^ (k - 1) k (mod m)`, so `π(m) ∣ 2 m`.
private theorem lucasUPeriod_dvd_of_dvd_p_add_two (hq : params.q = 1) (m : ℕ) (hm : 0 < m)
    (hmP : (m : ℤ) ∣ params.p + 2) : lucasUPeriod params m ∣ 2 * m := by
  have hP : (params.p : ZMod m) = 2 * (-1) := by
    rw [show (2 * (-1) : ZMod m) = ((-2 : ℤ) : ZMod m) by push_cast; ring]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mpr
      (by rw [show (-2 : ℤ) - params.p = -(params.p + 2) by ring]; exact hmP.neg_right)
  have hQ : (params.q : ZMod m) = (-1) ^ 2 := by rw [hq]; simp
  have hU := lucasU_succ_eq_of_double_root params (R := ZMod m) (-1) hP hQ
  have h0 : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  have hk' : (k : ZMod m) + 1 = 0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) hk
    push_cast at h
    rw [← h, h0, mul_zero]
  refine lucasUPeriod_dvd_of_zmod params _ _ ?_ ?_
  · rw [hk, hU k, hk', zero_mul]
  · rw [hk, hU (k + 1)]
    push_cast
    rw [hk', zero_add, one_mul, ← hk, pow_mul]
    norm_num

-- For an odd prime `p ∣ P - 2` and `Q = 1`, `p` divides every sum of `p` terms.
private theorem prime_dvd_sum_Icc_prime (hq : params.q = 1) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpP : (p : ℤ) ∣ params.p - 2) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    (p : ℤ) ∣ ∑ i ∈ Finset.Icc 1 p, w i := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hP : (params.p : ZMod p) = 2 * 1 := by
    rw [mul_one, show (2 : ZMod p) = ((2 : ℤ) : ZMod p) by norm_num]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mpr (by rw [← neg_sub]; exact hpP.neg_right)
  have hQ : (params.q : ZMod p) = 1 ^ 2 := by rw [hq]; simp
  have hU : ∀ r, (lucasU params r : ZMod p) = r := by
    intro r
    rcases r with _ | r
    · simp [lucasU_zero]
    · rw [lucasU_succ_eq_of_double_root params (R := ZMod p) 1 hP hQ r]
      push_cast
      ring
  have hsum : (∑ r ∈ Finset.range p, (r : ZMod p)) = 0 := by
    obtain ⟨c, hc⟩ := hodd
    have h := Finset.sum_range_id_mul_two p
    have h' : ∑ r ∈ Finset.range p, r = p * c := by
      apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
      rw [h, hc, show 2 * c + 1 - 1 = 2 * c by omega]
      ring
    rw [← Nat.cast_sum, h']
    push_cast
    rw [ZMod.natCast_self, zero_mul]
  have hblocks := sum_Icc_mul_eq params w hw p 1
  rw [mul_one] at hblocks
  rw [hblocks]
  have hA : (p : ℤ) ∣ ∑ r ∈ Finset.range p,
      (lucasU params (r * 1 + 1) - params.p * lucasU params (r * 1)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [mul_one, hU, hP]
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
    simp
  have hB : (p : ℤ) ∣ ∑ r ∈ Finset.range p, lucasU params (r * 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [mul_one, hU, hsum]
  exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_left hB _)

-- For an odd prime `p ∣ P - 2` and `Q = 1`, `p ^ k` divides every sum of `n` terms when
-- `p ^ k ∣ n`.
private theorem prime_pow_dvd_sum_of_dvd_p_sub_two (hq : params.q = 1) (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpP : (p : ℤ) ∣ params.p - 2) (k n : ℕ) (hpk : p ^ k ∣ n) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    ((p ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i := by
  obtain ⟨c, rfl⟩ := hpk
  rcases k with _ | a
  · simp
  have hper : lucasUPeriod params p ∣ p :=
    lucasUPeriod_dvd_of_dvd_p_sub_two params hq p hp.pos hpP
  have key : ∀ a : ℕ, ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      ((p ^ (a + 1) : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (p ^ (a + 1) * c), w i := by
    intro a
    induction a with
    | zero =>
      intro w hw
      rw [zero_add, pow_one, Nat.mul_comm]
      exact dvd_sum_Icc_mul params p (p : ℤ) (prime_dvd_sum_Icc_prime params hq p hp hp2 hpP) c w
        hw
    | succ a ih =>
      intro w hw
      have h := mul_dvd_sum_Icc_mul params p (p ^ (a + 1) * c)
        (hper.trans (Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c)) _ ih w hw
      rw [show p ^ (a + 1 + 1) * c = p * (p ^ (a + 1) * c) by ring]
      push_cast at h ⊢
      rwa [pow_succ, mul_comm]
  exact key a w hw


-- With `Q = 1` and `P` odd, `U = 0, 1, 1, 0, 1, …` modulo `2`, so `π(2) ∣ 3`.
private theorem lucasUPeriod_two_dvd_three_of_q_eq_one (hq : params.q = 1) (hP : Odd params.p) :
    lucasUPeriod params 2 ∣ 3 := by
  have h2 : lucasU params 2 = params.p := by simp [lucasU_add_two, lucasU_zero, lucasU_one]
  have h3 : lucasU params 3 = params.p ^ 2 - params.q := by
    rw [show 3 = 1 + 2 from rfl, lucasU_add_two, show 1 + 1 = 2 from rfl, h2, lucasU_one]
    ring
  have h4 : lucasU params 4 = params.p ^ 3 - 2 * params.p * params.q := by
    rw [show 4 = 2 + 2 from rfl, lucasU_add_two, show 2 + 1 = 3 from rfl, h3, h2]
    ring
  have hP2 : (params.p : ZMod 2) = 1 := by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by norm_num]
    obtain ⟨c, hc⟩ := hP
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mpr ⟨-c, by rw [hc]; ring⟩
  refine lucasUPeriod_dvd_of_zmod params 2 3 ?_ ?_
  · rw [h3]
    push_cast
    rw [hP2, hq]
    decide
  · rw [show 3 + 1 = 4 from rfl, h4]
    push_cast
    rw [hP2, hq]
    decide

-- Members of the period set built from an even `m ∈ S(U)` and an odd `t` all of whose prime
-- factors divide `P ^ 2 - 4 = (P - 2)(P + 2)`, for `Q = 1`.
private theorem mul_mem_lucasPeriodSet_of_q_eq_one (hq : params.q = 1) (m t : ℕ)
    (hm : m ∈ lucasPeriodSet params) (hm2 : 2 ∣ m) (ht : 0 < t)
    (htD : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 - 4) :
    t * m ∈ lucasPeriodSet params := by
  refine mul_mem_lucasPeriodSet_of_prime_periods params m hm t ht
    (by rw [hq]; exact isCoprime_one_right) fun ℓ hℓ hℓt => ?_
  have hD := htD ℓ hℓ hℓt
  rw [show params.p ^ 2 - 4 = (params.p - 2) * (params.p + 2) by ring] at hD
  rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hD with h | h
  · exact (lucasUPeriod_dvd_of_dvd_p_sub_two params hq ℓ hℓ.pos h).trans (dvd_mul_right ℓ m)
  · obtain ⟨c, rfl⟩ := hm2
    exact (lucasUPeriod_dvd_of_dvd_p_add_two params hq ℓ hℓ.pos h).trans ⟨c, by ring⟩

-- For `Q = 1`, a member `n` of the period set lies in the average set and has integral averages
-- when it has an odd divisor `t` whose prime factors divide `P ^ 2 - 4` and every prime power of
-- `n` coprime to `t` divides every sum of `n` terms. The prime factors of `t` dividing `P - 2`
-- are handled block by block, the others by the sum formula.
private theorem mem_lucasAverageSet_of_q_eq_one_aux (hq : params.q = 1)
    (hnd : IsNondegenerateLucasPair params.p params.q) (n t : ℕ)
    (hn : n ∈ lucasPeriodSet params) (htodd : Odd t)
    (hrest : ∀ p k : ℕ, p.Prime → ¬ p ∣ t → p ^ k ∣ n → ∀ w : ℕ → ℤ,
      (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      ((p ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i) :
    n ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params n := by
  obtain ⟨hP2, hPm2⟩ := p_ne_two_of_q_eq_one params hq hnd
  have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
    rw [hq]
    intro h
    have h' : (params.p - 2) * (params.p + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact hP2 (by linarith)
    · exact hPm2 (by linarith)
  have hd : params.p - params.q - 1 ≠ 0 := by
    rw [hq]
    intro h
    exact hP2 (by linarith)
  refine mem_lucasAverageSet_of_prime_pow params n hn fun p k hp hpk w hw => ?_
  by_cases hpt : p ∣ t
  · have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr htodd) (even_iff_two_dvd.mpr hpt)
    by_cases hpP : (p : ℤ) ∣ params.p - 2
    · exact prime_pow_dvd_sum_of_dvd_p_sub_two params hq p hp hp2 hpP k n hpk w hw
    · refine prime_pow_dvd_sum_of_not_dvd params hD hd n hn p k hp ?_ hpk w hw
      rwa [hq, show params.p - 1 - 1 = params.p - 2 by ring]
  · exact hrest p k hp hpt hpk w hw

-- For `Q = 1`, an even `m ∈ S'(U)` times an odd `t` whose prime factors divide `P ^ 2 - 4` lies
-- in `S'(U)` and has integral averages.
private theorem mul_mem_lucasAverageSet_of_q_eq_one (hq : params.q = 1)
    (hnd : IsNondegenerateLucasPair params.p params.q) (m t : ℕ)
    (hm : m ∈ lucasAverageSet params) (hm2 : 2 ∣ m) (htodd : Odd t)
    (htD : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 - 4) :
    m * t ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params (m * t) := by
  have hn : m * t ∈ lucasPeriodSet params := by
    rw [Nat.mul_comm]
    exact mul_mem_lucasPeriodSet_of_q_eq_one params hq m t hm.1 hm2 htodd.pos htD
  refine mem_lucasAverageSet_of_q_eq_one_aux params hq hnd (m * t) t hn htodd ?_
  intro p k hp hpt hpk w hw
  have hpk' : p ^ k ∣ m :=
    (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt)).dvd_of_dvd_mul_right hpk
  exact (Int.natCast_dvd_natCast.mpr hpk').trans
    (dvd_sum_of_mem_lucasAverageSet params m (m * t) hm (dvd_mul_right m t) w hw)

-- A prime power dividing a power of a prime `ℓ` is a power of `ℓ`.
private theorem prime_pow_dvd_prime_pow {p ℓ k e : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hk : 1 ≤ k)
    (h : p ^ k ∣ ℓ ^ e) : p = ℓ :=
  (Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow ((dvd_pow_self p (by omega)).trans h))

/-- **Integral averages for $U(P, 1)$, for every odd $t$.** Let $U = U(P, Q)$ be a nondegenerate
Lucas sequence with $Q = 1$, so that its discriminant is $D = P^2 - 4$, and let $\pi_U(n)$ be the
least period of $U$ modulo $n$. Call a natural number $n$ good if $n$ lies in the set $S'(U)$ of
positive integers $n$ coprime to $Q$ with $\pi_U(n) \mid n$ and $n \mid U_1 + \dots + U_n$, and
every integer sequence $w$ with $w_{k+2} = P w_{k+1} - w_k$ for all $k$ satisfies
$n \mid w_1 + \dots + w_n$.
(i) Every odd $t$ all of whose prime factors divide $P - 2$ is good.
(ii) Let $t$ be odd with all prime factors dividing $D$, and let $i, j \ge 0$. If
$P \equiv \pm 1 \pmod 6$, then $2^{i+1} 3^{j+1} t$ is good; if $P \equiv 3 \pmod 6$ or
$P \equiv 0 \pmod{12}$, then $2^{i+2} 3^{j+1} t$ is good.
(iii) If $P \equiv 0 \pmod 4$, $t$ is odd with all prime factors dividing $D$, and $i \ge 0$,
then $2^{i+2} t$ is good.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q = -1$; the
paper's recurrences $W(a, 1)$ are read as $W(a, -1)$, as `mem_lucasAverageSet_of_q_eq_one`
explains. Clause (ii) here collects the paper's parts (ii), (iii) and (v), and (iii) here is its
part (iv). The paper states (i) for $n > 1$, and its parts (ii), (iii) and (v) for odd $q_2$ whose
least prime factor $Q(q_2)$ is at least $5$, which by its convention $Q(1) = \infty$ includes
$q_2 = 1$. Here (i) also covers $t = 1$, where it holds trivially, and (ii) also covers $t$
divisible by $3$, a case the paper does not state.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.6
(`integers-2024-A36-cor-2-6`), which assumes $n > 1$ and, in its parts (ii), (iii) and (v),
$Q(q_2) \ge 5$. -/
public theorem mem_lucasAverageSet_of_q_eq_one_of_dvd_discr (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) :
    (∀ t : ℕ, Odd t → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p - 2) →
      t ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params t) ∧
    (∀ t : ℕ, Odd t → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 - 4) → ∀ i j : ℕ,
      ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) →
        2 ^ (i + 1) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
        lucasAllAveragesIntegral params (2 ^ (i + 1) * 3 ^ (j + 1) * t)) ∧
      (params.p ≡ 3 [ZMOD 6] →
        2 ^ (i + 2) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
        lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ (j + 1) * t)) ∧
      (params.p ≡ 0 [ZMOD 12] →
        2 ^ (i + 2) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
        lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ (j + 1) * t))) ∧
    ∀ t : ℕ, Odd t → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 - 4) → ∀ i : ℕ,
      params.p ≡ 0 [ZMOD 4] →
      2 ^ (i + 2) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * t) := by
  obtain ⟨hP2, _⟩ := p_ne_two_of_q_eq_one params hq hnd
  have hab : params.p - params.q - 1 ≠ 0 := by
    rw [hq]
    intro h
    exact hP2 (by linarith)
  have hcopQ : ∀ n : ℕ, IsCoprime (n : ℤ) params.q := fun n => by
    rw [hq]
    exact isCoprime_one_right
  have hone : 1 ∈ lucasPeriodSet params :=
    ⟨one_pos, hcopQ 1, (lucasUPeriod_dvd_iff params 1 1).mpr ⟨one_dvd _, one_dvd _⟩⟩
  have hqm1 : -params.q ≡ -1 [ZMOD 6] := by rw [hq]
  have hsmooth := mem_lucasPeriodSet_of_two_three_smooth params hnd hab
  have hPD : ∀ ℓ : ℕ, (ℓ : ℤ) ∣ params.p - 2 → (ℓ : ℤ) ∣ params.p ^ 2 - 4 := fun ℓ h =>
    h.trans ⟨params.p + 2, by ring⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (i): odd `t` whose prime factors divide `P - 2`
    intro t htodd htP
    have ht : t * 1 ∈ lucasPeriodSet params :=
      mul_mem_lucasPeriodSet_of_prime_periods params 1 hone t htodd.pos (hcopQ t)
        fun ℓ hℓ hℓt => by
          rw [mul_one]
          exact lucasUPeriod_dvd_of_dvd_p_sub_two params hq ℓ hℓ.pos (htP ℓ hℓ hℓt)
    rw [mul_one] at ht
    refine mem_lucasAverageSet_of_q_eq_one_aux params hq hnd t t ht htodd ?_
    intro p k hp hpt hpk w hw
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact absurd ((dvd_pow_self p hk.ne').trans hpk) hpt
  · -- (ii): odd `t` whose prime factors divide `P ^ 2 - 4`
    intro t htodd htD i j
    have hcong3 : ∀ e : ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ 3 ^ e → ℓ = 3 := fun e ℓ hℓ h =>
      (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h)
    refine ⟨?_, ?_, ?_⟩
    · intro hP6
      -- `m = 2 ^ (i + 1) * 3 ^ (j + 1) ∈ S'(U)`
      have hm : 2 ^ (i + 1) * 3 ^ (j + 1) ∈ lucasAverageSet params := by
        rcases hP6 with hP1 | hPm1
        · obtain ⟨hmem, havg⟩ := hsmooth.2.1 hP1 hqm1 _ (Or.inr ⟨i, j, rfl⟩)
          exact ⟨hmem, havg _ (lucasU_add_two params)⟩
        · have hP3 : params.p ≡ -1 [ZMOD 3] := Int.ModEq.of_dvd ⟨2, by norm_num⟩ hPm1
          have h3 : 3 ^ (j + 1) ∈ lucasAverageSet params :=
            (isLeast_lucasAverageSet_of_three_dvd params hnd (3 ^ (j + 1)) (by positivity)
              (dvd_pow_self 3 (by omega)) fun ℓ hℓ h => by
                rw [hcong3 _ ℓ hℓ h, hq]
                exact ⟨hP3, rfl⟩).1.1.2
          have hPodd : Odd params.p := by
            have := Int.emod_emod_of_dvd params.p (show (2 : ℤ) ∣ 6 by norm_num)
            rw [Int.odd_iff]
            have h6 := hPm1
            unfold Int.ModEq at h6
            omega
          have hmS : 2 ^ (i + 1) * 3 ^ (j + 1) ∈ lucasPeriodSet params :=
            mul_mem_lucasPeriodSet_of_prime_periods params _ h3.1 _ (by positivity) (hcopQ _)
              fun ℓ hℓ h => by
                obtain rfl : ℓ = 2 :=
                  (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h)
                exact (lucasUPeriod_two_dvd_three_of_q_eq_one params hq hPodd).trans
                  (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) 2)
          refine (mem_lucasAverageSet_of_q_eq_one_aux params hq hnd _ 1 hmS odd_one
            fun p k hp _ hpk w hw => ?_).1
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          by_cases hp3 : p = 3
          · subst hp3
            have hcop : Nat.Coprime (3 ^ k) (2 ^ (i + 1)) :=
              Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 3 (2 ^ (i + 1)))
            have hpk' : 3 ^ k ∣ 3 ^ (j + 1) := hcop.dvd_of_dvd_mul_left hpk
            exact (Int.natCast_dvd_natCast.mpr hpk').trans
              (dvd_sum_of_mem_lucasAverageSet params _ _ h3 (dvd_mul_left _ _) w hw)
          · have hpk' : p ^ k ∣ 2 ^ (i + 1) :=
              (Nat.Coprime.pow_left k (((Nat.coprime_primes hp Nat.prime_three).mpr hp3).pow_right
                (j + 1))).dvd_of_dvd_mul_right hpk
            obtain rfl := prime_pow_dvd_prime_pow hp Nat.prime_two hk hpk'
            refine prime_pow_dvd_sum_of_not_dvd params ?_ hab _ hmS 2 k Nat.prime_two ?_ hpk w hw
            · rw [hq]
              intro h
              have h' : (params.p - 2) * (params.p + 2) = 0 := by linear_combination h
              rcases mul_eq_zero.mp h' with h'' | h''
              · exact hP2 (by linarith)
              · obtain ⟨c, hc⟩ := hPodd
                omega
            · rw [hq]
              obtain ⟨c, hc⟩ := hPodd
              rintro ⟨d, hd⟩
              omega
      exact mul_mem_lucasAverageSet_of_q_eq_one params hq hnd _ t hm
        (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) htodd htD
    · intro hP3
      obtain ⟨hmem, havg⟩ := hsmooth.2.2.1 hP3 hqm1 _ (Or.inr ⟨i, j, rfl⟩)
      exact mul_mem_lucasAverageSet_of_q_eq_one params hq hnd _ t
        ⟨hmem, havg _ (lucasU_add_two params)⟩ (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _)
        htodd htD
    · intro hP12
      have hm : 2 ^ (i + 2) * 3 ^ (j + 1) ∈ lucasAverageSet params :=
        (isLeast_lucasAverageSet_of_four_dvd params hnd (i + 2) (3 ^ (j + 1)) (by omega)
          (Odd.pow (by decide)) (Int.ModEq.of_dvd ⟨3, by norm_num⟩ hP12) (by rw [hq])
          fun ℓ hℓ h => by
            rw [hcong3 _ ℓ hℓ h, hq]
            exact ⟨Int.ModEq.of_dvd ⟨4, by norm_num⟩ hP12, rfl⟩).1.1.2
      exact mul_mem_lucasAverageSet_of_q_eq_one params hq hnd _ t hm
        (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) htodd htD
  · -- (iii): `P ≡ 0 (mod 4)` and `t` odd with prime factors dividing `P ^ 2 - 4`
    intro t htodd htD i hP4
    have hm : 2 ^ (i + 2) ∈ lucasAverageSet params :=
      (((lucasAverageSet_two_pow_of_p_zero_mod_four params hnd hP4 (by rw [hq])).2.2.2.2
        (i + 2) (by omega)).1).1.2
    exact mul_mem_lucasAverageSet_of_q_eq_one params hq hnd _ t hm (dvd_pow_self 2 (by omega))
      htodd htD

-- The frozen statement's hypotheses `1 < t` in (i), and `t ≠ 1` and that every prime factor of
-- `t` is at least `5` in (ii), are not used; `mem_lucasAverageSet_of_q_eq_one_of_dvd_discr`
-- drops them.
/-- **Integral averages for $U(P, 1)$.** Let $U = U(P, Q)$ be a nondegenerate Lucas sequence with
$Q = 1$, so that its discriminant is $D = P^2 - 4$, and let $\pi_U(n)$ be the least period of $U$
modulo $n$. Call a natural number $n$ good if $n$ lies in the set $S'(U)$ of positive integers
$n$ coprime to $Q$ with $\pi_U(n) \mid n$ and $n \mid U_1 + \dots + U_n$, and every integer
sequence $w$ with $w_{k+2} = P w_{k+1} - w_k$ for all $k$ satisfies $n \mid w_1 + \dots + w_n$.
(i) Every odd $t > 1$ all of whose prime factors divide $P - 2$ is good.
(ii) Let $t \ne 1$ be odd with all prime factors at least $5$ and dividing $D$, and let
$i, j \ge 0$. If $P \equiv \pm 1 \pmod 6$, then $2^{i+1} 3^{j+1} t$ is good; if
$P \equiv 3 \pmod 6$ or $P \equiv 0 \pmod{12}$, then $2^{i+2} 3^{j+1} t$ is good.
(iii) If $P \equiv 0 \pmod 4$, $t$ is odd with all prime factors dividing $D$, and $i \ge 0$,
then $2^{i+2} t$ is good.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q = -1$. The
paper's "for all recurrences $W(a, 1)$" is read as $W(a, -1)$, the recurrences of $U(a, -1)$
(Theorem 2.5); as printed it is false: for $a = 5$, $n = 3$ and $W = U(5, 1)$ in the paper's
notation, $W_1 + W_2 + W_3 = 1 + 5 + 26 = 32$, which $3$ does not divide. The paper's condition
$a \ne 0, \pm 1, \pm 2$ in (i) is nondegeneracy.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.6
(`integers-2024-A36-cor-2-6`). -/
public theorem mem_lucasAverageSet_of_q_eq_one (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) :
    (∀ t : ℕ, 1 < t → Odd t → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p - 2) →
      t ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params t) ∧
    (∀ t : ℕ, Odd t → t ≠ 1 → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → 5 ≤ ℓ) →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 - 4) → ∀ i j : ℕ,
      ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) →
        2 ^ (i + 1) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
        lucasAllAveragesIntegral params (2 ^ (i + 1) * 3 ^ (j + 1) * t)) ∧
      (params.p ≡ 3 [ZMOD 6] →
        2 ^ (i + 2) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
        lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ (j + 1) * t)) ∧
      (params.p ≡ 0 [ZMOD 12] →
        2 ^ (i + 2) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
        lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ (j + 1) * t))) ∧
    ∀ t : ℕ, Odd t → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 - 4) → ∀ i : ℕ,
      params.p ≡ 0 [ZMOD 4] →
      2 ^ (i + 2) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * t) := by
  obtain ⟨h1, h2, h3⟩ := mem_lucasAverageSet_of_q_eq_one_of_dvd_discr params hq hnd
  exact ⟨fun t _ htodd htP => h1 t htodd htP, fun t htodd _ _ htD i j => h2 t htodd htD i j, h3⟩
end QEqOne


section QEqNegOne

variable (params : LucasSequenceParams)

-- With `Q = -1` and `P ≠ 0`, the pair is nondegenerate: if `α / β` is a root of unity, then
-- `|α| = |β| = 1` and `α β = -1` force `β = -conj α`, so `P = α + β` has real part `0`.
private theorem isNondegenerateLucasPair_of_q_eq_neg_one (hq : params.q = -1)
    (hP : params.p ≠ 0) : IsNondegenerateLucasPair params.p params.q := by
  refine ⟨by rw [hq]; norm_num, fun α β hs hm hf => ?_⟩
  rw [hq] at hm
  push_cast at hm
  have hα : α ≠ 0 := by
    rintro rfl
    simp at hm
  have hβ : β ≠ 0 := by
    rintro rfl
    simp at hm
  have hn := hf.norm_eq_one
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hβ)] at hn
  have hprod : ‖α‖ * ‖β‖ = 1 := by
    rw [← norm_mul, hm]
    simp
  have hα1 : ‖α‖ = 1 := by
    rw [← hn] at hprod
    nlinarith [norm_nonneg α]
  have hconj : α * (starRingEnd ℂ) α = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα1]
    simp
  have hβeq : β = -(starRingEnd ℂ) α := by
    have h : α * (β + (starRingEnd ℂ) α) = 0 := by
      rw [mul_add, hm, hconj]
      ring
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hα
    · linear_combination h'
  have hre := congrArg Complex.re hs
  rw [hβeq] at hre
  simp at hre
  exact hP (by exact_mod_cast hre.symm)

-- With `Q = -1` and an odd `m ∣ P ^ 2 + 4`, put `r = P / 2` modulo `m`: then `r ^ 2 = -1` and
-- `U k ≡ k r ^ (k - 1) (mod m)`, so `π(m) ∣ 4 m`.
private theorem lucasUPeriod_dvd_of_dvd_discr_of_q_eq_neg_one (hq : params.q = -1) (m : ℕ)
    (hm : 0 < m) (hodd : Odd m) (hmD : (m : ℤ) ∣ params.p ^ 2 + 4) :
    lucasUPeriod params m ∣ 4 * m := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hodd
  have hu : ((ZMod.unitOfCoprime 2 hcop : (ZMod m)ˣ) : ZMod m) = 2 := by
    rw [ZMod.coe_unitOfCoprime]
    norm_num
  set v : ZMod m := (((ZMod.unitOfCoprime 2 hcop)⁻¹ : (ZMod m)ˣ) : ZMod m) with hv
  have h2v : 2 * v = 1 := by
    rw [hv, ← hu, Units.mul_inv]
  set r : ZMod m := (params.p : ZMod m) * v with hr
  have hD0 : ((params.p ^ 2 + 4 : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hmD
  push_cast at hD0
  have hP : (params.p : ZMod m) = 2 * r := by
    rw [hr, ← mul_assoc, mul_comm 2, mul_assoc, h2v, mul_one]
  have hr2 : r ^ 2 = -1 := by
    rw [hr]
    linear_combination v ^ 2 * hD0 - (2 * v + 1) * h2v
  have hQ : (params.q : ZMod m) = r ^ 2 := by
    rw [hq, hr2]
    push_cast
    ring
  have hU := lucasU_succ_eq_of_double_root params (R := ZMod m) r hP hQ
  have h0 : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
  obtain ⟨k, hk⟩ : ∃ k, 4 * m = k + 1 := ⟨4 * m - 1, by omega⟩
  have hk' : (k : ZMod m) + 1 = 0 := by
    have h := congrArg (fun x : ℕ => (x : ZMod m)) hk
    push_cast at h
    rw [← h, h0, mul_zero]
  refine lucasUPeriod_dvd_of_zmod params _ _ ?_ ?_
  · rw [hk, hU k, hk', zero_mul]
  · rw [hk, hU (k + 1)]
    push_cast
    rw [hk', zero_add, one_mul, ← hk, pow_mul, show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]
    norm_num

-- With `Q = -1` and `3 ∤ P`, `P ^ 2 ≡ 1 (mod 3)` gives `U (n + 4) ≡ -U n (mod 3)`, so `π(3) ∣ 8`.
private theorem lucasUPeriod_three_dvd_eight (hq : params.q = -1) (h3 : ¬ (3 : ℤ) ∣ params.p) :
    lucasUPeriod params 3 ∣ 8 := by
  have hx : (params.p : ZMod 3) ^ 2 = 1 := by
    have hne : (params.p : ZMod 3) ≠ 0 := fun h =>
      h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
    have key : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
    exact key _ hne
  have e (n : ℕ) : (lucasU params (n + 2) : ZMod 3) =
      (params.p : ZMod 3) * lucasU params (n + 1) + lucasU params n := by
    rw [lucasU_add_two, hq]
    push_cast
    ring
  have h3z : (3 : ZMod 3) = 0 := by decide
  have h4 (n : ℕ) : (lucasU params (n + 4) : ZMod 3) = -lucasU params n := by
    have E2 := e (n + 2)
    have E1 := e (n + 1)
    have E0 := e n
    rw [show n + 2 + 2 = n + 4 from rfl, show n + 2 + 1 = n + 3 from rfl] at E2
    rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at E1
    linear_combination E2 + (params.p : ZMod 3) * E1 + ((params.p : ZMod 3) ^ 2 + 1) * E0 +
      ((lucasU params n : ZMod 3) + (params.p : ZMod 3) * lucasU params (n + 1)) * hx +
      ((lucasU params n : ZMod 3) + (params.p : ZMod 3) * lucasU params (n + 1)) * h3z
  refine lucasUPeriod_dvd_of_zmod params 3 8 ?_ ?_
  · rw [show 8 = 4 + 4 from rfl, h4, show 4 = 0 + 4 from rfl, h4]
    simp [lucasU_zero]
  · rw [show 8 + 1 = 5 + 4 from rfl, h4, show 5 = 1 + 4 from rfl, h4]
    simp [lucasU_one]

-- With `Q = -1` and `3 ∣ P`, `U = 0, 1, 0, 1, …` modulo `3`, so `π(3) ∣ 2`.
private theorem lucasUPeriod_three_dvd_two (hq : params.q = -1) (h3 : (3 : ℤ) ∣ params.p) :
    lucasUPeriod params 3 ∣ 2 := by
  have h2 : lucasU params 2 = params.p := by simp [lucasU_add_two, lucasU_zero, lucasU_one]
  have h3' : lucasU params 3 = params.p ^ 2 + 1 := by
    rw [show 3 = 1 + 2 from rfl, lucasU_add_two, show 1 + 1 = 2 from rfl, h2, lucasU_one, hq]
    ring
  refine (lucasUPeriod_dvd_iff params 3 2).mpr ⟨?_, ?_⟩
  · rw [h2]
    exact_mod_cast h3
  · rw [show 2 + 1 = 3 from rfl, h3', add_sub_cancel_right, pow_two]
    exact_mod_cast dvd_mul_of_dvd_left h3 _

-- With `Q = -1` and `3 ∣ P`, `3 ^ k` divides every sum of `n` terms when `2 ∣ n` and `3 ^ k ∣ n`:
-- `π(3) ∣ 2`, and the blocks argument adds one power of `3` each time the length triples.
private theorem three_pow_dvd_sum_of_three_dvd_p (hq : params.q = -1) (h3 : (3 : ℤ) ∣ params.p)
    (n k : ℕ) (hn2 : 2 ∣ n) (hk : 3 ^ k ∣ n) (w : ℕ → ℤ)
    (hw : ∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) :
    ((3 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i := by
  obtain ⟨c, rfl⟩ := hk
  have hc2 : 2 ∣ c :=
    (Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hn2
  have hper := lucasUPeriod_three_dvd_two params hq h3
  have key : ∀ a : ℕ, ∀ w : ℕ → ℤ, (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      ((3 ^ a : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 (3 ^ a * c), w i := by
    intro a
    induction a with
    | zero =>
      intro w hw
      simp
    | succ a ih =>
      intro w hw
      have h := mul_dvd_sum_Icc_mul params 3 (3 ^ a * c)
        (hper.trans (hc2.trans (dvd_mul_left c _))) _ ih w hw
      rw [show 3 ^ (a + 1) * c = 3 * (3 ^ a * c) by ring]
      push_cast at h ⊢
      rwa [pow_succ, mul_comm]
  exact key k w hw

-- For `Q = -1`, `m ∈ S(U)` with `4 ∣ m` times a `t` whose prime factors are at least `5` and
-- divide `P ^ 2 + 4` lies in `S(U)`.
private theorem mul_mem_lucasPeriodSet_of_q_eq_neg_one (hq : params.q = -1) (m t : ℕ)
    (hm : m ∈ lucasPeriodSet params) (hm4 : 4 ∣ m) (ht : 0 < t)
    (ht5 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → 5 ≤ ℓ)
    (htD : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 + 4) :
    t * m ∈ lucasPeriodSet params := by
  refine mul_mem_lucasPeriodSet_of_prime_periods params m hm t ht
    (by rw [hq]; exact isCoprime_one_right.neg_right) fun ℓ hℓ hℓt => ?_
  have hodd : Odd ℓ := hℓ.odd_of_ne_two (by have := ht5 ℓ hℓ hℓt; omega)
  obtain ⟨c, rfl⟩ := hm4
  exact (lucasUPeriod_dvd_of_dvd_discr_of_q_eq_neg_one params hq ℓ hℓ.pos hodd
    (htD ℓ hℓ hℓt)).trans ⟨c, by ring⟩

-- For `Q = -1` and `P ≠ 0`, a member `n` of the period set with a divisor `t` whose prime factors
-- are at least `5` and divide `P ^ 2 + 4` lies in `S'(U)` and has integral averages, when every
-- prime power of `n` coprime to `t` divides every sum of `n` terms: the prime factors of `t` do
-- not divide `P = P - Q - 1`.
private theorem mem_lucasAverageSet_of_q_eq_neg_one_aux (hq : params.q = -1) (hP0 : params.p ≠ 0)
    (n t : ℕ) (hn : n ∈ lucasPeriodSet params) (ht5 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → 5 ≤ ℓ)
    (htD : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 + 4)
    (hrest : ∀ p k : ℕ, p.Prime → ¬ p ∣ t → p ^ k ∣ n → ∀ w : ℕ → ℤ,
      (∀ k, w (k + 2) = params.p * w (k + 1) - params.q * w k) →
      ((p ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, w i) :
    n ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params n := by
  have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
    rw [hq]
    nlinarith [sq_nonneg params.p]
  have hd : params.p - params.q - 1 ≠ 0 := by
    rw [hq]
    intro h
    exact hP0 (by linarith)
  refine mem_lucasAverageSet_of_prime_pow params n hn fun p k hp hpk w hw => ?_
  by_cases hpt : p ∣ t
  · refine prime_pow_dvd_sum_of_not_dvd params hD hd n hn p k hp ?_ hpk w hw
    rw [hq, show params.p - -1 - 1 = params.p by ring]
    intro hpP
    have h4 : (p : ℤ) ∣ 4 := by
      have h := htD p hp hpt
      rw [show (4 : ℤ) = params.p ^ 2 + 4 - params.p * params.p by ring]
      exact dvd_sub h (dvd_mul_of_dvd_left hpP _)
    have := Int.le_of_dvd (by norm_num) h4
    have := ht5 p hp hpt
    omega
  · exact hrest p k hp hpt hpk w hw

-- For `Q = -1` and `P ≠ 0`, `m ∈ S'(U)` with `4 ∣ m` times a `t ≠ 0` whose prime factors are at
-- least `5` and divide `P ^ 2 + 4` lies in `S'(U)` and has integral averages.
private theorem mul_mem_lucasAverageSet_of_q_eq_neg_one (hq : params.q = -1) (hP0 : params.p ≠ 0)
    (m t : ℕ) (hm : m ∈ lucasAverageSet params) (hm4 : 4 ∣ m) (ht : 0 < t)
    (ht5 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → 5 ≤ ℓ)
    (htD : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 + 4) :
    m * t ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params (m * t) := by
  have hn : m * t ∈ lucasPeriodSet params := by
    rw [Nat.mul_comm]
    exact mul_mem_lucasPeriodSet_of_q_eq_neg_one params hq m t hm.1 hm4 ht ht5 htD
  refine mem_lucasAverageSet_of_q_eq_neg_one_aux params hq hP0 (m * t) t hn ht5 htD ?_
  intro p k hp hpt hpk w hw
  have hpk' : p ^ k ∣ m :=
    (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt)).dvd_of_dvd_mul_right hpk
  exact (Int.natCast_dvd_natCast.mpr hpk').trans
    (dvd_sum_of_mem_lucasAverageSet params m (m * t) hm (dvd_mul_right m t) w hw)

-- The exact power of `3` dividing a `P ≡ 3 (mod 6)`.
private theorem exists_three_pow_dvd_not_dvd (P : ℤ) (hP : P ≡ 3 [ZMOD 6]) :
    ∃ e : ℕ, 1 ≤ e ∧ (3 : ℤ) ^ e ∣ P ∧ ¬ (3 : ℤ) ^ (e + 1) ∣ P := by
  have h3 : (3 : ℤ) ∣ P := by
    have h : P ≡ 3 [ZMOD 3] := Int.ModEq.of_dvd (show (3 : ℤ) ∣ 6 by norm_num) hP
    exact Int.modEq_zero_iff_dvd.mp (h.trans (by decide))
  have hP0 : P.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero] at h
    rw [h] at hP
    exact absurd hP (by decide)
  have h3n : 3 ∣ P.natAbs := Int.natCast_dvd.mp h3
  refine ⟨P.natAbs.factorization 3,
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hP0).mp h3n, ?_, ?_⟩
  · rw [show (3 : ℤ) ^ P.natAbs.factorization 3 = ((3 ^ P.natAbs.factorization 3 : ℕ) : ℤ) by
      push_cast; rfl, Int.natCast_dvd]
    exact Nat.ordProj_dvd _ _
  · rw [show (3 : ℤ) ^ (P.natAbs.factorization 3 + 1) =
        ((3 ^ (P.natAbs.factorization 3 + 1) : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd]
    exact Nat.pow_succ_factorization_not_dvd hP0 Nat.prime_three

/-- **Integral averages for $U(P, -1)$, with $t = 1$ allowed.** Let $U = U(P, Q)$ be a Lucas
sequence with $Q = -1$, so that its discriminant is $D = P^2 + 4$, and let $\pi_U(n)$ be the least
period of $U$ modulo $n$. Call a natural number $n$ good if $n$ lies in the set $S'(U)$ of positive
integers $n$ coprime to $Q$ with $\pi_U(n) \mid n$ and $n \mid U_1 + \dots + U_n$, and every
integer sequence $w$ with $w_{k+2} = P w_{k+1} + w_k$ for all $k$ satisfies
$n \mid w_1 + \dots + w_n$. Let $t$ be a natural number all of whose prime factors are at least
$5$ and divide $D$, and let $i, j \ge 0$.
(i) If $P \equiv \pm 1 \pmod 6$, then $2^{i+3} 3^{j+1} t$ is good.
(ii) If $P \equiv 3 \pmod 6$, then $2^{i+1} 3^{j+1}$ and $2^{i+2} 3^{j+1} t$ are good.
(iii) If $P \equiv \pm 2 \pmod{12}$, then $2^{i+2} t$ and $2^{i+3} 3^{j+1} t$ are good.
(iv) If $P \equiv 6 \pmod{12}$, then $2^{i+2} 3^j t$ is good.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q = 1$, and
the paper's $q$ is $t$. The paper's condition $Q(q) \ge 5$ on the least prime factor $Q(q)$ of
$q$ holds for $q = 1$ by its convention $Q(1) = \infty$, so $t = 1$ is included. The paper's
conditions $n > 1$ and $\operatorname{rad}(n) \mid 6 D$ follow from the displayed forms.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.5
(`integers-2024-A36-cor-2-5`). -/
public theorem mem_lucasAverageSet_of_q_eq_neg_one_of_dvd_discr (params : LucasSequenceParams)
    (hq : params.q = -1) (t : ℕ) (ht5 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → 5 ≤ ℓ)
    (htD : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 + 4) (i j : ℕ) :
    ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) →
      2 ^ (i + 3) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 3) * 3 ^ (j + 1) * t)) ∧
    (params.p ≡ 3 [ZMOD 6] →
      2 ^ (i + 1) * 3 ^ (j + 1) ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 1) * 3 ^ (j + 1)) ∧
      2 ^ (i + 2) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ (j + 1) * t)) ∧
    ((params.p ≡ 2 [ZMOD 12] ∨ params.p ≡ -2 [ZMOD 12]) →
      2 ^ (i + 2) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * t) ∧
      2 ^ (i + 3) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 3) * 3 ^ (j + 1) * t)) ∧
    (params.p ≡ 6 [ZMOD 12] →
      2 ^ (i + 2) * 3 ^ j * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ j * t)) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    have := ht5 2 Nat.prime_two (dvd_zero 2)
    omega
  have hq1 : -params.q ≡ 1 [ZMOD 6] := by rw [hq, neg_neg]
  have hq4 : -params.q ≡ 1 [ZMOD 4] := by rw [hq, neg_neg]
  have hpow2 : ∀ a : ℕ, 2 ≤ a → 4 ∣ 2 ^ a := fun a ha => by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact pow_dvd_pow 2 ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i): `P ≡ ±1 (mod 6)`
    intro hP6
    have hP0 : params.p ≠ 0 := by
      rintro h
      rw [h] at hP6
      rcases hP6 with h' | h' <;> exact absurd h' (by decide)
    have hnd := isNondegenerateLucasPair_of_q_eq_neg_one params hq hP0
    obtain ⟨hmem, havg⟩ := (mem_lucasPeriodSet_of_two_three_smooth params hnd
      (by rw [hq]; intro h; exact hP0 (by linarith))).1 hP6 hq1 _ (Or.inr ⟨i, j, rfl⟩)
    exact mul_mem_lucasAverageSet_of_q_eq_neg_one params hq hP0 _ t
      ⟨hmem, havg _ (lucasU_add_two params)⟩
      (Dvd.dvd.mul_right (hpow2 _ (by omega)) _) (Nat.pos_of_ne_zero ht0) ht5 htD
  · -- (ii): `P ≡ 3 (mod 6)`
    intro hP3
    obtain ⟨e, he1, he, hne⟩ := exists_three_pow_dvd_not_dvd params.p hP3
    have hP0 : params.p ≠ 0 := by
      rintro h
      rw [h] at hP3
      exact absurd hP3 (by decide)
    have hnd := isNondegenerateLucasPair_of_q_eq_neg_one params hq hP0
    have hsm := (mem_lucasPeriodSet_of_two_three_smooth params hnd
      (by rw [hq]; intro h; exact hP0 (by linarith))).2.2.2 e he1 hP3 he hne
      (by rw [hq, neg_neg])
    obtain ⟨hmem₁, havg₁⟩ := hsm _ (Or.inr ⟨i, j, rfl⟩)
    obtain ⟨hmem₂, havg₂⟩ := hsm (2 ^ (i + 2) * 3 ^ (j + 1)) (Or.inr ⟨i + 1, j, rfl⟩)
    refine ⟨⟨hmem₁, havg₁ _ (lucasU_add_two params)⟩, havg₁, ?_⟩
    exact mul_mem_lucasAverageSet_of_q_eq_neg_one params hq hP0 _ t
      ⟨hmem₂, havg₂ _ (lucasU_add_two params)⟩
      (Dvd.dvd.mul_right (hpow2 _ (by omega)) _) (Nat.pos_of_ne_zero ht0) ht5 htD
  · -- (iii): `P ≡ ±2 (mod 12)`
    intro hP12
    have hP4 : params.p ≡ 2 [ZMOD 4] := by
      rcases hP12 with h | h
      · exact Int.ModEq.of_dvd (show (4 : ℤ) ∣ 12 by norm_num) h
      · exact (Int.ModEq.of_dvd (show (4 : ℤ) ∣ 12 by norm_num) h).trans (by decide)
    have h3P : ¬ (3 : ℤ) ∣ params.p := by
      intro h
      have h3 := Int.emod_emod_of_dvd params.p (show (3 : ℤ) ∣ 12 by norm_num)
      rcases hP12 with h' | h' <;> unfold Int.ModEq at h' <;> omega
    have hP0 : params.p ≠ 0 := fun h => h3P (by rw [h]; exact dvd_zero 3)
    have hnd := isNondegenerateLucasPair_of_q_eq_neg_one params hq hP0
    have h2pow := lucasAverageSet_two_pow_of_p_two_mod_four params hnd hP4 hq4
    have hpowS' : ∀ a : ℕ, 2 ≤ a → 2 ^ a ∈ lucasAverageSet params := fun a ha =>
      ((h2pow.2.2.2.2 a ha).1).1.2
    have hfirst := mul_mem_lucasAverageSet_of_q_eq_neg_one params hq hP0 _ t
      (hpowS' (i + 2) (by omega)) (hpow2 _ (by omega)) (Nat.pos_of_ne_zero ht0) ht5 htD
    refine ⟨hfirst.1, hfirst.2, ?_⟩
    · -- `2 ^ (i + 3) * 3 ^ (j + 1) ∈ S'(U)`: the prime `3` does not divide `P = P - Q - 1`
      have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
        rw [hq]
        nlinarith [sq_nonneg params.p]
      have hd : params.p - params.q - 1 ≠ 0 := by
        rw [hq]
        intro h
        exact hP0 (by linarith)
      have hmS : 3 ^ (j + 1) * 2 ^ (i + 3) ∈ lucasPeriodSet params :=
        mul_mem_lucasPeriodSet_of_prime_periods params _ (hpowS' (i + 3) (by omega)).1 _
          (by positivity) (by rw [hq]; exact isCoprime_one_right.neg_right) fun ℓ hℓ h => by
            obtain rfl : ℓ = 3 :=
              (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h)
            exact (lucasUPeriod_three_dvd_eight params hq h3P).trans
              (Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega : 3 ≤ i + 3)) 3)
      rw [Nat.mul_comm] at hmS
      have hm : 2 ^ (i + 3) * 3 ^ (j + 1) ∈ lucasAverageSet params := by
        refine (mem_lucasAverageSet_of_prime_pow params _ hmS fun p k hp hpk w hw => ?_).1
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        by_cases hp3 : p = 3
        · subst hp3
          refine prime_pow_dvd_sum_of_not_dvd params hD hd _ hmS 3 k Nat.prime_three ?_ hpk w hw
          rwa [hq, show params.p - -1 - 1 = params.p by ring]
        · have hcop : Nat.Coprime (p ^ k) (3 ^ (j + 1)) :=
            Nat.Coprime.pow_left k (((Nat.coprime_primes hp Nat.prime_three).mpr hp3).pow_right
              (j + 1))
          exact (Int.natCast_dvd_natCast.mpr (hcop.dvd_of_dvd_mul_right hpk)).trans
            (dvd_sum_of_mem_lucasAverageSet params _ _ (hpowS' (i + 3) (by omega))
              (dvd_mul_right _ _) w hw)
      exact mul_mem_lucasAverageSet_of_q_eq_neg_one params hq hP0 _ t hm
        (Dvd.dvd.mul_right (hpow2 _ (by omega)) _) (Nat.pos_of_ne_zero ht0) ht5 htD
  · -- (iv): `P ≡ 6 (mod 12)`
    intro hP12
    have hP4 : params.p ≡ 2 [ZMOD 4] :=
      (Int.ModEq.of_dvd (show (4 : ℤ) ∣ 12 by norm_num) hP12).trans (by decide)
    have h3P : (3 : ℤ) ∣ params.p := by
      have h : params.p ≡ 6 [ZMOD 3] := Int.ModEq.of_dvd (show (3 : ℤ) ∣ 12 by norm_num) hP12
      exact Int.modEq_zero_iff_dvd.mp (h.trans (by decide))
    have hP0 : params.p ≠ 0 := by
      rintro h
      rw [h] at hP12
      exact absurd hP12 (by decide)
    have hnd := isNondegenerateLucasPair_of_q_eq_neg_one params hq hP0
    have hm : 2 ^ (i + 2) ∈ lucasAverageSet params :=
      (((lucasAverageSet_two_pow_of_p_two_mod_four params hnd hP4 hq4).2.2.2.2 (i + 2)
        (by omega)).1).1.2
    have hn : (3 ^ j * t) * 2 ^ (i + 2) ∈ lucasPeriodSet params := by
      refine mul_mem_lucasPeriodSet_of_prime_periods params _ hm.1 _ (by positivity)
        (by rw [hq]; exact isCoprime_one_right.neg_right) fun ℓ hℓ h => ?_
      rcases (Nat.Prime.dvd_mul hℓ).mp h with h' | h'
      · obtain rfl : ℓ = 3 :=
          (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp (hℓ.dvd_of_dvd_pow h')
        exact (lucasUPeriod_three_dvd_two params hq h3P).trans
          (Dvd.dvd.mul_left ((dvd_pow_self 2 (by omega)).trans (dvd_refl _)) 3)
      · have hodd : Odd ℓ := hℓ.odd_of_ne_two (by have := ht5 ℓ hℓ h'; omega)
        exact (lucasUPeriod_dvd_of_dvd_discr_of_q_eq_neg_one params hq ℓ hℓ.pos hodd
          (htD ℓ hℓ h')).trans ((dvd_of_eq (Nat.mul_comm 4 ℓ)).trans
            (Nat.mul_dvd_mul_left ℓ (hpow2 (i + 2) (by omega))))
    rw [show 3 ^ j * t * 2 ^ (i + 2) = 2 ^ (i + 2) * 3 ^ j * t by ring] at hn
    refine mem_lucasAverageSet_of_q_eq_neg_one_aux params hq hP0 _ t hn ht5 htD ?_
    intro p k hp hpt hpk w hw
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    by_cases hp3 : p = 3
    · subst hp3
      exact three_pow_dvd_sum_of_three_dvd_p params hq h3P _ k
        (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _) hpk w hw
    · have hcop : Nat.Coprime (p ^ k) (3 ^ j * t) :=
        Nat.Coprime.pow_left k (Nat.Coprime.mul_right
          (((Nat.coprime_primes hp Nat.prime_three).mpr hp3).pow_right j)
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpt))
      have hpk' : p ^ k ∣ 2 ^ (i + 2) := by
        rw [Nat.mul_assoc] at hpk
        exact hcop.dvd_of_dvd_mul_right hpk
      exact (Int.natCast_dvd_natCast.mpr hpk').trans
        (dvd_sum_of_mem_lucasAverageSet params _ _ hm
          (by rw [Nat.mul_assoc]; exact dvd_mul_right _ _) w hw)

-- The hypothesis `ht1 : t ≠ 1` keeps the statement of the wanted declaration; the proof does
-- not use it, and `mem_lucasAverageSet_of_q_eq_neg_one_of_dvd_discr` also covers `t = 1`.
set_option linter.unusedVariables false in
/-- **Integral averages for $U(P, -1)$.** Let $U = U(P, Q)$ be a Lucas sequence with $Q = -1$,
so that its discriminant is $D = P^2 + 4$, and let $\pi_U(n)$ be the least period of $U$ modulo
$n$. Call a natural number $n$ good if $n$ lies in the set $S'(U)$ of positive integers $n$
coprime to $Q$ with $\pi_U(n) \mid n$ and $n \mid U_1 + \dots + U_n$, and every integer sequence
$w$ with $w_{k+2} = P w_{k+1} + w_k$ for all $k$ satisfies $n \mid w_1 + \dots + w_n$. Let
$t \ne 1$ be a natural number all of whose prime factors are at least $5$ and divide $D$, and let
$i, j \ge 0$.
(i) If $P \equiv \pm 1 \pmod 6$, then $2^{i+3} 3^{j+1} t$ is good.
(ii) If $P \equiv 3 \pmod 6$, then $2^{i+1} 3^{j+1}$ and $2^{i+2} 3^{j+1} t$ are good.
(iii) If $P \equiv \pm 2 \pmod{12}$, then $2^{i+2} t$ and $2^{i+3} 3^{j+1} t$ are good.
(iv) If $P \equiv 6 \pmod{12}$, then $2^{i+2} 3^j t$ is good.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q = 1$, and
the paper's $q$ is $t$. The paper's conditions $n > 1$ and $\operatorname{rad}(n) \mid 6 D$
follow from the displayed forms.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Corollary 2.5
(`integers-2024-A36-cor-2-5`). -/
@[nolint unusedArguments]
public theorem mem_lucasAverageSet_of_q_eq_neg_one (params : LucasSequenceParams)
    (hq : params.q = -1) (t : ℕ) (ht1 : t ≠ 1) (ht5 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → 5 ≤ ℓ)
    (htD : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ t → (ℓ : ℤ) ∣ params.p ^ 2 + 4) (i j : ℕ) :
    ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) →
      2 ^ (i + 3) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 3) * 3 ^ (j + 1) * t)) ∧
    (params.p ≡ 3 [ZMOD 6] →
      2 ^ (i + 1) * 3 ^ (j + 1) ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 1) * 3 ^ (j + 1)) ∧
      2 ^ (i + 2) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ (j + 1) * t)) ∧
    ((params.p ≡ 2 [ZMOD 12] ∨ params.p ≡ -2 [ZMOD 12]) →
      2 ^ (i + 2) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * t) ∧
      2 ^ (i + 3) * 3 ^ (j + 1) * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 3) * 3 ^ (j + 1) * t)) ∧
    (params.p ≡ 6 [ZMOD 12] →
      2 ^ (i + 2) * 3 ^ j * t ∈ lucasAverageSet params ∧
      lucasAllAveragesIntegral params (2 ^ (i + 2) * 3 ^ j * t)) :=
  mem_lucasAverageSet_of_q_eq_neg_one_of_dvd_discr params hq t ht5 htD i j

end QEqNegOne

end MetaMathlibExt
