/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ZagierNumber
public import MathlibExt.NumberTheory.ArithmeticFunction.BinomialPowerRealizability
public import MathlibExt.NumberTheory.RealizableCombinatorialSequencesNotIsAlmostRealizableSeqCatalanMotzkinSchroder
import MathlibExt.NumberTheory.RealizableCombinatorialSequencesDoldRealizableEvenBinomialTypeSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.NormNum

/-!
# Realizability of Domb-type sums

For the Dold congruences, match indices $j$ with $pj$. The factor $\binom{pn}{pj}$ supplies
any powers of $p$ missing from the congruences for the two central binomial coefficients.
For nonnegativity, Pascal's recurrence gives at least twofold growth, even when both
central binomial factors have exponent zero.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The zero sequence is almost realizable.** The constant sequence $a(n) = 0$ is almost
realizable.

It is realized by the self-map of the empty set, with multiplier $m = 1$.

Source: Geng-Rui Zhang, *Realizability of Some Combinatorial Sequences*, Journal of Integer
Sequences 27 (2024), Article 24.3.3, Definition 3. -/
theorem isAlmostRealizableSeq_zero : IsAlmostRealizableSeq fun _ => 0 :=
  ⟨1, one_pos, fun n _ => by simp⟩

/-- **Binomial-power sequences are almost realizable.** For all natural numbers $r \ge 1$ and $s$,
the binomial-power sequence $n \mapsto \sum_{k=0}^{n} \binom{n}{k}^r \binom{n+k}{k}^s$ is almost
realizable.

Every Dold realizable sequence is almost realizable (take the multiplier $m = 1$), and the
binomial-power sequences are Dold realizable.

Source: Geng-Rui Zhang, *Realizability of Some Combinatorial Sequences*, Journal of Integer
Sequences 27 (2024), Article 24.3.3, Definition 3 and Theorem 13. -/
theorem isAlmostRealizableSeq_binomialPowerSeq (r s : ℕ) (hr : 0 < r) :
    IsAlmostRealizableSeq fun n => binomialPowerSeq r s n :=
  ⟨1, one_pos, by simpa using binomial_power_sequence_dold_realizable r s hr⟩

open Finset

private def dombTerm (r s t n k : ℕ) : ℕ :=
  n.choose k ^ r * Nat.centralBinom k ^ s * Nat.centralBinom (n - k) ^ t

private lemma dombTypeSum_double (r s t n : ℕ) (hr : 1 ≤ r) :
    2 * dombTypeSum n r s t ≤ dombTypeSum (n + 1) r s t := by
  let f := dombTerm r s t
  have hmono := Nat.centralBinom_strictMono.monotone
  have hzero : f n 0 ≤ f (n + 1) 0 := by
    simp only [f, dombTerm, Nat.choose_zero_right, Nat.sub_zero]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hmono n.le_succ) _)
  have hlast : f n (n + 1) = 0 := by
    simp [f, dombTerm, zero_pow (by omega : r ≠ 0)]
  have hstep (k : ℕ) : f n k + f n (k + 1) ≤ f (n + 1) (k + 1) := by
    simp only [f, dombTerm, Nat.choose_succ_succ', Nat.add_sub_add_right]
    calc
      _ ≤ n.choose k ^ r * Nat.centralBinom (k + 1) ^ s * Nat.centralBinom (n - k) ^ t +
          n.choose (k + 1) ^ r * Nat.centralBinom (k + 1) ^ s * Nat.centralBinom (n - k) ^ t :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (hmono k.le_succ) _)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hmono (by omega)) _))
      _ ≤ _ := by
        rw [← add_mul, ← add_mul]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) (by omega)))
  change 2 * ∑ k ∈ range (n + 1), f n k ≤ ∑ k ∈ range (n + 1 + 1), f (n + 1) k
  rw [sum_range_succ' (f (n + 1))]
  calc
    _ = (∑ k ∈ range (n + 1), (f n k + f n (k + 1))) + f n 0 := by
      rw [sum_add_distrib, add_assoc, ← sum_range_succ', sum_range_succ (f n) (n + 1),
        hlast, add_zero, two_mul]
    _ ≤ _ := Nat.add_le_add (sum_le_sum fun k _ => hstep k) hzero

private lemma dombTerm_modEq (r s t : ℕ) (hr : 1 ≤ r) {p m n j : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hd : p ^ m ∣ p * n) :
    dombTerm r s t (p * n) (p * j) ≡ dombTerm r s t n j [MOD p ^ m] := by
  have hA : (p * n).choose (p * j) ≡ n.choose j [MOD p ^ m] := by
    by_cases h : j = n
    · rw [h, Nat.choose_self, Nat.choose_self]
    rw [← Int.natCast_modEq_iff, Nat.cast_pow]
    exact choose_mul_modEq hp hn h (.inl hd)
  -- Split the modulus into a part dividing both central indices and a part dividing A.
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul
    (hd.trans (dvd_mul_choose (p * n) (p * j)))
  have had : a ∣ p ^ m := hab ▸ dvd_mul_right a b
  obtain ⟨e, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp had
  have hC (k : ℕ) (hk : p ^ e ∣ p * k) :
      Nat.centralBinom (p * k) ≡ Nat.centralBinom k [MOD p ^ e] := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [mul_zero]
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
      mul_left_comm 2 p, ← Int.natCast_modEq_iff, Nat.cast_pow]
    exact choose_mul_modEq hp (by omega) (by omega)
      (.inl (by rw [mul_left_comm]; exact dvd_mul_of_dvd_right hk _))
  have hdiff : p ^ e ∣ p * (n - j) := by
    rw [Nat.mul_sub]
    exact Nat.dvd_sub (had.trans hd) ha
  have hBC := ((hC j ha).pow s).mul ((hC (n - j) hdiff).pow t)
  unfold dombTerm
  rw [← Nat.mul_sub, mul_assoc, mul_assoc (n.choose j ^ r)]
  refine ((hBC.mul_left' ((p * n).choose (p * j) ^ r)).of_dvd ?_).trans
    ((hA.pow r).mul_right _)
  rw [hab, mul_comm]
  exact mul_dvd_mul_right (dvd_pow hb (by omega : r ≠ 0)) _

private lemma dombTypeSum_modEq (r s t : ℕ) (hr : 1 ≤ r) {p m n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hd : p ^ m ∣ p * n) :
    dombTypeSum (p * n) r s t ≡ dombTypeSum n r s t [MOD p ^ m] := by
  change (∑ k ∈ range (p * n + 1), dombTerm r s t (p * n) k) ≡
    ∑ j ∈ range (n + 1), dombTerm r s t n j [MOD p ^ m]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  symm
  refine sum_of_injOn (p * ·) (fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h) ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p
      (Nat.le_of_lt_succ (mem_range.mp hj))))
  · intro k hk hmiss
    have hpk : ¬ p ∣ k := by
      rintro ⟨j, rfl⟩
      have hj := Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (mem_range.mp hk)) hp.pos
      exact hmiss ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    have hdiv := ((hp.coprime_iff_not_dvd.mpr hpk).pow_left m).dvd_of_dvd_mul_left
      (hd.trans (dvd_mul_choose (p * n) k))
    rw [ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow hdiv (by omega : r ≠ 0)) _) _
  · intro j _
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (dombTerm_modEq r s t hr hp hn hd).symm

/-- **Domb-type sums are Dold realizable.** For all natural numbers $r \ge 1$, $s$ and $t$, the
integer sequence $(D(n, r, s, t))_{n \ge 0}$ of Domb-type sums
$D(n, r, s, t) = \sum_{k=0}^{n} \binom{n}{k}^r \binom{2k}{k}^s \binom{2(n-k)}{n-k}^t$ is Dold
realizable.

Source: Geng-Rui Zhang, *Realizability of Some Combinatorial Sequences*, Journal of Integer
Sequences 27 (2024), Article 24.3.3, Theorem 15 (`jis-2024-24.3.3-thm-15`). -/
theorem doldRealizable_dombTypeSum (r s t : ℕ) (hr : 1 ≤ r) :
    doldRealizable fun n => ((dombTypeSum n r s t : ℕ) : ℤ) := by
  intro n hn
  let f := fun d k => ArithmeticFunction.moebius d * (dombTypeSum k r s t : ℤ)
  rw [← Nat.sum_divisorsAntidiagonal f, Nat.sum_divisorsAntidiagonal' f]
  constructor
  · refine (prime_power_congruence_iff_dold (fun k => (dombTypeSum k r s t : ℤ))).mp ?_ n hn
    intro a m p ha hm hp
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have heq : a * p ^ (l + 1) = p * (a * p ^ l) := by rw [pow_succ', mul_left_comm]
    rw [Nat.succ_sub_one, heq, ← Nat.cast_pow, Int.natCast_modEq_iff]
    exact dombTypeSum_modEq r s t hr hp (Nat.mul_pos ha (pow_pos hp.pos _))
      (by rw [← heq]; exact dvd_mul_left _ _)
  · have h := moebius_conv_nonneg_of_geometric_growth (fun k => (dombTypeSum k r s t : ℝ))
      (fun _ _ => Nat.cast_nonneg _) 2 (by norm_num)
      (fun k _ => by exact_mod_cast dombTypeSum_double r s t k hr) n hn
    exact_mod_cast h

end

end MetaMathlibExt
