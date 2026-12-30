/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfOdd
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetTwoPowOfPTwoModFour
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodOrbitLcmTwoThree
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqNegOne
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodPrimeDvdDiscr
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicPeriodFour
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicSums
import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Period and average sets of Lucas sequences with `Q = ±1`

Let $U$ be the Lucas sequence $U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with $Q = \pm 1$
and $(P, Q)$ nondegenerate, let $S(U)$ be the set of positive integers $m$ coprime to $Q$ whose
period modulo $m$ divides $m$, and let $S'(U)$ be the set of $m \in S(U)$ with
$m \mid U_1 + \cdots + U_m$. This module proves Theorem 2.25 ($Q = 1$) of Křížek and Somer, and
their Theorem 2.24 ($Q = -1$) with part (iii) in a corrected form: every $n \ge 1$ divides an
element of $S(U)$, and the least such elements of $S(U)$ and of $S'(U)$, when the latter exist,
are related as the two theorems state, except that part (iii) of Theorem 2.24 splits on $L(n)$
modulo $4$, where $L(n)$ is the least element of $S(U)$ divisible by $n$, rather than on $n$
modulo $4$. For $P = 6$, $Q = -1$ and $n = 3$, for instance, $L(3) = 6$, and the least element of
$S'(U)$ divisible by $3$ is $12$.

## Implementation notes

For $Q = \pm 1$ the companion matrix of the recurrence is invertible modulo every prime $\ell$, so
the period $\pi(\ell)$ divides the order $(\ell^2 - 1)(\ell^2 - \ell)$ of
$\mathrm{GL}_2(\mathbb{F}_\ell)$, and $\pi(\ell^{k+1}) \mid \ell \, \pi(\ell^k)$ for $k \ge 1$.
Hence $n \prod_q (q^2 - 1)(q^2 - q)$, with $q$ running over the primes up to $\max(n, 3)$, lies in
$S(U)$, and the period orbit of $n$, all of whose terms divide it, closes. The source derives this
from Theorem 2.11 instead.

For $c \in S(U)$, Corollary 2.2 settles the prime powers of $c$ coprime to $P - Q - 1$. The odd
primes dividing $P - 2$ (for $Q = 1$) are settled by Theorem 2.19, the odd primes dividing $P$ (for
$Q = -1$) by Lemma 2.1, and the prime $2$ by Theorems 2.14 to 2.18, as in the source. For $Q = 1$
and $n > 1$, a prime factor of $6(P^2 - 4)$ dividing the least element $c$ of $S(U)$ divisible by
$n$ comes from the least prime factor $p$ of $c$: otherwise the rank of appearance of $p$ divides
both $c$ and $p \mp 1$, and its least prime factor is a prime factor of $c$ smaller than $p$. The
source argues through Theorem 4.1 instead.

## References

* [M. Křížek and L. Somer, *Period Lengths Modulo n and Average of Terms of Second Order Linear
  Recurrences* (Theorems 2.24 and 2.25)][krizek2024periodlengths]
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Periods under divisibility -/

-- This lemma and the next three restate private lemmas of
-- `LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm.lean` (`lucasUPeriod_dvd_of_dvd`,
-- `orbitTerm_dvd_of_mem_periodSet`) and `LucasPeriodAverageLucasPeriodOrbitLcmTwoThree.lean`
-- (`periodSet_gcd`, `least_periodSet_dvd`).
private theorem lucasUPeriod_dvd_of_dvd (params : LucasSequenceParams) {a b : ℕ} (hab : a ∣ b) :
    lucasUPeriod params a ∣ lucasUPeriod params b := by
  have hb := (lucasUPeriod_dvd_iff params b (lucasUPeriod params b)).mp dvd_rfl
  have hab' : (a : ℤ) ∣ b := Int.natCast_dvd_natCast.mpr hab
  exact (lucasUPeriod_dvd_iff params a _).mpr ⟨hab'.trans hb.1, hab'.trans hb.2⟩

private theorem lucasUPeriod_iterate_dvd (params : LucasSequenceParams) {n x : ℕ}
    (hx : x ∈ lucasPeriodSet params) (hnx : n ∣ x) (i : ℕ) :
    (lucasUPeriod params)^[i] n ∣ x := by
  induction i with
  | zero => simpa using hnx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (lucasUPeriod_dvd_of_dvd params ih).trans hx.2.2

-- The period set is closed under `gcd`, so a least element of `S(U)` divisible by `n` divides
-- every element of `S(U)` divisible by `n`.
private theorem gcd_mem_lucasPeriodSet (params : LucasSequenceParams) {a b : ℕ}
    (ha : a ∈ lucasPeriodSet params) (hb : b ∈ lucasPeriodSet params) :
    Nat.gcd a b ∈ lucasPeriodSet params := by
  refine ⟨Nat.gcd_pos_of_pos_left _ ha.1, ?_, ?_⟩
  · have h := ha.2.1
    rw [Int.isCoprime_iff_gcd_eq_one] at h ⊢
    exact Nat.eq_one_of_dvd_one (h ▸ Int.gcd_dvd_gcd_of_dvd_left _
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)))
  · exact Nat.dvd_gcd ((lucasUPeriod_dvd_of_dvd params (Nat.gcd_dvd_left a b)).trans ha.2.2)
      ((lucasUPeriod_dvd_of_dvd params (Nat.gcd_dvd_right a b)).trans hb.2.2)

private theorem dvd_of_isLeast_lucasPeriodSet (params : LucasSequenceParams) {n c x : ℕ}
    (hc : IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c) (hx : x ∈ lucasPeriodSet params)
    (hnx : n ∣ x) : c ∣ x := by
  have hg : Nat.gcd c x ∈ {x | n ∣ x ∧ x ∈ lucasPeriodSet params} :=
    ⟨Nat.dvd_gcd hc.1.1 hnx, gcd_mem_lucasPeriodSet params hc.1.2 hx⟩
  have hle := hc.2 hg
  have heq : Nat.gcd c x = c :=
    le_antisymm (Nat.le_of_dvd hc.1.2.1 (Nat.gcd_dvd_left c x)) hle
  exact heq ▸ Nat.gcd_dvd_right c x

/-! ### The companion matrix -/

-- The companion matrix of the recurrence `U (n + 2) = P * U (n + 1) - Q * U n`.
private def lucasCompanion (params : LucasSequenceParams) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![params.p, -params.q; 1, 0]

private theorem lucasCompanion_pow (params : LucasSequenceParams) (n : ℕ) :
    lucasCompanion params ^ n =
      !![lucasU params (n + 1), -params.q * lucasU params n;
        lucasU params n, lucasU params (n + 1) - params.p * lucasU params n] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lucasU_one, lucasU_zero]
  | succ n ih =>
    rw [pow_succ', ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lucasCompanion, Matrix.mul_apply, Fin.sum_univ_two, lucasU_add_two] <;> ring

-- Reduction of integer matrices modulo `c`. This helper and the next two are adapted, for
-- `2 × 2` matrices, from the private `reduceMatrix`, `reduceMatrix_eq_iff` and
-- `reduceMatrix_pow_eq_one_lift` of `LucasPeriodAverageThree.lean`.
private abbrev reduceMod (c : ℕ) : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod c) :=
  (Int.castRingHom (ZMod c)).mapMatrix

private theorem reduceMod_eq_iff {c : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℤ} :
    reduceMod c A = reduceMod c B ↔ ∀ i j, (c : ℤ) ∣ (A - B) i j := by
  constructor
  · intro h i j
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mp
      (congrArg (fun C : Matrix (Fin 2) (Fin 2) (ZMod c) => C i j) h.symm)
  · intro h
    ext i j
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mpr (h i j)).symm

-- An `ℓ`-th power gains one factor `ℓ`: modulo `ℓ` every term of the geometric sum is `1`.
private theorem reduceMod_pow_eq_one_lift {ℓ k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : reduceMod (ℓ ^ k) A = 1) : reduceMod (ℓ ^ (k + 1)) (A ^ ℓ) = 1 := by
  have hAm : ∀ i j, ((ℓ ^ k : ℕ) : ℤ) ∣ (A - 1) i j :=
    reduceMod_eq_iff.mp (hA.trans (map_one _).symm)
  have hAℓ : reduceMod ℓ A = 1 := by
    rw [← map_one (reduceMod ℓ), reduceMod_eq_iff]
    exact fun i j => (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ (by omega))).trans (hAm i j)
  let G := ∑ t ∈ Finset.range ℓ, A ^ t
  have hG : reduceMod ℓ G = 0 := by
    simp only [G, map_sum, map_pow, hAℓ, one_pow, Finset.sum_const, Finset.card_range]
    ext i j
    change ℓ • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j = 0
    simp [nsmul_eq_mul]
  have hGℓ : ∀ i j, (ℓ : ℤ) ∣ G i j := by
    simpa only [map_zero, sub_zero] using reduceMod_eq_iff.mp (hG.trans (map_zero _).symm)
  rw [← map_one (reduceMod (ℓ ^ (k + 1))), reduceMod_eq_iff]
  intro i j
  rw [← mul_geom_sum, pow_succ, Nat.cast_mul, Matrix.mul_apply]
  exact Finset.dvd_sum fun t _ => mul_dvd_mul (hAm i t) (hGℓ t j)

private theorem reduceMod_lucasCompanion_pow_eq_one_iff (params : LucasSequenceParams)
    (m r : ℕ) :
    reduceMod m (lucasCompanion params ^ r) = 1 ↔ lucasUPeriod params m ∣ r := by
  rw [lucasUPeriod_dvd_iff, ← map_one (reduceMod m), reduceMod_eq_iff, lucasCompanion_pow]
  constructor
  · intro h
    exact ⟨by simpa using h 1 0, by simpa using h 0 0⟩
  · rintro ⟨h0, h1⟩ i j
    fin_cases i <;> fin_cases j
    · simpa using h1
    · simpa using h0.mul_left params.q
    · simpa using h0
    · simpa [sub_sub, add_comm] using h1.sub (h0.mul_left params.p)

/-! ### Periods modulo prime powers when `Q = ±1` -/

-- `π(ℓ ^ (k + 1)) ∣ ℓ * π(ℓ ^ k)` for `k ≥ 1`.
private theorem lucasUPeriod_pow_succ_dvd (params : LucasSequenceParams) (ℓ k : ℕ)
    (hk : 1 ≤ k) : lucasUPeriod params (ℓ ^ (k + 1)) ∣ ℓ * lucasUPeriod params (ℓ ^ k) := by
  rw [← reduceMod_lucasCompanion_pow_eq_one_iff, mul_comm, pow_mul]
  exact reduceMod_pow_eq_one_lift hk ((reduceMod_lucasCompanion_pow_eq_one_iff _ _ _).mpr dvd_rfl)

-- `π(ℓ ^ k) ∣ ℓ ^ (k - 1) * π(ℓ)` for `k ≥ 1`.
private theorem lucasUPeriod_prime_pow_dvd (params : LucasSequenceParams) (ℓ k : ℕ)
    (hk : 1 ≤ k) : lucasUPeriod params (ℓ ^ k) ∣ ℓ ^ (k - 1) * lucasUPeriod params ℓ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    refine (lucasUPeriod_pow_succ_dvd params ℓ k hk).trans ?_
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ, mul_comm (ℓ ^ (k - 1)) ℓ, mul_assoc]
    exact mul_dvd_mul_left ℓ ih

-- Over a finite field with `q` elements, the companion matrix of a recurrence with `Q = ±1` lies in
-- `GL₂`, a group of order `(q ^ 2 - 1) * (q ^ 2 - q)`.
private theorem companion_pow_card_eq_one {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (P Q : ℤ)
    (hQ : Q = 1 ∨ Q = -1) :
    !![(P : 𝔽), -(Q : 𝔽); 1, 0] ^
      ((Fintype.card 𝔽 ^ 2 - 1) * (Fintype.card 𝔽 ^ 2 - Fintype.card 𝔽)) = 1 := by
  have hA : IsUnit (!![(P : 𝔽), -(Q : 𝔽); 1, 0]).det := by
    rw [Matrix.det_fin_two_of]
    rcases hQ with rfl | rfl <;> simp
  have h := Matrix.card_GL_field (𝔽 := 𝔽) 2
  rw [Fin.prod_univ_two] at h
  have hu : (Matrix.nonsingInvUnit _ hA) ^ Nat.card (GL (Fin 2) 𝔽) = 1 := pow_card_eq_one'
  rw [h] at hu
  have h' := congrArg Units.val hu
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h'
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h'
  exact h'

-- Modulo a prime `ℓ`, `π(ℓ)` divides the order `(ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ)` of `GL₂(𝔽_ℓ)`.
private theorem lucasUPeriod_prime_dvd_card (params : LucasSequenceParams)
    (hq : params.q = 1 ∨ params.q = -1) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    lucasUPeriod params ℓ ∣ (ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have h := companion_pow_card_eq_one (𝔽 := ZMod ℓ) params.p params.q hq
  rw [ZMod.card] at h
  rw [← reduceMod_lucasCompanion_pow_eq_one_iff, map_pow]
  convert h using 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lucasCompanion]

-- The primes dividing `(q ^ 2 - 1) * (q ^ 2 - q)` for a prime `q ≤ B`, with `3 ≤ B`, are at
-- most `B`.
private theorem prime_le_of_dvd_card {B p q : ℕ} (hB : 3 ≤ B) (hp : p.Prime) (hq : q.Prime)
    (hqB : q ≤ B) (hd : p ∣ (q ^ 2 - 1) * (q ^ 2 - q)) : p ≤ B := by
  have hq1 := hq.one_lt
  have hfac : (q ^ 2 - 1) * (q ^ 2 - q) = (q - 1) * (q + 1) * (q * (q - 1)) := by
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
    zify [h1, h2, show 1 ≤ q by omega]
    ring
  rw [hfac] at hd
  rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
  · rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
    · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)
    · have hle := Nat.le_of_dvd (by omega) hd
      by_contra hpB
      have hpq : p = q + 1 := by omega
      rcases hq.eq_two_or_odd' with rfl | hodd
      · omega
      · have heven : Even p := hpq ▸ hodd.add_one
        have := (Nat.Prime.even_iff hp).mp heven
        omega
  · rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
    · exact (Nat.le_of_dvd (by omega) hd).trans hqB
    · exact (Nat.le_of_dvd (by omega) hd).trans (by omega)

-- For `Q = ±1`, every `n > 0` divides an element of `S(U)`: with `T` the primes up to `max n 3`,
-- the number `n * ∏_{q ∈ T} (q ^ 2 - 1) (q ^ 2 - q)` lies in `S(U)`. This restates the `Q = ±1`
-- clause of the wanted `exists_lucasPeriodSet_multiple` (Theorem 2.11), with another proof.
private theorem exists_dvd_mem_lucasPeriodSet (params : LucasSequenceParams)
    (hq : params.q = 1 ∨ params.q = -1) (n : ℕ) (hn : 0 < n) :
    ∃ m, n ∣ m ∧ m ∈ lucasPeriodSet params := by
  set B := max n 3 with hB
  set T := (Finset.range (B + 1)).filter Nat.Prime
  set G := ∏ q ∈ T, (q ^ 2 - 1) * (q ^ 2 - q)
  have hcard_pos : ∀ q, q.Prime → 0 < (q ^ 2 - 1) * (q ^ 2 - q) := by
    intro q hq
    have := hq.two_le
    apply Nat.mul_pos <;> apply Nat.sub_pos_of_lt
    · nlinarith
    · nlinarith
  have hG : 0 < G := Finset.prod_pos fun q hq => hcard_pos q (Finset.mem_filter.mp hq).2
  have hm : 0 < n * G := Nat.mul_pos hn hG
  -- every prime dividing `n * G` is at most `B`
  have hprimes : ∀ p, p.Prime → p ∣ n * G → p ≤ B := by
    intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
    · exact (Nat.le_of_dvd hn hd).trans (le_max_left _ _)
    · obtain ⟨q, hqT, hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
      have hqT' := Finset.mem_filter.mp hqT
      exact prime_le_of_dvd_card (le_max_right _ _) hp hqT'.2
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hqT'.1)) hdq
  refine ⟨n * G, dvd_mul_right _ _, hm, by
    rcases hq with hq | hq <;> rw [hq]
    exacts [isCoprime_one_right, isCoprime_one_right.neg_right], ?_⟩
  suffices h : ∀ p k : ℕ, p.Prime → p ^ k ∣ n * G → lucasUPeriod params (p ^ k) ∣ n * G by
    rw [lucasUPeriod_dvd_iff]
    constructor <;> refine Int.natCast_dvd.mpr
      ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk => Int.natCast_dvd.mp ?_)
    · exact ((lucasUPeriod_dvd_iff params _ _).mp (h p k hp hpk)).1
    · exact ((lucasUPeriod_dvd_iff params _ _).mp (h p k hp hpk)).2
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero]
    exact (lucasUPeriod_dvd_iff params 1 _).mpr ⟨by simp, by simp⟩
  have hpdvd : p ∣ n * G := (dvd_pow_self p hk.ne').trans hpk
  have hpT : p ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hprimes p hp hpdvd)), hp⟩
  have hcardG : (p ^ 2 - 1) * (p ^ 2 - p) ∣ G := Finset.dvd_prod_of_mem _ hpT
  have hp1 := hp.one_lt
  have hsplit : p ^ (k - 1) * ((p ^ 2 - 1) * (p ^ 2 - p)) = p ^ k * ((p ^ 2 - 1) * (p - 1)) := by
    have h2 : p ^ 2 - p = p * (p - 1) := by
      rw [Nat.mul_sub_one, sq]
    rw [h2, show p ^ k = p ^ (k - 1) * p by rw [← pow_succ]; congr 1; omega]
    ring
  have hcop : Nat.Coprime (p ^ k) ((p ^ 2 - 1) * (p - 1)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      have h1 : p ∣ p ^ 2 - (p ^ 2 - 1) := Nat.dvd_sub (dvd_pow_self p two_ne_zero) h
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega))] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    · rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hrest : (p ^ 2 - 1) * (p - 1) ∣ n * G := by
    refine (Dvd.dvd.trans ?_ hcardG).trans (dvd_mul_left _ _)
    exact mul_dvd_mul_left _ (Dvd.intro_left p (by rw [Nat.mul_sub_one, sq]))
  refine (lucasUPeriod_prime_pow_dvd params p k hk).trans ?_
  refine (mul_dvd_mul_left _ (lucasUPeriod_prime_dvd_card params hq p hp)).trans ?_
  rw [hsplit]
  exact hcop.mul_dvd_of_dvd_of_dvd hpk hrest

-- For `Q = ±1` the period orbit of every `n > 0` closes: all its terms divide one element of
-- `S(U)`.
private theorem exists_lucasPeriodOrbitCloses (params : LucasSequenceParams)
    (hq : params.q = 1 ∨ params.q = -1) (n : ℕ) (hn : 0 < n) :
    ∃ k, LucasPeriodOrbitCloses params n k := by
  obtain ⟨m, hnm, hm⟩ := exists_dvd_mem_lucasPeriodSet params hq n hn
  have hmem : ∀ i ∈ Finset.range (m.divisors.card + 1),
      (lucasUPeriod params)^[i] n ∈ m.divisors := fun i _ =>
    Nat.mem_divisors.mpr ⟨lucasUPeriod_iterate_dvd params hm hnm i, hm.1.ne'⟩
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmem
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨j - 1, ⟨i, by omega, by rw [show j - 1 + 1 = j by omega]; exact heq.symm⟩,
      fun _ _ => by
        rcases hq with hq | hq <;> rw [hq]
        exacts [isCoprime_one_right, isCoprime_one_right.neg_right]⟩
  · exact ⟨i - 1, ⟨j, by omega, by rw [show i - 1 + 1 = i by omega]; exact heq⟩,
      fun _ _ => by
        rcases hq with hq | hq <;> rw [hq]
        exacts [isCoprime_one_right, isCoprime_one_right.neg_right]⟩

/-! ### Sums over elements of `S(U)` -/

private theorem p_sub_q_sub_one_ne_zero (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hq : params.q = 1 ∨ params.q = -1) :
    params.p - params.q - 1 ≠ 0 := by
  intro h
  rcases hq with hq | hq
  · have hp : params.p = 2 := by linarith
    exact hnd.2 1 1 (by rw [hp]; norm_num) (by rw [hq]; norm_num) (by simp)
  · have hp : params.p = 0 := by linarith
    refine hnd.2 1 (-1) (by rw [hp]; norm_num) (by rw [hq]; norm_num) ?_
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by norm_num⟩

-- Lemma 2.1 of Křížek and Somer for `Q = -1`: if `p ^ e` is the exact power of a prime `p` in
-- `P`, with `e ≥ 1`, then `p ^ j ∣ U_1 + ⋯ + U_{2 m p ^ j}`. The proof lifts `M ^ 2 ≡ 1` modulo
-- `p ^ e` to `M ^ (2 m p ^ j) ≡ 1` modulo `p ^ (e + j)`.
private theorem prime_pow_dvd_sum_of_q_eq_neg_one (params : LucasSequenceParams)
    (hq : params.q = -1) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpe : (p : ℤ) ^ e ∣ params.p)
    (hpe' : ¬ (p : ℤ) ^ (e + 1) ∣ params.p) (m j : ℕ) :
    (p : ℤ) ^ j ∣ ∑ i ∈ Finset.Icc 1 (2 * m * p ^ j), lucasU params i := by
  have hbase : reduceMod (p ^ e) (lucasCompanion params ^ 2) = 1 := by
    have hp0 : (params.p : ZMod (p ^ e)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hpe
    rw [map_pow]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [lucasCompanion, sq, Matrix.mul_apply, Fin.sum_univ_two, hp0, hq]
  have hlift (i : ℕ) : reduceMod (p ^ (e + i)) (lucasCompanion params ^ (2 * p ^ i)) = 1 := by
    induction i with
    | zero => simpa using hbase
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, pow_mul, ← add_assoc]
      exact reduceMod_pow_eq_one_lift (by omega) ih
  have hred : lucasUPeriod params (p ^ (e + j)) ∣ 2 * m * p ^ j := by
    rw [← reduceMod_lucasCompanion_pow_eq_one_iff, mul_right_comm, pow_mul, map_pow, hlift j,
      one_pow]
  have hne : params.p - params.q - 1 ≠ 0 := by
    rw [hq]
    intro h
    exact hpe' (by rw [show params.p = 0 by linarith]; exact dvd_zero _)
  have hD : params.p ^ 2 - 4 * params.q ≠ 0 := by
    rw [hq]
    nlinarith [sq_nonneg params.p]
  -- Theorem 2.2 for `w = U`, with Corollary 2.1, as in the source's (5.1)–(5.2).
  have hJ : ((p ^ (e + j) : ℕ) : ℤ) ∣
      (params.p - params.q - 1) * ∑ i ∈ Finset.Icc 1 (2 * m * p ^ j), lucasU params i := by
    rw [(lucasU_sum_formula params _).1 hne]
    simpa [lucasU_zero, lucasU_one] using
      ((secondOrder_sum_formula params hD (lucasU params) (lucasU_add_two params)).1 hne).2 _ _
        (pow_pos hp.pos _) (by rw [hq]; exact isCoprime_one_right.neg_right) hred
  rw [show params.p - params.q - 1 = params.p by rw [hq]; ring] at hJ
  obtain ⟨u, hu⟩ := hpe
  have hpu : ¬ (p : ℤ) ∣ u := by
    rintro ⟨d, rfl⟩
    exact hpe' ⟨d, by rw [hu]; ring⟩
  have hcop : IsCoprime ((p : ℤ) ^ j) u :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hpu)
  rw [hu, Nat.cast_pow, pow_add, mul_assoc] at hJ
  exact hcop.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (pow_ne_zero e (by exact_mod_cast hp.ne_zero))).mp hJ)

/-! ### Least multiples in `S(U)` and in `S'(U)` -/

private theorem isLeast_avg_of_mem (params : LucasSequenceParams) {n c : ℕ}
    (hc : IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c) (hc' : c ∈ lucasAverageSet params) :
    IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} c ∧ lucasAllAveragesIntegral params c :=
  ⟨⟨⟨hc.1.1, hc'⟩, fun _ hx => hc.2 ⟨hx.1, hx.2.1⟩⟩,
    (lcm_mem_lucasAverageSet params c c c hc' hc' dvd_rfl).2.2.1⟩

private theorem isLeast_avg_two_mul (params : LucasSequenceParams) {n c : ℕ}
    (hc : IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c) (hc' : c ∉ lucasAverageSet params)
    (h2c : 2 * c ∈ lucasAverageSet params) :
    IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} (2 * c) ∧
      lucasAllAveragesIntegral params (2 * c) := by
  refine ⟨⟨⟨hc.1.1.mul_left 2, h2c⟩, fun x hx => ?_⟩,
    (lcm_mem_lucasAverageSet params _ _ _ h2c h2c dvd_rfl).2.2.1⟩
  obtain ⟨t, rfl⟩ := dvd_of_isLeast_lucasPeriodSet params hc hx.2.1 hx.1
  have hpos : 0 < c * t := hx.2.1.1
  rcases t with _ | _ | t
  · simp at hpos
  · exact absurd (by simpa using hx.2) hc'
  · nlinarith

-- Under `hT`, the form of Theorems 2.15 and 2.17, every power of `2` dividing a multiple `x` of
-- `4` divides `U_1 + ⋯ + U_x`.
private theorem two_pow_dvd_sum_of_four_dvd (params : LucasSequenceParams) {x : ℕ} (hx0 : 0 < x)
    (h4 : 4 ∣ x)
    (hT : ∀ n k : ℕ, 2 ≤ k → 2 ^ k ∣ n → ¬ 2 ^ (k + 1) ∣ n →
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i) (k : ℕ) (hk : 2 ^ k ∣ x) :
    ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 x, lucasU params i := by
  have hK : 2 ^ x.factorization 2 ∣ x := Nat.ordProj_dvd x 2
  have hK' : ¬ 2 ^ (x.factorization 2 + 1) ∣ x :=
    Nat.pow_succ_factorization_not_dvd hx0.ne' Nat.prime_two
  have h2K : 2 ≤ x.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hx0.ne').mp (by simpa using h4)
  have hkK : k ≤ x.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hx0.ne').mp hk
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 hkK)).trans (hT x _ h2K hK hK')

/-! ### Theorem 2.25: `Q = 1` -/

-- For `Q = 1`, an element `c` of `S(U)` lies in `S'(U)` once, for even `P`, every power of `2`
-- dividing `c` divides `U_1 + ⋯ + U_c`. Odd primes dividing `P - 2` are handled by Theorem 2.19
-- (`isLeast_lucasAverageSet_of_odd`), the other primes by the sum formula.
private theorem mem_avg_of_q_eq_one (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) {c : ℕ}
    (hc : c ∈ lucasPeriodSet params)
    (h2 : Even params.p → ∀ k, 2 ^ k ∣ c →
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 c, lucasU params i) :
    c ∈ lucasAverageSet params := by
  have hne := p_sub_q_sub_one_ne_zero params hnd (Or.inl hq)
  refine ⟨hc, Int.natCast_dvd.mpr
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk => Int.natCast_dvd.mp ?_)⟩
  by_cases hpt : (p : ℤ) ∣ params.p - params.q - 1
  · have hpt' : (p : ℤ) ∣ params.p - 2 := by
      rw [hq] at hpt
      simpa [show params.p - 1 - 1 = params.p - 2 by ring] using hpt
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine h2 ?_ k hpk
      have h := dvd_add hpt' (dvd_refl (2 : ℤ))
      rw [sub_add_cancel] at h
      exact even_iff_two_dvd.mpr (by exact_mod_cast h)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ p ^ k →
          params.p ≡ 2 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ] := by
        intro ℓ hℓ hℓd
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow hℓd)
        exact ⟨(Int.modEq_iff_dvd.mpr hpt').symm, by rw [hq]⟩
      obtain ⟨-, hS', -, -⟩ := isLeast_lucasAverageSet_of_odd params hnd hne (p ^ k)
        (pow_pos hp.pos k) hodd.pow hcong
      exact (lcm_mem_lucasAverageSet params _ _ c hS'.1.2 hS'.1.2 hpk).1
  · -- Corollary 2.2 at `n = p ^ k`.
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (params.q * (params.p - params.q - 1)) := by
      refine IsCoprime.mul_right (by rw [hq]; exact isCoprime_one_right) ?_
      push_cast
      exact IsCoprime.pow_left
        ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hpt)
    exact (secondOrder_sum_dvd_of_period_dvd params hne (p ^ k) (pow_pos hp.pos k) hcop).2 c
      ((lucasUPeriod_dvd_of_dvd params hpk).trans hc.2.2) (lucasU params) (lucasU_add_two params)

-- For `Q = 1`, if `c > 1` lies in `S(U)`, then the least prime factor `p` of `c` divides
-- `6 (P ^ 2 - 4)`: otherwise the rank of appearance of `p` divides both `c` and `p ∓ 1`, so it has
-- a prime factor below `p` that divides `c`.
private theorem minFac_dvd_of_mem_lucasPeriodSet (params : LucasSequenceParams)
    (hq : params.q = 1) {c : ℕ} (hc : c ∈ lucasPeriodSet params) (hc1 : c ≠ 1) :
    ((c.minFac : ℕ) : ℤ) ∣ 6 * (params.p ^ 2 - 4) := by
  set p := c.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hc1
  by_contra hnot
  have hp2 : p ≠ 2 := by
    rintro h
    exact hnot (by rw [h]; exact dvd_mul_of_dvd_left (by norm_num) _)
  have hp3 : p ≠ 3 := by
    rintro h
    exact hnot (by rw [h]; exact dvd_mul_of_dvd_left (by norm_num) _)
  have hD : ¬ (p : ℤ) ∣ params.p ^ 2 - 4 * params.q := by
    rw [hq, mul_one]
    exact fun h => hnot (dvd_mul_of_dvd_right h 6)
  obtain ⟨hrank, hprime, -, -, -, -, -, -, -, -⟩ := lucasRankOfAppearance_properties params
  have hgcd : Int.gcd (p : ℤ) params.q = 1 := by rw [hq]; simp
  have hcU : (c : ℤ) ∣ lucasU params c := ((lucasUPeriod_dvd_iff params c c).mp hc.2.2).1
  have hpU : (p : ℤ) ∣ lucasU params c :=
    (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd c)).trans hcU
  have hρc : lucasRankOfAppearance params p ∣ c := (hrank p c hp.pos hc.1 hgcd).mp hpU
  have hJ : jacobiSym (params.p ^ 2 - 4 * params.q) p = 1 ∨
      jacobiSym (params.p ^ 2 - 4 * params.q) p = -1 := by
    rcases jacobiSym.trichotomy (params.p ^ 2 - 4 * params.q) p with h | h | h
    · have : NeZero p := ⟨hp.ne_zero⟩
      have hg := jacobiSym.eq_zero_iff_not_coprime.mp h
      exfalso
      apply hD
      have hgp : Int.gcd (params.p ^ 2 - 4 * params.q) p ∣ p := by
        have := Int.gcd_dvd_right (params.p ^ 2 - 4 * params.q) (p : ℤ)
        exact Int.natCast_dvd_natCast.mp (by simpa using this)
      rcases (Nat.dvd_prime hp).mp hgp with h1 | h1
      · exact absurd h1 hg
      · rw [← h1]
        exact Int.gcd_dvd_left _ _
    · exact Or.inl h
    · exact Or.inr h
  have hpq : ¬ (p : ℤ) ∣ params.q := by
    rw [hq]
    intro h
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  have hpUs := hprime p hp hp2 hpq
  set s := ((p : ℤ) - jacobiSym (params.p ^ 2 - 4 * params.q) p).toNat with hsdef
  have hp1 := hp.two_le
  have hs : s = p - 1 ∨ s = p + 1 := by
    rcases hJ with h | h <;> rw [hsdef, h]
    · left
      omega
    · right
      omega
  have hspos : 0 < s := by omega
  have hρs : lucasRankOfAppearance params p ∣ s := (hrank p s hp.pos hspos hgcd).mp hpUs
  have hρ1 : lucasRankOfAppearance params p ≠ 1 := by
    intro h
    have h1 := (hrank p 1 hp.pos one_pos hgcd).mpr (h ▸ dvd_rfl)
    rw [lucasU_one] at h1
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  set q := (lucasRankOfAppearance params p).minFac
  have hqprime : q.Prime := Nat.minFac_prime hρ1
  have hqc : q ∣ c := (Nat.minFac_dvd _).trans hρc
  have hpleq : p ≤ q := Nat.minFac_le_of_dvd hqprime.two_le hqc
  have hqs : q ∣ s := (Nat.minFac_dvd _).trans hρs
  have hqle : q ≤ s := Nat.le_of_dvd hspos hqs
  rcases hs with hs | hs
  · omega
  · rcases (show q = p ∨ q = p + 1 by omega) with hqp | hqp
    · rw [hqp, hs] at hqs
      exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp hqs))
    · have heven : Even q := hqp ▸ (hp.odd_of_ne_two hp2).add_one
      have := (Nat.Prime.even_iff hqprime).mp heven
      omega

/-- **Least period and average multiples for $Q = 1$.** Let $U$ be the Lucas sequence
$U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with $Q = 1$ and $(P, Q)$ nondegenerate. Let
$S$ be the set of positive integers $m$ coprime to $Q$ such that the period of $U$ modulo $m$
divides $m$, and $S'$ the set of $m \in S$ with $m \mid U_1 + \cdots + U_m$. For $n \ge 1$ let
$C(n)$ and $C'(n)$ be the least elements of $S$ and of $S'$ divisible by $n$, when they exist.
Call $m$ *integral for all recurrences* if every integer sequence $w$ with
$w_{j+2} = P w_{j+1} - Q w_j$ for all $j \ge 0$ satisfies $m \mid w_1 + \cdots + w_m$. Then:

(i) $C(n)$ exists for every $n \ge 1$, and for $n > 1$ one has $C(n) > 1$ and some prime divides
both $C(n)$ and $6(P^2 - 4)$;

(ii) if $n_1$ is odd and every prime dividing $n_1$ divides $P - 2$, then
$C(n_1) = C'(n_1) = n_1$ and $n_1$ is integral for all recurrences; and if $n \ge 1$ and $C(n)$
is odd, then $n$ is odd, $C'(n) = C(n)$, and $C(n)$ is integral for all recurrences;

(iii) if $P$ is odd, then for every $n \ge 1$, $C'(n) = C(n)$ and $C(n)$ is integral for all
recurrences;

(iv) if $P \equiv 0 \pmod 4$ and $n \ge 1$, then $C'(n) = 2C(n)$ and $2C(n)$ is integral for
all recurrences when $C(n) \equiv 2 \pmod 4$, and $C'(n) = C(n)$ and $C(n)$ is integral for all
recurrences when $4 \mid C(n)$;

(v) if $P \equiv 2 \pmod 4$ and $n \ge 1$, then $C'(n)$ does not exist when $C(n)$ is even, and
it does not exist when $n$ is even or $\gcd(n, P + 2) > 1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.25
(`integers-2024-A36-thm-2-25`). -/
public theorem lucasPeriodSet_of_q_eq_one (params : LucasSequenceParams)
    (hq : params.q = 1) (hnd : IsNondegenerateLucasPair params.p params.q) :
    (∀ n : ℕ, 0 < n → ∃ x, n ∣ x ∧ x ∈ lucasPeriodSet params) ∧
    (∀ n c : ℕ, 1 < n → IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c →
      1 < c ∧ ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℤ) ∣ 6 * (params.p ^ 2 - 4) ∧ ℓ ∣ c) ∧
    (∀ n₁ : ℕ, Odd n₁ → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n₁ → (ℓ : ℤ) ∣ params.p - 2) →
      IsLeast {x | n₁ ∣ x ∧ x ∈ lucasPeriodSet params} n₁ ∧
      IsLeast {x | n₁ ∣ x ∧ x ∈ lucasAverageSet params} n₁ ∧
      lucasAllAveragesIntegral params n₁) ∧
    (∀ n c : ℕ, 0 < n → IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c → Odd c →
      Odd n ∧ IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} c ∧
      lucasAllAveragesIntegral params c) ∧
    (Odd params.p → ∀ n c : ℕ, 0 < n → IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c →
      IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} c ∧ lucasAllAveragesIntegral params c) ∧
    (params.p ≡ 0 [ZMOD 4] → ∀ n c : ℕ, 0 < n →
      IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c →
      (c % 4 = 2 → IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} (2 * c) ∧
        lucasAllAveragesIntegral params (2 * c)) ∧
      (4 ∣ c → IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} c ∧
        lucasAllAveragesIntegral params c)) ∧
    (params.p ≡ 2 [ZMOD 4] → ∀ n c : ℕ, 0 < n →
      IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} c → Even c →
      ¬ ∃ x, n ∣ x ∧ x ∈ lucasAverageSet params) ∧
    (params.p ≡ 2 [ZMOD 4] → ∀ n : ℕ, 0 < n → (Even n ∨ 1 < Int.gcd n (params.p + 2)) →
      ¬ ∃ x, n ∣ x ∧ x ∈ lucasAverageSet params) := by
  have hq' : params.q = 1 ∨ params.q = -1 := Or.inl hq
  have hne := p_sub_q_sub_one_ne_zero params hnd hq'
  have hqodd : Odd params.q := by rw [hq]; exact odd_one
  refine ⟨fun n hn => exists_dvd_mem_lucasPeriodSet params hq' n hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n c hn hc
    have hc1 : 1 < c := lt_of_lt_of_le hn (Nat.le_of_dvd hc.1.2.1 hc.1.1)
    exact ⟨hc1, c.minFac, Nat.minFac_prime hc1.ne',
      minFac_dvd_of_mem_lucasPeriodSet params hq hc.1.2 hc1.ne', Nat.minFac_dvd c⟩
  · intro n₁ hodd hprimes
    have hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n₁ →
        params.p ≡ 2 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ] :=
      fun ℓ hℓ hd => ⟨(Int.modEq_iff_dvd.mpr (hprimes ℓ hℓ hd)).symm, by rw [hq]⟩
    obtain ⟨-, hS', hS, hint⟩ := isLeast_lucasAverageSet_of_odd params hnd hne n₁ hodd.pos hodd
      hcong
    exact ⟨hS, hS', hint⟩
  · intro n c hn hc hodd
    refine ⟨Odd.of_dvd_nat hodd hc.1.1, isLeast_avg_of_mem params hc
      (mem_avg_of_q_eq_one params hq hnd hc.1.2 fun _ k hk => ?_)⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · exact absurd (even_iff_two_dvd.mpr ((dvd_pow_self 2 hk0.ne').trans hk))
        (Nat.not_even_iff_odd.mpr hodd)
  · intro hodd n c hn hc
    exact isLeast_avg_of_mem params hc (mem_avg_of_q_eq_one params hq hnd hc.1.2
      fun heven => absurd heven (Int.not_even_iff_odd.mpr hodd))
  · intro hp4 n c hn hc
    have hT := (lucasAverageSet_two_pow_of_p_zero_mod_four params hnd hp4 (by rw [hq])).2.1
    have hpeven : Even params.p := by
      have h4 : (4 : ℤ) ∣ params.p := Int.modEq_zero_iff_dvd.mp hp4
      exact even_iff_two_dvd.mpr ((show (2 : ℤ) ∣ 4 by norm_num).trans h4)
    have hc0 := hc.1.2.1
    constructor
    · intro hc2
      have h2c : 2 * c ∈ lucasPeriodSet params :=
        (mul_mem_lucasPeriodSet_of_primeFactors params 2 c two_pos hc.1.2 fun ℓ hℓ hd => by
          rw [(Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd]
          omega).1
      have h2c' : 2 * c ∈ lucasAverageSet params :=
        mem_avg_of_q_eq_one params hq hnd h2c fun _ k hk =>
          two_pow_dvd_sum_of_four_dvd params (by omega) (by omega) hT k hk
      have hcnot : c ∉ lucasAverageSet params := fun h =>
        ((lucasU_sum_odd_of_even_p params hnd hpeven hqodd).1 c hc2).2 h.2
      exact isLeast_avg_two_mul params hc hcnot h2c'
    · intro h4
      exact isLeast_avg_of_mem params hc (mem_avg_of_q_eq_one params hq hnd hc.1.2
        fun _ k hk => two_pow_dvd_sum_of_four_dvd params hc0 h4 hT k hk)
  · rintro hp2 n c hn hc hceven ⟨x, hnx, hx⟩
    have hcx := dvd_of_isLeast_lucasPeriodSet params hc hx.1 hnx
    have hxeven : Even x := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hceven).trans hcx)
    exact (lucasU_sum_not_dvd_of_p_two_mod_four params hp2 (by rw [hq])).2.1 x hx.1.1 hxeven
      ⟨x, dvd_rfl, hx⟩
  · rintro hp2 n hn hcond ⟨x, hnx, hx⟩
    have hxeven : Even x := by
      rcases hcond with heven | hgcd
      · exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp heven).trans hnx)
      · have hg1 : Int.gcd (n : ℤ) (params.p + 2) ≠ 1 := by omega
        have hp : (Int.gcd (n : ℤ) (params.p + 2)).minFac.Prime := Nat.minFac_prime hg1
        have hpg := Nat.minFac_dvd (Int.gcd (n : ℤ) (params.p + 2))
        have hpn : (Int.gcd (n : ℤ) (params.p + 2)).minFac ∣ n :=
          hpg.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _))
        have hpP : (((Int.gcd (n : ℤ) (params.p + 2)).minFac : ℕ) : ℤ) ∣ params.p + 2 :=
          (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_right _ _)
        rcases hp.eq_two_or_odd' with hp2' | hpodd
        · rw [hp2'] at hpn
          exact even_iff_two_dvd.mpr (hpn.trans hnx)
        · have hD : (((Int.gcd (n : ℤ) (params.p + 2)).minFac : ℕ) : ℤ) ∣
              params.p ^ 2 - 4 * params.q := by
            rw [hq, show params.p ^ 2 - 4 * 1 = (params.p - 2) * (params.p + 2) by ring]
            exact dvd_mul_of_dvd_right hpP _
          have hneg : params.p ≡ -2 [ZMOD ((Int.gcd (n : ℤ) (params.p + 2)).minFac : ℕ)] := by
            refine (Int.modEq_iff_dvd.mpr ?_).symm
            simpa [sub_eq_add_neg, add_comm] using hpP
          have h2lt : 2 < (Int.gcd (n : ℤ) (params.p + 2)).minFac := by
            have := hp.two_le
            rcases Nat.lt_or_ge 2 (Int.gcd (n : ℤ) (params.p + 2)).minFac with h | h
            · exact h
            · exfalso
              have h2 : (Int.gcd (n : ℤ) (params.p + 2)).minFac = 2 := by omega
              rw [h2] at hpodd
              exact (Nat.not_even_iff_odd.mpr hpodd) even_two
          have hπ := ((lucasUPeriod_prime_dvd_discr params _ hp hD).2 hq).2.2 hneg h2lt 1 le_rfl
          rw [pow_one] at hπ
          have hπx := (lucasUPeriod_dvd_of_dvd params (hpn.trans hnx)).trans hx.1.2.2
          exact even_iff_two_dvd.mpr ((Dvd.intro _ hπ.symm).trans hπx)
    exact (lucasU_sum_not_dvd_of_p_two_mod_four params hp2 (by rw [hq])).2.1 x hx.1.1 hxeven
      ⟨x, dvd_rfl, hx⟩

/-! ### Theorem 2.24: `Q = -1` -/

-- For `Q = -1`, an element `c` of `S(U)` lies in `S'(U)` if `c` is even whenever an odd prime
-- dividing `P` divides `c`, and, for even `P`, every power of `2` dividing `c` divides
-- `U_1 + ⋯ + U_c`. Odd primes dividing `P` are handled by Lemma 2.1
-- (`prime_pow_dvd_sum_of_q_eq_neg_one`), the other primes by the sum formula.
private theorem mem_avg_of_q_eq_neg_one (params : LucasSequenceParams)
    (hq : params.q = -1) (hnd : IsNondegenerateLucasPair params.p params.q) {c : ℕ}
    (hc : c ∈ lucasPeriodSet params)
    (hev : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ params.p → p ∣ c → 2 ∣ c)
    (h2 : Even params.p → ∀ k, 2 ^ k ∣ c →
      ((2 ^ k : ℕ) : ℤ) ∣ ∑ i ∈ Finset.Icc 1 c, lucasU params i) :
    c ∈ lucasAverageSet params := by
  have hne := p_sub_q_sub_one_ne_zero params hnd (Or.inr hq)
  have hP : params.p - params.q - 1 = params.p := by rw [hq]; ring
  refine ⟨hc, Int.natCast_dvd.mpr
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk => Int.natCast_dvd.mp ?_)⟩
  by_cases hpt : (p : ℤ) ∣ params.p - params.q - 1
  · rw [hP] at hpt hne
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact h2 (even_iff_two_dvd.mpr (by exact_mod_cast hpt)) k hpk
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hodd) even_two
      have hA : params.p.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
      have he : 1 ≤ params.p.natAbs.factorization p :=
        (hp.dvd_iff_one_le_factorization hA).mp (Int.natCast_dvd.mp hpt)
      have hpe : (p : ℤ) ^ params.p.natAbs.factorization p ∣ params.p := by
        have := Int.natCast_dvd.mpr (Nat.ordProj_dvd params.p.natAbs p)
        exact_mod_cast this
      have hpe' : ¬ (p : ℤ) ^ (params.p.natAbs.factorization p + 1) ∣ params.p := by
        intro h
        apply Nat.pow_succ_factorization_not_dvd hA hp
        exact Int.natCast_dvd.mp (by exact_mod_cast h)
      have h2c : 2 ∣ c := hev p hp hp2 hpt ((dvd_pow_self p hk.ne').trans hpk)
      have hcop : Nat.Coprime 2 (p ^ k) :=
        Nat.Coprime.pow_right k ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm)
      obtain ⟨m, hm⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2c hpk
      have hsum := prime_pow_dvd_sum_of_q_eq_neg_one params hq hp he hpe hpe' m k
      rw [hm, show 2 * p ^ k * m = 2 * m * p ^ k by ring]
      exact_mod_cast hsum
  · -- Corollary 2.2 at `n = p ^ k`.
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (params.q * (params.p - params.q - 1)) := by
      refine IsCoprime.mul_right (by rw [hq]; exact isCoprime_one_right.neg_right) ?_
      push_cast
      exact IsCoprime.pow_left
        ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hpt)
    exact (secondOrder_sum_dvd_of_period_dvd params hne (p ^ k) (pow_pos hp.pos k) hcop).2 c
      ((lucasUPeriod_dvd_of_dvd params hpk).trans hc.2.2) (lucasU params) (lucasU_add_two params)

/-- **Least period and average multiples for $Q = -1$.** Let $U$ be the Lucas sequence
$U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with $Q = -1$ and $(P, Q)$ nondegenerate.
Write $\pi(m)$ for the period of $U$ modulo $m$ and $\pi^i$ for the $i$-th iterate of $\pi$
($\pi^0(m) = m$). Let $S$ be the set of positive integers $m$ coprime to $Q$ with
$\pi(m) \mid m$, and $S'$ the set of $m \in S$ with $m \mid U_1 + \cdots + U_m$. Say the orbit
of $n$ closes at $k$ if $\pi^i(n)$ is coprime to $Q$ for all $i \le k$ and
$\pi^{k+1}(n) = \pi^j(n)$ for some $j \le k$; let $\omega(n)$ be the least such $k$ ($0$ if
there is none) and $L(n) = \operatorname{lcm}(\pi^0(n), \pi^1(n), \dots, \pi^{\omega(n)}(n))$.
Call $m$ *integral for all recurrences* if every integer sequence $w$ with
$w_{j+2} = P w_{j+1} - Q w_j$ for all $j \ge 0$ satisfies $m \mid w_1 + \cdots + w_m$. Then:

(i) for every $n \ge 1$ the orbit of $n$ closes at some $k$, and $L(n)$ is the least element of
$S$ divisible by $n$; for every $n > 1$, $L(n)$ is even and $L(2) \mid L(n)$; $\pi(n)$ is even
for every $n \ge 3$; and $\pi(2)$ is even if $P$ is even;

(ii) if $P$ is odd, then for every $n \ge 1$ the least element of $S'$ divisible by $n$ is
$L(n)$, and $L(n)$ is integral for all recurrences; moreover $L(2) = 24$ if
$P \equiv \pm 1 \pmod 6$, and $L(2) = 6$ if $P \equiv 3 \pmod 6$;

(iii) if $P \equiv 2 \pmod 4$, then $L(2) = 2$, and for every $n \ge 1$: if
$L(n) \not\equiv 2 \pmod 4$, the least element of $S'$ divisible by $n$ is $L(n)$ and $L(n)$ is
integral for all recurrences; if $L(n) \equiv 2 \pmod 4$, the least element of $S'$ divisible
by $n$ is $2L(n)$ and $2L(n)$ is integral for all recurrences;

(iv) if $P \equiv 0 \pmod 4$, then for every $n \ge 2$, $n \notin S'$ and no element of $S'$ is
divisible by $n$; $n \nmid U_1 + \cdots + U_n$ for every even $n \ge 1$; and every $n \ge 1$
with $n \mid U_1 + \cdots + U_n$ is odd.

The case split in (iii) is on $L(n)$ modulo $4$, not on $n$ modulo $4$: for $P = 6$ and $n = 3$
the least element of $S$ divisible by $3$ is $6$, while the least element of $S'$ divisible by
$3$ is $12$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.24
(`integers-2024-A36-thm-2-24`). -/
public theorem lucasPeriodSet_of_q_eq_neg_one (params : LucasSequenceParams)
    (hq : params.q = -1) (hnd : IsNondegenerateLucasPair params.p params.q) :
    (∀ n : ℕ, 0 < n → (∃ k, LucasPeriodOrbitCloses params n k) ∧
      IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} (lucasPeriodOrbitLcm params n)) ∧
    (∀ n : ℕ, 1 < n → Even (lucasPeriodOrbitLcm params n) ∧
      lucasPeriodOrbitLcm params 2 ∣ lucasPeriodOrbitLcm params n) ∧
    (∀ n : ℕ, 3 ≤ n → Even (lucasUPeriod params n)) ∧
    (Even params.p → Even (lucasUPeriod params 2)) ∧
    (Odd params.p →
      (∀ n : ℕ, 0 < n →
        IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} (lucasPeriodOrbitLcm params n) ∧
        lucasAllAveragesIntegral params (lucasPeriodOrbitLcm params n)) ∧
      ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) → lucasPeriodOrbitLcm params 2 = 24) ∧
      (params.p ≡ 3 [ZMOD 6] → lucasPeriodOrbitLcm params 2 = 6)) ∧
    (params.p ≡ 2 [ZMOD 4] →
      (∀ n : ℕ, 0 < n →
        (lucasPeriodOrbitLcm params n % 4 ≠ 2 →
          IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} (lucasPeriodOrbitLcm params n) ∧
          lucasAllAveragesIntegral params (lucasPeriodOrbitLcm params n)) ∧
        (lucasPeriodOrbitLcm params n % 4 = 2 →
          IsLeast {x | n ∣ x ∧ x ∈ lucasAverageSet params} (2 * lucasPeriodOrbitLcm params n) ∧
          lucasAllAveragesIntegral params (2 * lucasPeriodOrbitLcm params n))) ∧
      lucasPeriodOrbitLcm params 2 = 2) ∧
    (params.p ≡ 0 [ZMOD 4] →
      (∀ n : ℕ, 2 ≤ n → n ∉ lucasAverageSet params ∧ ¬ ∃ x, n ∣ x ∧ x ∈ lucasAverageSet params) ∧
      (∀ n : ℕ, 0 < n → Even n → ¬ (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i) ∧
      ∀ n : ℕ, 0 < n → (n : ℤ) ∣ ∑ i ∈ Finset.Icc 1 n, lucasU params i → Odd n) := by
  have hq' : params.q = 1 ∨ params.q = -1 := Or.inr hq
  have hqodd : Odd params.q := by rw [hq]; exact odd_one.neg
  have hcl : ∀ n : ℕ, 0 < n → ∃ k, LucasPeriodOrbitCloses params n k :=
    exists_lucasPeriodOrbitCloses params hq'
  have hL : ∀ n : ℕ, 0 < n →
      IsLeast {x | n ∣ x ∧ x ∈ lucasPeriodSet params} (lucasPeriodOrbitLcm params n) :=
    fun n hn => (isLeast_lucasPeriodSet_eq_lucasPeriodOrbitLcm params n hn).1 (hcl n hn)
  have hπeven : ∀ m : ℕ, 2 ≤ m → ¬ (m = 2 ∧ Odd params.p) → Even (lucasUPeriod params m) :=
    fun m hm h => (lucasUPeriod_of_q_eq_neg_one params hq hnd m hm).2.2 h
  have hLeven : ∀ n : ℕ, 1 < n → Even (lucasPeriodOrbitLcm params n) := by
    intro n hn
    have hLn := hL n (by omega)
    by_cases h2 : 2 ∣ n
    · exact even_iff_two_dvd.mpr (h2.trans hLn.1.1)
    · have hev := hπeven n (by omega) (by omega)
      have hπL : lucasUPeriod params n ∣ lucasPeriodOrbitLcm params n :=
        (lucasUPeriod_dvd_of_dvd params hLn.1.1).trans hLn.1.2.2.2
      exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hev).trans hπL)
  have hL1 : lucasPeriodOrbitLcm params 1 = 1 :=
    (hL 1 one_pos).unique ⟨⟨one_dvd _, one_pos, isCoprime_one_left,
      (lucasUPeriod_dvd_iff params 1 1).mpr ⟨by simp, by simp⟩⟩, fun _ hx => hx.2.1⟩
  have hLev : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ params.p →
      p ∣ lucasPeriodOrbitLcm params n → 2 ∣ lucasPeriodOrbitLcm params n := by
    intro n hn p hp _ _ hpL
    rcases Nat.lt_or_ge 1 n with h | h
    · exact even_iff_two_dvd.mp (hLeven n h)
    · obtain rfl : n = 1 := by omega
      rw [hL1] at hpL
      exact absurd (Nat.le_of_dvd one_pos hpL) (by have := hp.two_le; omega)
  refine ⟨fun n hn => ⟨hcl n hn, hL n hn⟩, fun n hn => ⟨hLeven n hn, ?_⟩,
    fun n hn => hπeven n (by omega) (by omega),
    fun hpe => hπeven 2 le_rfl fun h => (Int.not_odd_iff_even.mpr hpe) h.2, ?_, ?_, ?_⟩
  · exact dvd_of_isLeast_lucasPeriodSet params (hL 2 two_pos) (hL n (by omega)).1.2
      (even_iff_two_dvd.mp (hLeven n hn))
  · intro hodd
    refine ⟨fun n hn => isLeast_avg_of_mem params (hL n hn)
      (mem_avg_of_q_eq_neg_one params hq hnd (hL n hn).1.2 (hLev n hn)
        fun heven => absurd heven (Int.not_even_iff_odd.mpr hodd)), fun h6 => ?_, fun h3 => ?_⟩
    · exact ((lucasPeriodOrbitLcm_two_three params).2.2.2.2.2.2.1 h6
        (by rw [hq, neg_neg])).2.2.1
    · exact ((lucasPeriodOrbitLcm_two_three params).2.2.2.2.2.2.2.1
        (Or.inr ⟨h3, by rw [hq, neg_neg]⟩)).2.2.1
  · intro hp2
    have hT := (lucasAverageSet_two_pow_of_p_two_mod_four params hnd hp2
      (by rw [hq, neg_neg])).2.1
    have hpeven : Even params.p := by
      have h := Int.ModEq.dvd hp2.symm
      have h2 : (2 : ℤ) ∣ params.p - 2 := (show (2 : ℤ) ∣ 4 by norm_num).trans h
      have h3 := dvd_add h2 (dvd_refl (2 : ℤ))
      rw [sub_add_cancel] at h3
      exact even_iff_two_dvd.mpr h3
    refine ⟨fun n hn => ⟨fun hmod => ?_, fun hmod => ?_⟩,
      ((lucasPeriodOrbitLcm_two_three params).2.2.2.2.2.1 hpeven hqodd).2⟩
    · have hLn := hL n hn
      refine isLeast_avg_of_mem params hLn (mem_avg_of_q_eq_neg_one params hq hnd
        hLn.1.2 (hLev n hn) fun _ k hk => ?_)
      rcases Nat.lt_or_ge 1 n with h | h
      · have h4 : 4 ∣ lucasPeriodOrbitLcm params n := by
          have := even_iff_two_dvd.mp (hLeven n h)
          omega
        exact two_pow_dvd_sum_of_four_dvd params hLn.1.2.1 h4 hT k hk
      · obtain rfl : n = 1 := by omega
        rw [hL1] at hk ⊢
        rw [Nat.eq_one_of_dvd_one hk, Nat.cast_one]
        exact one_dvd _
    · have hLn := hL n hn
      have hc0 := hLn.1.2.1
      have h2c : 2 * lucasPeriodOrbitLcm params n ∈ lucasPeriodSet params :=
        (mul_mem_lucasPeriodSet_of_primeFactors params 2 _ two_pos hLn.1.2 fun ℓ hℓ hd => by
          rw [(Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd]
          omega).1
      have h2c' : 2 * lucasPeriodOrbitLcm params n ∈ lucasAverageSet params :=
        mem_avg_of_q_eq_neg_one params hq hnd h2c
          (fun _ _ _ _ _ => dvd_mul_right 2 _)
          fun _ k hk => two_pow_dvd_sum_of_four_dvd params (by omega) (by omega) hT k hk
      have hcnot : lucasPeriodOrbitLcm params n ∉ lucasAverageSet params := fun h =>
        ((lucasU_sum_odd_of_even_p params hnd hpeven hqodd).1 _ hmod).2 h.2
      exact isLeast_avg_two_mul params hLn hcnot h2c'
  · intro hp4
    have h216 := lucasU_sum_not_dvd_of_p_zero_mod_four params hp4 (by rw [hq, neg_neg])
    have hSeven : ∀ x, x ∈ lucasPeriodSet params → 2 ≤ x → Even x := by
      intro x hx hx2
      rcases (show x = 2 ∨ 3 ≤ x by omega) with rfl | h3
      · exact even_two
      · exact even_iff_two_dvd.mpr
          ((even_iff_two_dvd.mp (hπeven x (by omega) (by omega))).trans hx.2.2)
    refine ⟨fun n hn => ⟨fun hnS => ?_, ?_⟩, fun n hn heven hdvd => ?_, h216.2.2⟩
    · exact h216.2.1 n (by omega) (hSeven n hnS.1 hn) ⟨n, dvd_rfl, hnS⟩
    · rintro ⟨x, hnx, hx⟩
      exact h216.2.1 x hx.1.1 (hSeven x hx.1 (le_trans hn (Nat.le_of_dvd hx.1.1 hnx)))
        ⟨x, dvd_rfl, hx⟩
    · have hK : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
      have hK' : ¬ 2 ^ (n.factorization 2 + 1) ∣ n :=
        Nat.pow_succ_factorization_not_dvd hn.ne' Nat.prime_two
      have hk1 : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mp (even_iff_two_dvd.mp heven)
      exact h216.1 n _ hk1 hK hK' ((Int.natCast_dvd_natCast.mpr hK).trans hdvd)

end

end MetaMathlibExt
