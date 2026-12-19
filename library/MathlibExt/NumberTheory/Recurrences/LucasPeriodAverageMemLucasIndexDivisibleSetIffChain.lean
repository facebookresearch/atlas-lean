/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Smyth's description of the indices `n` with `n ∣ U_n`

Let $U$ be the Lucas sequence $U_0 = 0$, $U_1 = 1$, $U_{k+2} = P U_{k+1} - Q U_k$ of coprime
integers $P$ and $Q$, let $D = P^2 - 4Q$, and let $T(U)$ be the set of positive integers $n$ coprime
to $Q$ with $n \mid U_n$. This module proves Smyth's description of $T(U)$, which Křížek and Somer
state as Theorem 4.1: the elements of $T(U)$ are the products $q_0 q_1 \cdots q_r$ of an admissible
$q_0 \in \{1, 6, 12\}$ and primes $q_i$ dividing $D \, U_{q_0 q_1 \cdots q_{i-1}}$, and
$T(U) = \{1\}$ when $D = 1$. The pair $(P, Q)$ need not be nondegenerate.

## Implementation notes

Ranks of appearance (`lucasRankOfAppearance_properties`) carry the argument. If $m \in T(U)$ and a
prime $p$ divides $D \, U_m$, then $mp \in T(U)$: the extra factor $p$ comes from $p \mid U_m$ and
the lifting step from $\ell^s \mid U_r$ to $\ell^{s+1} \mid U_{r\ell}$ for $s \ge 1$, or from
$p \mid D$, when the rank of appearance of $p$ is $p$. The lifting step holds for every $\ell$, the
prime $2$ included: modulo $\ell^s$ the $r$-th power of the companion matrix of the recurrence is
the scalar $U_{r+1}$. Conversely, if $m$ and $mp$ lie in $T(U)$, then $p \mid D \, U_m$, since
otherwise the rank of appearance of $p$ divides $m$.

For the description of all of $T(U)$, remove the largest prime factor $p$ of an element $n > 1$:
every prime power $q^j$ dividing $n / p$ divides $U_s$ for $s = q^{j-1} k$, where $k \le q + 1$ is
an index with $q \mid U_k$ and $q^2 \nmid k$, and $\gcd(n, s)$ divides $n / p$, so $n / p$ lies in
$T(U)$. The one exception, $p = 3$ and $q = 2$ with $P$ odd and $9 \nmid n$, leaves
$n = 2^i \cdot 3$, where $n / 2$ lies in $T(U)$ when $8 \mid n$; for $n = 6$ and $n = 12$ the
residues of $P$ and $Q$ modulo $12$ decide. Smyth argues through results of Somer instead.

## References

* [C. Smyth, *The terms in Lucas sequences divisible by their indices* (Theorem 1)
  ][smyth2010lucasindices]
* [M. Křížek and L. Somer, *Period Lengths Modulo n and Average of Terms of Second Order Linear
  Recurrences* (Theorem 4.1)][krizek2024periodlengths]
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### The companion matrix and the lifting lemma -/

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

-- Reduction of integer matrices modulo `c`, as in `LucasPeriodAverageThree.lean`.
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

-- If `A ≡ c • 1` modulo `ℓ ^ s` with `s ≥ 1`, then `A ^ ℓ ≡ c ^ ℓ • 1` modulo `ℓ ^ (s + 1)`: in
-- `A ^ ℓ - (c • 1) ^ ℓ = (A - c • 1) * G`, every term of the geometric sum `G` is `c ^ (ℓ - 1) • 1`
-- modulo `ℓ`. No primality is needed.
private theorem pow_sub_smul_one_dvd {ℓ s : ℕ} (hs : 1 ≤ s) (A : Matrix (Fin 2) (Fin 2) ℤ) (c : ℤ)
    (hAY : ∀ i j, ((ℓ ^ s : ℕ) : ℤ) ∣ (A - c • 1) i j) :
    ∀ i j, ((ℓ ^ (s + 1) : ℕ) : ℤ) ∣ (A ^ ℓ - (c • 1) ^ ℓ) i j := by
  have hcomm : Commute A (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := (Commute.one_right A).smul_right c
  set G := ∑ t ∈ Finset.range ℓ, A ^ t * (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ (ℓ - 1 - t)
    with hG
  have hsum : (A - c • 1) * G = A ^ ℓ - (c • 1) ^ ℓ := hcomm.mul_geom_sum₂ ℓ
  have hred : reduceMod ℓ A = reduceMod ℓ (c • 1) := by
    rw [reduceMod_eq_iff]
    intro i j
    exact (Int.natCast_dvd_natCast.mpr (dvd_pow_self ℓ (by omega))).trans (hAY i j)
  have hG0 : reduceMod ℓ G = 0 := by
    have hterm : ∀ t ∈ Finset.range ℓ, reduceMod ℓ (A ^ t * (c • 1) ^ (ℓ - 1 - t)) =
        reduceMod ℓ (c • 1) ^ (ℓ - 1) := by
      intro t ht
      rw [map_mul, map_pow, map_pow, hred, ← pow_add]
      congr 1
      have := Finset.mem_range.mp ht
      omega
    rw [hG, map_sum, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
    ext i j
    simp [nsmul_eq_mul]
  have hGℓ : ∀ i j, (ℓ : ℤ) ∣ G i j := by
    have := reduceMod_eq_iff.mp (hG0.trans (map_zero _).symm)
    simpa using this
  intro i j
  rw [← hsum, Matrix.mul_apply]
  refine Finset.dvd_sum fun t _ => ?_
  rw [pow_succ, Nat.cast_mul]
  exact mul_dvd_mul (hAY i t) (hGℓ t j)

-- If `ℓ ^ s ∣ U_r` with `s ≥ 1`, then `ℓ ^ (s + 1) ∣ U_{rℓ}`: modulo `ℓ ^ s` the `r`-th power of
-- the companion matrix is the scalar `U_{r+1}`.
private theorem lift (params : LucasSequenceParams) {ℓ s r : ℕ} (hs : 1 ≤ s)
    (h : ((ℓ ^ s : ℕ) : ℤ) ∣ lucasU params r) :
    ((ℓ ^ (s + 1) : ℕ) : ℤ) ∣ lucasU params (r * ℓ) := by
  have hAY : ∀ i j, ((ℓ ^ s : ℕ) : ℤ) ∣
      (lucasCompanion params ^ r - lucasU params (r + 1) • 1) i j := by
    have h' : (ℓ : ℤ) ^ s ∣ lucasU params r := by exact_mod_cast h
    intro i j
    rw [Matrix.sub_apply, Matrix.smul_apply, lucasCompanion_pow, smul_eq_mul, Matrix.one_apply]
    push_cast
    fin_cases i <;> fin_cases j
    · simp
    · simpa using h'.mul_left params.q
    · simpa using h'
    · simpa using h'.mul_left params.p
  have h10 := pow_sub_smul_one_dvd hs _ _ hAY 1 0
  rw [← pow_mul, lucasCompanion_pow, smul_pow, one_pow, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide), smul_zero, sub_zero] at h10
  simpa using h10

-- `q ^ j ∣ U_{q ^ (j - 1) k}` whenever `q ∣ U_k` and `j ≥ 1`.
private theorem pow_dvd_lucasU (params : LucasSequenceParams) {q k : ℕ}
    (hk : (q : ℤ) ∣ lucasU params k) :
    ∀ j, 1 ≤ j → ((q ^ j : ℕ) : ℤ) ∣ lucasU params (q ^ (j - 1) * k) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simpa using hk
  | succ j hj ih =>
    have := lift params hj ih
    rwa [show q ^ (j - 1) * k * q = q ^ (j + 1 - 1) * k by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]; ring] at this

/-! ### Ranks of appearance -/

-- An element `m ∣ n` of the index-divisible set lies in it once every prime power `q ^ j ∣ m`
-- divides some `U_s` with `gcd(n, s) ∣ m`.
private theorem mem_of_gcd_dvd (params : LucasSequenceParams) {n m : ℕ}
    (hn : n ∈ lucasIndexDivisibleSet params) (hmn : m ∣ n) (hm : 0 < m)
    (H : ∀ q j : ℕ, q.Prime → 1 ≤ j → q ^ j ∣ m →
      ∃ s, 0 < s ∧ ((q ^ j : ℕ) : ℤ) ∣ lucasU params s ∧ Nat.gcd n s ∣ m) :
    m ∈ lucasIndexDivisibleSet params := by
  have hrank := (lucasRankOfAppearance_properties params).1
  have hmQ : IsCoprime (m : ℤ) params.q :=
    hn.2.1.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hmn)
  refine ⟨hm, hmQ, Int.natCast_dvd.mpr ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun q j hq hqj =>
    Int.natCast_dvd.mp ?_)⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  obtain ⟨s, hs, hqs, hgcd⟩ := H q j hq hj hqj
  have hr : 0 < q ^ j := pow_pos hq.pos j
  have hcop : Int.gcd ((q ^ j : ℕ) : ℤ) params.q = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp
      (hmQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hqj))
  have h1 : lucasRankOfAppearance params (q ^ j) ∣ n :=
    (hrank _ _ hr hn.1 hcop).mp
      ((Int.natCast_dvd_natCast.mpr (hqj.trans hmn)).trans hn.2.2)
  have h2 : lucasRankOfAppearance params (q ^ j) ∣ s := (hrank _ _ hr hs hcop).mp hqs
  exact (hrank _ _ hr hm hcop).mpr ((Nat.dvd_gcd h1 h2).trans hgcd)

/-! ### An index for each prime -/

-- For a prime `q ∤ Q`, an index `k ≤ q + 1` with `q ∣ U_k` and `q ^ 2 ∤ k`: `k = q - (D/q)` for odd
-- `q`, and `k = 2` or `k = 3` for `q = 2`.
private theorem exists_index (params : LucasSequenceParams) {q : ℕ} (hq : q.Prime)
    (hqQ : ¬ (q : ℤ) ∣ params.q) :
    ∃ k, 0 < k ∧ (q : ℤ) ∣ lucasU params k ∧ ¬ q ^ 2 ∣ k ∧ k ≤ q + 1 ∧
      (q = 2 → (Even params.p ∧ k = 2) ∨ (Odd params.p ∧ k = 3)) ∧
      (¬ (q : ℤ) ∣ params.p ^ 2 - 4 * params.q → Nat.Coprime k q) := by
  rcases eq_or_ne q 2 with rfl | hq2
  · have hQodd : Odd params.q := by
      rcases Int.even_or_odd params.q with h | h
      · exact absurd (even_iff_two_dvd.mp h) (by exact_mod_cast hqQ)
      · exact h
    rcases Int.even_or_odd params.p with hP | hP
    · refine ⟨2, two_pos, ?_, by norm_num, by norm_num, fun _ => Or.inl ⟨hP, rfl⟩, fun hD => ?_⟩
      · rw [lucasU_two]
        exact_mod_cast even_iff_two_dvd.mp hP
      · exfalso
        apply hD
        obtain ⟨t, ht⟩ := hP
        exact ⟨2 * t * t - 2 * params.q, by rw [ht]; push_cast; ring⟩
    · refine ⟨3, by norm_num, ?_, by norm_num, by norm_num, fun _ => Or.inr ⟨hP, rfl⟩,
        fun _ => by norm_num⟩
      rw [lucasU_three]
      exact_mod_cast even_iff_two_dvd.mp (hP.pow.sub_odd hQodd)
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hdiv := (lucasRankOfAppearance_properties params).2.1 q hq hq2 hqQ
    rcases jacobiSym.trichotomy (params.p ^ 2 - 4 * params.q) q with hJ | hJ | hJ <;>
      rw [hJ] at hdiv
    · refine ⟨q, hq.pos, by simpa using hdiv, ?_, by omega, fun h => absurd h hq2, fun hD => ?_⟩
      · intro h
        have := Nat.le_of_dvd hq.pos h
        have h3q : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
        omega
      · exfalso
        have : NeZero q := ⟨hq.ne_zero⟩
        have hg := jacobiSym.eq_zero_iff_not_coprime.mp hJ
        apply hg
        have := Int.isCoprime_iff_gcd_eq_one.mp
          ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hq)).mpr hD)
        rwa [Int.gcd_comm] at this
    · refine ⟨q - 1, by omega, ?_, ?_, by omega, fun h => absurd h hq2, fun _ => ?_⟩
      · have h1 : ((q : ℤ) - 1).toNat = q - 1 := by omega
        simpa [h1] using hdiv
      · intro h
        have := Nat.le_of_dvd (by omega) h
        have h3q : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
        omega
      · rw [Nat.coprime_comm, Nat.coprime_self_sub_right (by omega)]
        exact Nat.coprime_one_right q
    · refine ⟨q + 1, by omega, ?_, ?_, le_refl _, fun h => absurd h hq2, fun _ => ?_⟩
      · have h1 : ((q : ℤ) - -1).toNat = q + 1 := by omega
        simpa [h1] using hdiv
      · intro h
        have := Nat.le_of_dvd (by omega) h
        have h3q : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
        omega
      · rw [Nat.coprime_comm, Nat.coprime_self_add_right]
        exact Nat.coprime_one_right q

/-! ### Multiplying by a prime and dividing by one -/

-- Smyth's Theorem 1 (a), one direction: if `m` lies in the set and a prime `p` divides `D U_m`,
-- then `m p` lies in the set.
private theorem mul_mem_of_dvd (params : LucasSequenceParams) (hcop : IsCoprime params.p params.q)
    {m p : ℕ} (hm : m ∈ lucasIndexDivisibleSet params) (hp : p.Prime)
    (hpD : (p : ℤ) ∣ (params.p ^ 2 - 4 * params.q) * lucasU params m) :
    m * p ∈ lucasIndexDivisibleSet params := by
  have hrank := (lucasRankOfAppearance_properties params).1
  have hgcdPQ : Int.gcd params.p params.q = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpQ : ¬ (p : ℤ) ∣ params.q := by
    intro hpq
    have hU : ¬ (p : ℤ) ∣ lucasU params m :=
      (lucasRankOfAppearance_properties params).2.2.2.2.2.2.2.2.1 hgcdPQ p hp hpq m hm.1
    have hP : ¬ (p : ℤ) ∣ params.p := fun hpp => hpZ.not_isUnit (hcop.isUnit_of_dvd' hpp hpq)
    have hD : ¬ (p : ℤ) ∣ params.p ^ 2 - 4 * params.q := by
      intro hd
      have : (p : ℤ) ∣ params.p ^ 2 := by simpa using dvd_add hd (hpq.mul_left 4)
      exact hP (hpZ.dvd_of_dvd_pow this)
    rcases hpZ.dvd_or_dvd hpD with h | h
    · exact hD h
    · exact hU h
  have hpgcd : Int.gcd p params.q = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ((Prime.coprime_iff_not_dvd hpZ).mpr hpQ)
  have hpcop : IsCoprime (p : ℤ) params.q := Int.isCoprime_iff_gcd_eq_one.mpr hpgcd
  have hmp0 : 0 < m * p := Nat.mul_pos hm.1 hp.pos
  refine ⟨hmp0, by push_cast; exact hm.2.1.mul_left hpcop,
    Int.natCast_dvd.mpr ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun r k hr hrk =>
      Int.natCast_dvd.mp ?_)⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hrk0 : 0 < r ^ k := pow_pos hr.pos k
  by_cases hrp : r = p
  · subst hrp
    have hk1 : r ^ (k - 1) ∣ m := by
      have : r ^ (k - 1) * r ∣ m * r := by rwa [← pow_succ, Nat.sub_add_cancel hk]
      exact Nat.dvd_of_mul_dvd_mul_right hr.pos this
    rcases Nat.lt_or_ge 1 k with hk2 | hk2
    · have hmU : ((r ^ (k - 1) : ℕ) : ℤ) ∣ lucasU params m :=
        (Int.natCast_dvd_natCast.mpr hk1).trans hm.2.2
      have := lift params (by omega : 1 ≤ k - 1) hmU
      rwa [Nat.sub_add_cancel hk] at this
    · obtain rfl : k = 1 := by omega
      rw [pow_one]
      rcases hpZ.dvd_or_dvd hpD with hD | hU
      · have hρ := (lucasRankOfAppearance_properties params).2.2.1 r hr hD hpQ
        exact (hrank _ _ hr.pos hmp0 hpgcd).mpr (by rw [hρ]; exact dvd_mul_left r m)
      · have := (hrank _ _ hr.pos hm.1 hpgcd).mp hU
        exact (hrank _ _ hr.pos hmp0 hpgcd).mpr (this.mul_right r)
  · have hcp : Nat.Coprime (r ^ k) p :=
      Nat.Coprime.pow_left k ((Nat.coprime_primes hr hp).mpr hrp)
    have hrm : r ^ k ∣ m := hcp.dvd_of_dvd_mul_right hrk
    have hrQ : Int.gcd ((r ^ k : ℕ) : ℤ) params.q = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp
        (hm.2.1.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hrm))
    have h1 := (hrank _ _ hrk0 hm.1 hrQ).mp
      ((Int.natCast_dvd_natCast.mpr hrm).trans hm.2.2)
    exact (hrank _ _ hrk0 hmp0 hrQ).mpr (h1.mul_right p)

-- Smyth's Theorem 1 (a), the other direction: if `m` and `m p` lie in the set, with `p` prime,
-- then `p` divides `D U_m`.
private theorem dvd_of_mul_mem (params : LucasSequenceParams) {m p : ℕ}
    (hm : m ∈ lucasIndexDivisibleSet params) (hp : p.Prime)
    (hmp : m * p ∈ lucasIndexDivisibleSet params) :
    (p : ℤ) ∣ (params.p ^ 2 - 4 * params.q) * lucasU params m := by
  have hrank := (lucasRankOfAppearance_properties params).1
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_contra hnot
  have hD : ¬ (p : ℤ) ∣ params.p ^ 2 - 4 * params.q := fun h => hnot (h.mul_right _)
  have hU : ¬ (p : ℤ) ∣ lucasU params m := fun h => hnot (h.mul_left _)
  have hpQ : ¬ (p : ℤ) ∣ params.q := by
    intro h
    have : (p : ℤ) ∣ ((m * p : ℕ) : ℤ) := by push_cast; exact dvd_mul_left _ _
    exact hpZ.not_isUnit (hmp.2.1.isUnit_of_dvd' this h)
  have hpgcd := Int.isCoprime_iff_gcd_eq_one.mp ((Prime.coprime_iff_not_dvd hpZ).mpr hpQ)
  obtain ⟨k, hk0, hkU, -, -, -, hkcop⟩ := exists_index params hp hpQ
  have hcopk : Nat.Coprime p k := (hkcop hD).symm
  have h1 : lucasRankOfAppearance params p ∣ m * p :=
    (hrank _ _ hp.pos hmp.1 hpgcd).mp
      ((Int.natCast_dvd_natCast.mpr (dvd_mul_left p m)).trans hmp.2.2)
  have h2 : lucasRankOfAppearance params p ∣ k := (hrank _ _ hp.pos hk0 hpgcd).mp hkU
  have h3 : lucasRankOfAppearance params p ∣ m := by
    have := Nat.dvd_gcd h1 h2
    rw [Nat.Coprime.gcd_mul_right_cancel m hcopk] at this
    exact this.trans (Nat.gcd_dvd_left m k)
  exact hU ((hrank _ _ hp.pos hm.1 hpgcd).mpr h3)

/-! ### Residues modulo `12` -/

-- The residues of `P`, `Q` and `U_1, …, U_12` modulo `12` decide whether `6` and `12` are basic
-- elements, as the private `residues` of `LucasPeriodAverageMemLucasPeriodSetOfTwoThreeSmooth.lean`
-- decide its cases.

-- The Lucas sequence over a commutative ring, as the pairs `(U_k, U_{k+1})`.
private def lucPair {R : Type*} [CommRing R] (a b : R) : ℕ → R × R
  | 0 => (0, 1)
  | k + 1 =>
    match lucPair a b k with
    | (x, y) => (y, a * y - b * x)

private theorem lucPair_eq {R : Type*} [CommRing R] (params : LucasSequenceParams) (k : ℕ) :
    lucPair (params.p : R) (params.q : R) k =
      (((lucasU params k : ℤ) : R), ((lucasU params (k + 1) : ℤ) : R)) := by
  induction k with
  | zero => simp [lucPair, lucasU_zero, lucasU_one]
  | succ k ih =>
    rw [lucPair, ih]
    simp only [Prod.mk.injEq, true_and]
    rw [show k + 1 + 1 = k + 2 by omega, lucasU_add_two]
    push_cast
    ring

-- Congruences modulo `6` read off the residue modulo `12`.
private theorem modEq_six_iff (z : ℤ) (c : ℕ) (hc : c < 6) :
    z ≡ c [ZMOD 6] ↔ (z : ZMod 12).val % 6 = c := by
  have hv : (((z : ZMod 12).val : ℕ) : ℤ) = z % 12 := ZMod.val_intCast z
  have h6 : z % 6 = z % 12 % 6 := (Int.emod_emod_of_dvd z (by norm_num)).symm
  unfold Int.ModEq
  omega

-- Membership of a divisor `d` of `12` read off the residues modulo `12`.
private theorem mem_iff_val (params : LucasSequenceParams) {d : ℕ} (hd : d ∣ 12) (hd0 : 0 < d) :
    d ∈ lucasIndexDivisibleSet params ↔
      Nat.Coprime d (params.q : ZMod 12).val ∧
        d ∣ (lucPair (params.p : ZMod 12) (params.q : ZMod 12) d).1.val := by
  have hv (z : ℤ) : (((z : ZMod 12).val : ℕ) : ℤ) = z % 12 := ZMod.val_intCast z
  obtain ⟨e, he⟩ := hd
  have hd' : (d : ℤ) ∣ 12 := ⟨e, by exact_mod_cast he⟩
  have hdvd (z : ℤ) : (d : ℤ) ∣ z ↔ d ∣ (z : ZMod 12).val := by
    rw [← Int.natCast_dvd_natCast, hv, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero,
      Int.emod_emod_of_dvd z hd']
  have hcop (z : ℤ) : IsCoprime (d : ℤ) z ↔ Nat.Coprime d (z : ZMod 12).val := by
    have hz : z = z % 12 + (d : ℤ) * ((e : ℤ) * (z / 12)) := by
      have h1 := Int.emod_add_mul_ediv z 12
      have he' : (12 : ℤ) = d * e := by exact_mod_cast he
      rw [← mul_assoc, ← he']
      linarith
    conv_lhs => rw [hz]
    rw [IsCoprime.add_mul_left_right_iff, ← hv, Nat.isCoprime_iff_coprime]
  rw [lucPair_eq, ← hcop, ← hdvd]
  exact ⟨fun h => h.2, fun h => ⟨hd0, h⟩⟩

-- The four facts about residues modulo `12` behind `six_mem`, `twelve_mem`, `basic_six` and
-- `basic_twelve`, checked over all `144` pairs of residues.
private theorem decide_six : ∀ a b : ZMod 12, a.val % 6 = 3 → (b.val % 6 = 1 ∨ b.val % 6 = 5) →
    Nat.Coprime 6 b.val ∧ 6 ∣ (lucPair a b 6).1.val := by
  decide

private theorem decide_twelve : ∀ a b : ZMod 12, (a.val % 6 = 1 ∨ a.val % 6 = 5) →
    b.val % 6 = 5 → Nat.Coprime 12 b.val ∧ 12 ∣ (lucPair a b 12).1.val := by
  decide

private theorem decide_basic_six : ∀ a b : ZMod 12,
    (Nat.Coprime 6 b.val ∧ 6 ∣ (lucPair a b 6).1.val) →
    ¬ (Nat.Coprime 2 b.val ∧ 2 ∣ (lucPair a b 2).1.val) →
    ¬ (Nat.Coprime 3 b.val ∧ 3 ∣ (lucPair a b 3).1.val) →
    a.val % 6 = 3 ∧ (b.val % 6 = 1 ∨ b.val % 6 = 5) := by
  decide

private theorem decide_basic_twelve : ∀ a b : ZMod 12,
    (Nat.Coprime 12 b.val ∧ 12 ∣ (lucPair a b 12).1.val) →
    ¬ (Nat.Coprime 4 b.val ∧ 4 ∣ (lucPair a b 4).1.val) →
    ¬ (Nat.Coprime 6 b.val ∧ 6 ∣ (lucPair a b 6).1.val) →
    (a.val % 6 = 1 ∨ a.val % 6 = 5) ∧ b.val % 6 = 5 := by
  decide

private theorem six_mem (params : LucasSequenceParams) (hP : params.p ≡ 3 [ZMOD 6])
    (hQ : -params.q ≡ 1 [ZMOD 6] ∨ -params.q ≡ -1 [ZMOD 6]) :
    6 ∈ lucasIndexDivisibleSet params := by
  rw [mem_iff_val params (by norm_num) (by norm_num)]
  have hP' : params.p ≡ ((3 : ℕ) : ℤ) [ZMOD 6] := by exact_mod_cast hP
  refine decide_six _ _ ((modEq_six_iff _ 3 (by norm_num)).mp hP') ?_
  have : params.q ≡ ((1 : ℕ) : ℤ) [ZMOD 6] ∨ params.q ≡ ((5 : ℕ) : ℤ) [ZMOD 6] := by
    unfold Int.ModEq at hQ ⊢
    push_cast
    omega
  rcases this with h | h
  · exact Or.inl ((modEq_six_iff _ 1 (by norm_num)).mp h)
  · exact Or.inr ((modEq_six_iff _ 5 (by norm_num)).mp h)

private theorem twelve_mem (params : LucasSequenceParams)
    (hP : params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) (hQ : -params.q ≡ 1 [ZMOD 6]) :
    12 ∈ lucasIndexDivisibleSet params := by
  rw [mem_iff_val params (by norm_num) (by norm_num)]
  have hP' : params.p ≡ ((1 : ℕ) : ℤ) [ZMOD 6] ∨ params.p ≡ ((5 : ℕ) : ℤ) [ZMOD 6] := by
    unfold Int.ModEq at hP ⊢
    push_cast
    omega
  have hQ' : params.q ≡ ((5 : ℕ) : ℤ) [ZMOD 6] := by
    unfold Int.ModEq at hQ ⊢
    push_cast
    omega
  refine decide_twelve _ _ ?_ ((modEq_six_iff _ 5 (by norm_num)).mp hQ')
  rcases hP' with h | h
  · exact Or.inl ((modEq_six_iff _ 1 (by norm_num)).mp h)
  · exact Or.inr ((modEq_six_iff _ 5 (by norm_num)).mp h)

private theorem basic_six (params : LucasSequenceParams) (h6 : 6 ∈ lucasIndexDivisibleSet params)
    (h2 : 2 ∉ lucasIndexDivisibleSet params) (h3 : 3 ∉ lucasIndexDivisibleSet params) :
    params.p ≡ 3 [ZMOD 6] ∧ (-params.q ≡ 1 [ZMOD 6] ∨ -params.q ≡ -1 [ZMOD 6]) := by
  rw [mem_iff_val params (by norm_num) (by norm_num)] at h6 h2 h3
  obtain ⟨hP, hQ⟩ := decide_basic_six _ _ h6 h2 h3
  have hP' := (modEq_six_iff params.p 3 (by norm_num)).mpr hP
  refine ⟨by exact_mod_cast hP', ?_⟩
  rcases hQ with h | h
  · have h' := (modEq_six_iff params.q 1 (by norm_num)).mpr h
    unfold Int.ModEq at h' ⊢
    right
    push_cast at h'
    omega
  · have h' := (modEq_six_iff params.q 5 (by norm_num)).mpr h
    unfold Int.ModEq at h' ⊢
    left
    push_cast at h'
    omega

private theorem basic_twelve (params : LucasSequenceParams)
    (h12 : 12 ∈ lucasIndexDivisibleSet params) (h4 : 4 ∉ lucasIndexDivisibleSet params)
    (h6 : 6 ∉ lucasIndexDivisibleSet params) :
    (params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ -params.q ≡ 1 [ZMOD 6] := by
  rw [mem_iff_val params (by norm_num) (by norm_num)] at h12 h4 h6
  obtain ⟨hP, hQ⟩ := decide_basic_twelve _ _ h12 h4 h6
  have hQ' := (modEq_six_iff params.q 5 (by norm_num)).mpr hQ
  refine ⟨?_, ?_⟩
  · rcases hP with h | h
    · have h' := (modEq_six_iff params.p 1 (by norm_num)).mpr h
      exact Or.inl (by exact_mod_cast h')
    · have h' := (modEq_six_iff params.p 5 (by norm_num)).mpr h
      unfold Int.ModEq at h' ⊢
      right
      push_cast at h'
      omega
  · unfold Int.ModEq at hQ' ⊢
    push_cast at hQ'
    omega

/-! ### The descent -/

-- For `n > 1` in the set, either `n / p` lies in the set for some prime `p ∣ n`, or `n` is `6` or
-- `12` with none of `n / 2` and `n / 3` in the set. Remove the largest prime factor `p` of `n`: a
-- prime power `q ^ j ∣ n / p` divides `U_s` for `s = q ^ (j - 1) k_q`, and `gcd(n, s) ∣ n / p`
-- except when `p = 3`, `q = 2`, `k_2 = 3` and `9 ∤ n`. Then `n = 2 ^ i · 3`, and `n / 2` lies in
-- the set when `8 ∣ n`.
private theorem descent (params : LucasSequenceParams) {n : ℕ}
    (hn : n ∈ lucasIndexDivisibleSet params) (hn1 : 1 < n) :
    (∃ p, p.Prime ∧ p ∣ n ∧ n / p ∈ lucasIndexDivisibleSet params) ∨
      (n = 6 ∧ 2 ∉ lucasIndexDivisibleSet params ∧ 3 ∉ lucasIndexDivisibleSet params) ∨
      (n = 12 ∧ 4 ∉ lucasIndexDivisibleSet params ∧ 6 ∉ lucasIndexDivisibleSet params) := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn1
  obtain ⟨p, hpmem, hle'⟩ : ∃ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q ≤ p :=
    ⟨_, Finset.max'_mem _ hne, fun q hq => Finset.le_max' _ q hq⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
  have hle : ∀ q, q.Prime → q ∣ n → q ≤ p := fun q hq hqn =>
    hle' q (Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩)
  have hnQ : ∀ q, q.Prime → q ∣ n → ¬ (q : ℤ) ∣ params.q := fun q hq hqn h =>
    (Nat.prime_iff_prime_int.mp hq).not_isUnit
      (hn.2.1.isUnit_of_dvd' (Int.natCast_dvd_natCast.mpr hqn) h)
  have hdivpos : ∀ r, r.Prime → r ∣ n → 0 < n / r := fun r hr hrn =>
    Nat.div_pos (Nat.le_of_dvd (by omega) hrn) hr.pos
  have hdvdn : ∀ {r q j : ℕ}, r ∣ n → 1 ≤ j → q ^ j ∣ n / r → q ∣ n := fun hrn hj hqj =>
    (dvd_pow_self _ (by omega)).trans (hqj.trans (Nat.div_dvd_of_dvd hrn))
  by_cases hex : p = 3 ∧ Odd params.p ∧ 2 ∣ n ∧ ¬ 9 ∣ n
  · obtain ⟨hp3, hPodd, h2n, h9⟩ := hex
    subst hp3
    have h3n : 3 ∣ n := hpn
    have h23 : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = 3 := fun q hq hqn => by
      have := hle q hq hqn
      have := hq.two_le
      interval_cases q <;> simp_all
    obtain ⟨k2, -, hk2U, -, -, hk2, -⟩ :=
      exists_index params Nat.prime_two (hnQ 2 Nat.prime_two h2n)
    have hk23 : k2 = 3 := by
      rcases hk2 rfl with ⟨he, -⟩ | ⟨-, h⟩
      · exact absurd he (Int.not_even_iff_odd.mpr hPodd)
      · exact h
    subst hk23
    have h3half : 3 ∣ n / 2 :=
      Nat.Coprime.dvd_of_dvd_mul_right (by norm_num : Nat.Coprime 3 2)
        (by rwa [Nat.div_mul_cancel h2n])
    by_cases h8 : 8 ∣ n
    · left
      refine ⟨2, Nat.prime_two, h2n, mem_of_gcd_dvd params hn (Nat.div_dvd_of_dvd h2n)
        (hdivpos 2 Nat.prime_two h2n) fun q j hq hj hqj => ?_⟩
      rcases h23 q hq (hdvdn h2n hj hqj) with rfl | rfl
      · refine ⟨2 ^ (j - 1) * 3, by positivity, pow_dvd_lucasU params hk2U j hj,
          (Nat.gcd_dvd_right _ _).trans ?_⟩
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ (by norm_num))
          ((pow_dvd_pow 2 (Nat.sub_le j 1)).trans hqj) h3half
      · have hj1 : j = 1 := by
          by_contra hj1
          apply h9
          exact (pow_dvd_pow 3 (by omega : 2 ≤ j)).trans (hqj.trans (Nat.div_dvd_of_dvd h2n))
        subst hj1
        obtain ⟨k, hk0, hkU, -, hkle, -, -⟩ :=
          exists_index params Nat.prime_three (hnQ 3 Nat.prime_three h3n)
        have hk12 : k ∣ 12 := by
          have hk1 : k ≠ 1 := by
            rintro rfl
            simp [lucasU_one] at hkU
          rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl <;> norm_num
        have h4half : 4 ∣ n / 2 :=
          Nat.dvd_of_mul_dvd_mul_right two_pos (by rwa [Nat.div_mul_cancel h2n])
        refine ⟨3 ^ (1 - 1) * k, by simpa using hk0, pow_dvd_lucasU params hkU 1 le_rfl,
          (Nat.gcd_dvd_right _ _).trans ?_⟩
        simpa using hk12.trans
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) h4half h3half)
    · have h12 : n ∣ 12 := by
        refine (Nat.dvd_iff_prime_pow_dvd_dvd 12 n).mpr fun r i hr hri => ?_
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp
        have hrn : r ∣ n := (dvd_pow_self r (by omega)).trans hri
        rcases h23 r hr hrn with rfl | rfl
        · have : i ≤ 2 := by
            by_contra h
            exact h8 ((pow_dvd_pow 2 (by omega : 3 ≤ i)).trans hri)
          exact (pow_dvd_pow 2 this).trans (by norm_num)
        · have : i ≤ 1 := by
            by_contra h
            exact h9 ((pow_dvd_pow 3 (by omega : 2 ≤ i)).trans hri)
          exact (pow_dvd_pow 3 this).trans (by norm_num)
      have h6n : 6 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2n h3n
      have hn12 : n = 6 ∨ n = 12 := by
        have := Nat.le_of_dvd (by norm_num) h12
        interval_cases n <;> simp_all
      rcases hn12 with rfl | rfl
      · by_cases h3 : 3 ∈ lucasIndexDivisibleSet params
        · exact Or.inl ⟨2, Nat.prime_two, by norm_num, by simpa using h3⟩
        by_cases h2 : 2 ∈ lucasIndexDivisibleSet params
        · exact Or.inl ⟨3, Nat.prime_three, by norm_num, by simpa using h2⟩
        exact Or.inr (Or.inl ⟨rfl, h2, h3⟩)
      · by_cases h6 : 6 ∈ lucasIndexDivisibleSet params
        · exact Or.inl ⟨2, Nat.prime_two, by norm_num, by simpa using h6⟩
        by_cases h4 : 4 ∈ lucasIndexDivisibleSet params
        · exact Or.inl ⟨3, Nat.prime_three, by norm_num, by simpa using h4⟩
        exact Or.inr (Or.inr ⟨rfl, h4, h6⟩)
  · left
    refine ⟨p, hp, hpn, mem_of_gcd_dvd params hn (Nat.div_dvd_of_dvd hpn) (hdivpos p hp hpn)
      fun q j hq hj hqj => ?_⟩
    have hqn : q ∣ n := hdvdn hpn hj hqj
    obtain ⟨k, hk0, hkU, hk2, hkle, hk2case, -⟩ := exists_index params hq (hnQ q hq hqn)
    refine ⟨q ^ (j - 1) * k, Nat.mul_pos (pow_pos hq.pos _) hk0, pow_dvd_lucasU params hkU j hj,
      ?_⟩
    have hnm : n = n / p * p := (Nat.div_mul_cancel hpn).symm
    rcases eq_or_ne q p with hqp | hqp
    · subst hqp
      obtain ⟨k', hk'cop, hk'dvd⟩ : ∃ k', Nat.Coprime q k' ∧ q ^ (j - 1) * k ∣ q ^ j * k' := by
        by_cases hqk : q ∣ k
        · obtain ⟨k', rfl⟩ := hqk
          refine ⟨k', (Nat.Prime.coprime_iff_not_dvd hq).mpr fun h => hk2 ?_, ?_⟩
          · rw [sq]
            exact Nat.mul_dvd_mul_left q h
          · rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
        · exact ⟨k, (Nat.Prime.coprime_iff_not_dvd hq).mpr hqk,
            Nat.mul_dvd_mul_right (pow_dvd_pow q (Nat.sub_le j 1)) k⟩
      obtain ⟨t, ht⟩ := hqj
      have hval : Nat.gcd n (q ^ j * k') = q ^ j * Nat.gcd t k' := by
        rw [hnm, ht, show q ^ j * t * q = q ^ j * (t * q) by ring, Nat.gcd_mul_left,
          Nat.Coprime.gcd_mul_right_cancel t hk'cop]
      refine (Nat.gcd_dvd_gcd_of_dvd_right n hk'dvd).trans ?_
      rw [hval, ht]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left t k')
    · have hqlt : q < p := lt_of_le_of_ne (hle q hq hqn) hqp
      by_cases hpk : p ∣ k
      · have hpk' : p ≤ k := Nat.le_of_dvd hk0 hpk
        rcases eq_or_ne q 2 with rfl | hq2
        · have hp3 : p = 3 := by omega
          have hk3 : k = 3 := by
            rw [hp3] at hpk
            omega
          have hPodd : Odd params.p := by
            rcases hk2case rfl with ⟨-, h⟩ | ⟨h, -⟩
            · omega
            · exact h
          have h9 : 9 ∣ n := by
            by_contra h9
            exact hex ⟨hp3, hPodd, hqn, h9⟩
          have h3m : 3 ∣ n / p := by
            rw [hp3] at hnm ⊢
            exact Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 3) (by rw [← hnm]; exact h9)
          refine (Nat.gcd_dvd_right _ _).trans ?_
          rw [hk3]
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ (by norm_num))
            ((pow_dvd_pow 2 (Nat.sub_le j 1)).trans hqj) h3m
        · exfalso
          have hpq1 : p = q + 1 := by omega
          have hpeven : Even p := hpq1 ▸ (hq.odd_of_ne_two hq2).add_one
          have := (Nat.Prime.even_iff hp).mp hpeven
          have := hq.two_le
          omega
      · have hcop : Nat.Coprime p (q ^ (j - 1) * k) :=
          Nat.Coprime.mul_right
            (Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp)))
            ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk)
        rw [show Nat.gcd n (q ^ (j - 1) * k) = Nat.gcd (n / p * p) (q ^ (j - 1) * k) by
          rw [← hnm], Nat.Coprime.gcd_mul_right_cancel (n / p) hcop]
        exact Nat.gcd_dvd_left _ _

/-! ### Chains -/

-- `D = 1` forces `Q` to be even: with `P = 2t + 1`, `Q = t (t + 1)`.
private theorem even_q_of_discr_eq_one (params : LucasSequenceParams)
    (hD : params.p ^ 2 - 4 * params.q = 1) : Even params.q := by
  rcases Int.even_or_odd params.p with ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso
    have : (4 : ℤ) ∣ 1 := ⟨t ^ 2 - params.q, by rw [← hD, ht]; ring⟩
    norm_num at this
  · have hq : params.q = t * (t + 1) := by
      rw [ht] at hD
      linarith
    rw [hq]
    exact Int.even_mul_succ_self t

/-- **Smyth's description of the indices $n$ with $n \mid U_n$, for every coprime pair.** Let
$P, Q$ be coprime integers with $Q \ne 0$, let $U = U(P, Q)$ be their Lucas sequence, given by
$U_0 = 0$, $U_1 = 1$ and $U_{k+2} = P U_{k+1} - Q U_k$, write $a = P$, $b = -Q$ and
$D = P^2 - 4Q$, and let $T(U)$ be the set of positive integers $n$ coprime to $Q$ with
$n \mid U_n$. Call $q_0$ admissible if $q_0 = 1$, or $q_0 = 6$ with $a \equiv 3$ and
$b \equiv \pm 1 \pmod 6$, or $q_0 = 12$ with $a \equiv \pm 1$ and $b \equiv 1 \pmod 6$. Call a
finite list of primes $q_1, \dots, q_r$ ($r \ge 0$, repetitions allowed) a chain from $q_0$ if
$q_i \mid D \, U_{q_0 q_1 \cdots q_{i-1}}$ for each $i$. Then every admissible $q_0$ lies in
$T(U)$; a natural number $n$ lies in $T(U)$ if and only if $n = q_0 q_1 \cdots q_r$ for some
admissible $q_0$ and some chain $q_1, \dots, q_r$ from $q_0$; for every admissible $q_0$ and every
chain $q_1, \dots, q_r$ from $q_0$, each product $q_0 q_1 \cdots q_i$ with $0 \le i \le r$ lies in
$T(U)$; and if $D = 1$, then $T(U) = \{1\}$.

The pair $(P, Q)$ need not be nondegenerate.

Source: [C. Smyth, *The terms in Lucas sequences divisible by their indices* (Theorem 1, p. 2)
][smyth2010lucasindices] describes, for every integer pair $(P, Q)$, the set of $n \ge 1$ with
$n \mid U_n$. For coprime $P$ and $Q$ that set is $T(U)$, so Smyth's theorem gives the first three
statements. [M. Křížek and L. Somer, *Period Lengths Modulo n and Average of Terms of Second Order
Linear Recurrences* (Theorem 4.1, p. 34)][krizek2024periodlengths] states all four for
nondegenerate coprime pairs. -/
public theorem mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime (params : LucasSequenceParams)
    (hcop : IsCoprime params.p params.q) :
    let Q₀ : ℕ → Prop := fun q₀ => q₀ = 1 ∨
      (params.p ≡ 3 [ZMOD 6] ∧ (-params.q ≡ 1 [ZMOD 6] ∨ -params.q ≡ -1 [ZMOD 6]) ∧ q₀ = 6) ∨
      ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ -params.q ≡ 1 [ZMOD 6] ∧ q₀ = 12)
    let Chain : ℕ → List ℕ → Prop := fun q₀ qs => ∀ i (hi : i < qs.length),
      qs[i].Prime ∧
        (qs[i] : ℤ) ∣ (params.p ^ 2 - 4 * params.q) * lucasU params (q₀ * (qs.take i).prod)
    (∀ q₀, Q₀ q₀ → q₀ ∈ lucasIndexDivisibleSet params) ∧
    (∀ n, n ∈ lucasIndexDivisibleSet params ↔ ∃ q₀ qs, Q₀ q₀ ∧ Chain q₀ qs ∧ n = q₀ * qs.prod) ∧
    (∀ q₀ qs, Q₀ q₀ → Chain q₀ qs → ∀ i ≤ qs.length,
      q₀ * (qs.take i).prod ∈ lucasIndexDivisibleSet params) ∧
    (params.p ^ 2 - 4 * params.q = 1 → ∀ n, n ∈ lucasIndexDivisibleSet params ↔ n = 1) := by
  intro Q₀ Chain
  have hbase : ∀ q₀, Q₀ q₀ → q₀ ∈ lucasIndexDivisibleSet params := by
    rintro q₀ (rfl | ⟨hP, hQ, rfl⟩ | ⟨hP, hQ, rfl⟩)
    · exact ⟨one_pos, by simpa using isCoprime_one_left, by simp [lucasU_one]⟩
    · exact six_mem params hP hQ
    · exact twelve_mem params hP hQ
  have hprefix : ∀ q₀ qs, Q₀ q₀ → Chain q₀ qs → ∀ i ≤ qs.length,
      q₀ * (qs.take i).prod ∈ lucasIndexDivisibleSet params := by
    intro q₀ qs hq₀ hch i hi
    induction i with
    | zero => simpa using hbase q₀ hq₀
    | succ i ih =>
      have hi' : i < qs.length := by omega
      obtain ⟨hpr, hdvd⟩ := hch i hi'
      have := mul_mem_of_dvd params hcop (ih (by omega)) hpr hdvd
      rwa [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.prod_append,
        List.prod_singleton, ← mul_assoc]
  have hfwd : ∀ n, n ∈ lucasIndexDivisibleSet params →
      ∃ q₀ qs, Q₀ q₀ ∧ Chain q₀ qs ∧ n = q₀ * qs.prod := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge 1 n with hn1 | hn1
      · rcases descent params hn hn1 with ⟨p, hp, hpn, hm⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h4, h6⟩
        · obtain ⟨q₀, qs, hq₀, hch, hm_eq⟩ :=
            ih (n / p) (Nat.div_lt_self (by omega) hp.one_lt) hm
          refine ⟨q₀, qs ++ [p], hq₀, fun i hi => ?_, ?_⟩
          · rw [List.length_append, List.length_singleton] at hi
            rcases Nat.lt_or_ge i qs.length with hlt | hge
            · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
              exact hch i hlt
            · obtain rfl : i = qs.length := by omega
              rw [List.getElem_append_right (le_refl _), List.take_left' rfl]
              simp only [Nat.sub_self, List.getElem_singleton]
              refine ⟨hp, ?_⟩
              rw [← hm_eq]
              exact dvd_of_mul_mem params hm hp (by rwa [Nat.div_mul_cancel hpn])
          · rw [List.prod_append, List.prod_singleton, ← mul_assoc, ← hm_eq,
              Nat.div_mul_cancel hpn]
        · obtain ⟨hP, hQ⟩ := basic_six params hn h2 h3
          exact ⟨6, [], Or.inr (Or.inl ⟨hP, hQ, rfl⟩), fun i hi => absurd hi (by simp),
            by simp⟩
        · obtain ⟨hP, hQ⟩ := basic_twelve params hn h4 h6
          exact ⟨12, [], Or.inr (Or.inr ⟨hP, hQ, rfl⟩), fun i hi => absurd hi (by simp),
            by simp⟩
      · obtain rfl : n = 1 := by have := hn.1; omega
        exact ⟨1, [], Or.inl rfl, fun i hi => absurd hi (by simp), by simp⟩
  refine ⟨hbase, fun n => ⟨hfwd n, ?_⟩, hprefix, ?_⟩
  · rintro ⟨q₀, qs, hq₀, hch, rfl⟩
    simpa using hprefix q₀ qs hq₀ hch qs.length le_rfl
  · intro hD n
    refine ⟨fun hn => ?_, fun h => h ▸ ⟨one_pos, by simpa using isCoprime_one_left,
      by simp [lucasU_one]⟩⟩
    obtain ⟨q₀, qs, hq₀, hch, rfl⟩ := hfwd n hn
    obtain ⟨u, hu⟩ := even_q_of_discr_eq_one params hD
    have hq₀1 : q₀ = 1 := by
      rcases hq₀ with h | ⟨-, hQ, -⟩ | ⟨-, hQ, -⟩
      · exact h
      · exfalso
        unfold Int.ModEq at hQ
        omega
      · exfalso
        unfold Int.ModEq at hQ
        omega
    subst hq₀1
    cases qs with
    | nil => simp
    | cons q qs' =>
      exfalso
      obtain ⟨hpr, hdvd⟩ := hch 0 (by simp)
      simp only [List.getElem_cons_zero, List.take_zero, List.prod_nil, mul_one, hD,
        lucasU_one] at hdvd
      exact hpr.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))

-- Nondegeneracy is not needed: see `mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime`.
set_option linter.unusedVariables false in
/-- **Smyth's description of the indices $n$ with $n \mid U_n$.** Let $P, Q$ be coprime integers
with $Q \ne 0$ such that the Lucas pair $(P, Q)$ is nondegenerate, let $U = U(P, Q)$ be its Lucas
sequence, write $a = P$, $b = -Q$ (so that $U_{k+2} = a U_{k+1} + b U_k$) and $D = P^2 - 4Q$, and
let $T(U)$ be the set of positive integers $n$ coprime to $Q$ with $n \mid U_n$. Call $q_0$
admissible if $q_0 = 1$, or $q_0 = 6$ with $a \equiv 3$ and $b \equiv \pm 1 \pmod 6$, or
$q_0 = 12$ with $a \equiv \pm 1$ and $b \equiv 1 \pmod 6$. Call a finite list of primes
$q_1, \dots, q_r$ ($r \ge 0$, repetitions allowed) a chain from $q_0$ if
$q_i \mid D \, U_{q_0 q_1 \cdots q_{i-1}}$ for each $i$. Then every admissible $q_0$ lies in
$T(U)$; a natural number $n$ lies in $T(U)$ if and only if $n = q_0 q_1 \cdots q_r$ for some
admissible $q_0$ and some chain $q_1, \dots, q_r$ from $q_0$; for every admissible $q_0$ and every
chain $q_1, \dots, q_r$ from $q_0$, each product $q_0 q_1 \cdots q_i$ with $0 \le i \le r$ lies in
$T(U)$; and if $D = 1$, then $T(U) = \{1\}$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.1
(`integers-2024-A36-thm-4-1`). -/
@[nolint unusedArguments]
public theorem mem_lucasIndexDivisibleSet_iff_chain (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hcop : IsCoprime params.p params.q) :
    let Q₀ : ℕ → Prop := fun q₀ => q₀ = 1 ∨
      (params.p ≡ 3 [ZMOD 6] ∧ (-params.q ≡ 1 [ZMOD 6] ∨ -params.q ≡ -1 [ZMOD 6]) ∧ q₀ = 6) ∨
      ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ -params.q ≡ 1 [ZMOD 6] ∧ q₀ = 12)
    let Chain : ℕ → List ℕ → Prop := fun q₀ qs => ∀ i (hi : i < qs.length),
      qs[i].Prime ∧
        (qs[i] : ℤ) ∣ (params.p ^ 2 - 4 * params.q) * lucasU params (q₀ * (qs.take i).prod)
    (∀ q₀, Q₀ q₀ → q₀ ∈ lucasIndexDivisibleSet params) ∧
    (∀ n, n ∈ lucasIndexDivisibleSet params ↔ ∃ q₀ qs, Q₀ q₀ ∧ Chain q₀ qs ∧ n = q₀ * qs.prod) ∧
    (∀ q₀ qs, Q₀ q₀ → Chain q₀ qs → ∀ i ≤ qs.length,
      q₀ * (qs.take i).prod ∈ lucasIndexDivisibleSet params) ∧
    (params.p ^ 2 - 4 * params.q = 1 → ∀ n, n ∈ lucasIndexDivisibleSet params ↔ n = 1) :=
  mem_lucasIndexDivisibleSet_iff_chain_of_isCoprime params hcop

end

end MetaMathlibExt
