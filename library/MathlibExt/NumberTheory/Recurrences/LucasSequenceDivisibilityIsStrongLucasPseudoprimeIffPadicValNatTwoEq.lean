/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantGcd
public import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasRecurrenceShift
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
public import MathlibExt.NumberTheory.Recurrences.DegenerateLucasParameters
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceFirstKind
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceModThree
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
public import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsStrongLucasPseudoprimeNatAbsLucasU
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasPseudoprimeNatAbsLucasUTwoMulDiv
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUPseudoprimeCandidatesJacobiSym
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUTwoMulDivIsLucasPseudoprimeOfQEqOneOrNegOne
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceEqLcmAndIsSuperPseudoprimeIff
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility

/-! # Strong Lucas pseudoprimes via the $2$-adic valuation of ranks

This module proves `MetaMathlibExt.isStrongLucasPseudoprime_iff_padicValNat_two_eq`: for a
nondegenerate Lucas pair $(P, Q)$ and a Lucas pseudoprime $N$ with $\gcd(N, PQD) = 1$, the rank
of appearance of the exact prime power $p^k \parallel N$ equals that of $p$, and $N$ is a strong
Lucas pseudoprime exactly when the ranks of all prime factors of $N$ share one $2$-adic valuation.

The rank of every prime-power divisor of $N$ divides $N - (D/N)$, which is prime to $p$, so the
growth law for ranks of odd prime powers keeps the rank of $p^k$ at the rank of $p$. The
characterisation compares the $2$-adic valuations of the ranks with the factorisation
$U_{2m} = U_m V_m$ and the identity $V_m^2 - D U_m^2 = 4 Q^m$.

## References

- Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 3.14.
-/

namespace MetaMathlibExt

section Helpers

private theorem index_cast (L : LucasSequenceParams) (N : ℕ) (hN : 1 < N)
    (hD : IsCoprime (N : ℤ) (L.p ^ 2 - 4 * L.q)) :
    (lucasPseudoprimeIndex L N : ℤ) = (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N := by
  apply Int.toNat_of_nonneg
  rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hD.symm) with hj | hj
  · rw [hj]; omega
  · rw [hj]; omega

private theorem index_pos (L : LucasSequenceParams) (N : ℕ) (hN : 1 < N)
    (hD : IsCoprime (N : ℤ) (L.p ^ 2 - 4 * L.q)) : 0 < lucasPseudoprimeIndex L N := by
  have h := index_cast L N hN hD
  rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hD.symm) with hj | hj <;>
    rw [hj] at h <;> omega

private theorem prime_not_dvd_index (L : LucasSequenceParams) (N p : ℕ) (hN : 1 < N)
    (hD : IsCoprime (N : ℤ) (L.p ^ 2 - 4 * L.q)) (hp : p.Prime) (hpN : p ∣ N) :
    ¬ p ∣ lucasPseudoprimeIndex L N := by
  intro h
  have hZ : (p : ℤ) ∣ (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N := by
    rw [← index_cast L N hN hD]
    exact Int.natCast_dvd_natCast.mpr h
  have hj : (p : ℤ) ∣ jacobiSym (L.p ^ 2 - 4 * L.q) N := by
    simpa only [sub_sub_cancel] using (Int.natCast_dvd_natCast.mpr hpN).sub hZ
  have h1 : (p : ℤ) ∣ 1 := by
    rcases jacobiSym.eq_one_or_neg_one (Int.isCoprime_iff_gcd_eq_one.mp hD.symm) with h1 | h1 <;>
      rw [h1] at hj
    · exact hj
    · exact dvd_neg.mp hj
  exact hp.not_dvd_one (by exact_mod_cast h1)

private theorem rank_crit (L : LucasSequenceParams) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hc : IsCoprime (n : ℤ) L.q) :
    (n : ℤ) ∣ lucasU L m ↔ lucasRankOfAppearance L n ∣ m :=
  (lucasRankOfAppearance_properties L).1 n m hn hm (Int.isCoprime_iff_gcd_eq_one.mp hc)

private theorem two_adic (ρ s d : ℕ) (hρ0 : ρ ≠ 0) (hd : Odd d) (hρ : ρ ∣ 2 ^ s * d) :
    padicValNat 2 ρ ≤ s ∧ ρ ∣ 2 ^ padicValNat 2 ρ * d ∧
      ∀ e < padicValNat 2 ρ, ¬ ρ ∣ 2 ^ e * d := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hρ0
  have hv : padicValNat 2 (2 ^ a * u) = a := by
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (pow_ne_zero _ two_ne_zero) hu.pos.ne',
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hu.not_two_dvd_nat, add_zero]
  rw [hv]
  have hud : u ∣ d := (hu.coprime_two_right.pow_right s).dvd_of_dvd_mul_left
    ((dvd_mul_left u (2 ^ a)).trans hρ)
  have ha : 2 ^ a ∣ 2 ^ s := (hd.coprime_two_left.pow_left a).dvd_of_dvd_mul_right
    ((dvd_mul_right (2 ^ a) u).trans hρ)
  refine ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp ha, mul_dvd_mul_left _ hud, ?_⟩
  intro e he h
  have h2 : 2 ^ a ∣ 2 ^ e := (hd.coprime_two_left.pow_left a).dvd_of_dvd_mul_right
    ((dvd_mul_right (2 ^ a) u).trans h)
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2
  omega

private theorem dvd_of_ordProj_dvd (N : ℕ) (hN0 : N ≠ 0) (X : ℤ)
    (h : ∀ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℤ) ∣ X) : (N : ℤ) ∣ X := by
  apply Int.natCast_dvd.mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ N).mpr
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  have hpN : p ∣ N := (dvd_pow_self p hk).trans hpk
  have hpm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩
  have hkp : p ^ k ∣ p ^ N.factorization p :=
    Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hN0).mp hpk)
  exact Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr hkp).trans (h p hpm))

private theorem rank_ordProj_eq (L : LucasSequenceParams) (N : ℕ) (hN : IsLucasPseudoprime L N)
    (p : ℕ) (hp : p ∈ N.primeFactors) :
    lucasRankOfAppearance L (p ^ N.factorization p) = lucasRankOfAppearance L p := by
  obtain ⟨hNodd, hN1, -, hQD, hU⟩ := hN
  obtain ⟨hpp, hpN, hN0⟩ := Nat.mem_primeFactors.mp hp
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr hQD
  have hQ : IsCoprime (N : ℤ) L.q := hc.of_mul_right_left
  have hD := hc.of_mul_right_right
  have hidx := index_pos L N hN1 hD
  have hpQ : ¬ (p : ℤ) ∣ L.q := (Nat.prime_iff_prime_int.mp hpp).coprime_iff_not_dvd.mp
    (hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN))
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Odd 2) (hNodd.of_dvd_nat hpN)
  have key : ∀ j, j + 1 ≤ N.factorization p →
      lucasRankOfAppearance L (p ^ (j + 1)) = lucasRankOfAppearance L p := by
    intro j
    induction j with
    | zero => intro _; rw [zero_add, pow_one]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      by_contra hne
      have hv := (lucasRankOfAppearance_properties L).2.2.2.2.1 p (j + 1) hpp hp2 hpQ hprev hne
        (j + 1 + 1) (by omega)
      rw [show j + 1 + 1 - (j + 1) = 1 by omega, pow_one] at hv
      have hpow : p ^ (j + 1 + 1) ∣ N := (hpp.pow_dvd_iff_le_factorization hN0).mpr hj
      have hd := (rank_crit L _ _ (pow_pos hpp.pos _) hidx
        (hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpow))).mp
        ((Int.natCast_dvd_natCast.mpr hpow).trans hU)
      rw [hv] at hd
      exact prime_not_dvd_index L N p hN1 hD hpp hpN ((dvd_mul_right p _).trans hd)
  have hf : 1 ≤ N.factorization p := (hpp.dvd_iff_one_le_factorization hN0).mp hpN
  simpa only [Nat.sub_add_cancel hf] using key (N.factorization p - 1) (by omega)

end Helpers

@[expose] public section

/-- **Strong Lucas pseudoprimes via the $2$-adic valuation of ranks.** Let $P, Q$ be integers
such that the Lucas pair $(P, Q)$ is nondegenerate, let $D = P^2 - 4Q$, and let $\rho(m)$ be the
rank of appearance of $m$ in the Lucas sequence $U(P, Q)$. Let $N$ be a Lucas pseudoprime with
parameters $P, Q$ such that $\gcd(N, PQD) = 1$. Then $\rho(p^k) = \rho(p)$ for every prime $p$
dividing $N$, where $p^k$ is the exact power of $p$ dividing $N$; and $N$ is a strong Lucas
pseudoprime with parameters $P, Q$ if and only if the $2$-adic valuations $\nu_2(\rho(p))$ are
equal for all primes $p$ dividing $N$.

The source prints $\rho(p_i^{k_i}) = p_i$, which is false: for $(P, Q) = (1, -1)$ and
$N = 323 = 17 \cdot 19$ one has $\rho(17) = 9$ and $\rho(19) = 18$. The statement uses
$\rho(p_i)$, as in Theorems 3.16 and 3.17.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 3.14 (`integers-2025-A107-thm-3-14`). -/
public theorem isStrongLucasPseudoprime_iff_padicValNat_two_eq
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (N : ℕ)
    (hN : IsLucasPseudoprime L N)
    (hgcd : Int.gcd N (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1) :
    (∀ p ∈ N.primeFactors,
      lucasRankOfAppearance L (p ^ N.factorization p) = lucasRankOfAppearance L p) ∧
    (IsStrongLucasPseudoprime L N ↔ ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors,
      padicValNat 2 (lucasRankOfAppearance L p) = padicValNat 2 (lucasRankOfAppearance L q))
    := by
  have _ := hL
  have _ := hgcd
  have hpow := rank_ordProj_eq L N hN
  refine ⟨hpow, ?_⟩
  obtain ⟨hNodd, hN1, hNc, hQD, hU⟩ := hN
  have hN0 : N ≠ 0 := by omega
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr hQD
  have hQ : IsCoprime (N : ℤ) L.q := hc.of_mul_right_left
  have hidx := index_pos L N hN1 hc.of_mul_right_right
  constructor
  · rintro ⟨-, -, -, -, s, d, hd, -, hcase⟩
    suffices h : ∃ t, ∀ p ∈ N.primeFactors, padicValNat 2 (lucasRankOfAppearance L p) = t by
      obtain ⟨t, ht⟩ := h
      intro p hp q hq
      rw [ht p hp, ht q hq]
    rcases hcase with hUd | ⟨r, -, hV⟩
    · refine ⟨0, fun p hp => ?_⟩
      obtain ⟨hpp, hpN, -⟩ := Nat.mem_primeFactors.mp hp
      have hpc := hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN)
      have hρd := (rank_crit L p d hpp.pos hd.pos hpc).mp
        ((Int.natCast_dvd_natCast.mpr hpN).trans hUd)
      have hρ0 := (Nat.pos_of_dvd_of_pos hρd hd.pos).ne'
      have h := (two_adic _ 0 d hρ0 hd (by simpa only [pow_zero, one_mul] using hρd)).1
      omega
    · refine ⟨r + 1, fun p hp => ?_⟩
      obtain ⟨hpp, hpN, -⟩ := Nat.mem_primeFactors.mp hp
      have hpc := hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN)
      have hpZ := Nat.prime_iff_prime_int.mp hpp
      have hpV : (p : ℤ) ∣ lucasV L (2 ^ r * d) := (Int.natCast_dvd_natCast.mpr hpN).trans hV
      have hm0 : 0 < 2 ^ r * d := Nat.mul_pos (pow_pos two_pos r) hd.pos
      have hpU : ¬ (p : ℤ) ∣ lucasU L (2 ^ r * d) := by
        intro hpU
        have h4 : (p : ℤ) ∣ 4 * L.q ^ (2 ^ r * d) := by
          have hsq := lucasV_sq_eq L (2 ^ r * d)
          have he : 4 * L.q ^ (2 ^ r * d) = lucasV L (2 ^ r * d) ^ 2 -
              (L.p ^ 2 - 4 * L.q) * lucasU L (2 ^ r * d) ^ 2 := by
            linear_combination -hsq
          rw [he]
          exact (dvd_pow hpV two_ne_zero).sub (dvd_mul_of_dvd_right (dvd_pow hpU two_ne_zero) _)
        rcases hpZ.dvd_or_dvd h4 with h | h
        · have h4' : p ∣ 2 ^ 2 := by exact_mod_cast h
          have h2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h4')
          subst h2
          exact (by decide : ¬ Odd 2) (hNodd.of_dvd_nat hpN)
        · exact hpZ.coprime_iff_not_dvd.mp hpc (hpZ.dvd_of_dvd_pow h)
      have hn : ¬ lucasRankOfAppearance L p ∣ 2 ^ r * d :=
        fun h => hpU ((rank_crit L p _ hpp.pos hm0 hpc).mpr h)
      have h2 : lucasRankOfAppearance L p ∣ 2 ^ (r + 1) * d := by
        apply (rank_crit L p _ hpp.pos (Nat.mul_pos (pow_pos two_pos _) hd.pos) hpc).mp
        rw [show 2 ^ (r + 1) * d = 2 * (2 ^ r * d) by ring,
          (lucasU_two_mul_and_lucasU_dvd L).1]
        exact dvd_mul_of_dvd_right hpV _
      have hρ0 := (Nat.pos_of_dvd_of_pos h2 (Nat.mul_pos (pow_pos two_pos _) hd.pos)).ne'
      obtain ⟨hle, hdv, -⟩ := two_adic _ _ _ hρ0 hd h2
      by_contra hne
      exact hn (hdv.trans (mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) d))
  · intro hall
    obtain ⟨p₀, hp₀prime, hp₀N⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    have hp₀ : p₀ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀prime, hp₀N, hN0⟩
    obtain ⟨t, ht⟩ : ∃ t, padicValNat 2 (lucasRankOfAppearance L p₀) = t := ⟨_, rfl⟩
    obtain ⟨s, d, hd, hsd⟩ := Nat.exists_eq_two_pow_mul_odd hidx.ne'
    have hinfo : ∀ p ∈ N.primeFactors, t ≤ s ∧ lucasRankOfAppearance L p ∣ 2 ^ t * d ∧
        ∀ e < t, ¬ lucasRankOfAppearance L p ∣ 2 ^ e * d := by
      intro p hp
      obtain ⟨hpp, hpN, -⟩ := Nat.mem_primeFactors.mp hp
      have hpc := hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN)
      have hρ : lucasRankOfAppearance L p ∣ 2 ^ s * d := by
        rw [← hsd]
        exact (rank_crit L p _ hpp.pos hidx hpc).mp ((Int.natCast_dvd_natCast.mpr hpN).trans hU)
      have hρ0 := (Nat.pos_of_dvd_of_pos hρ (hsd ▸ hidx)).ne'
      rw [← (hall p hp p₀ hp₀).trans ht]
      exact two_adic _ _ _ hρ0 hd hρ
    have hcf (p : ℕ) : IsCoprime ((p ^ N.factorization p : ℕ) : ℤ) L.q :=
      hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd N p))
    refine ⟨hNodd, hN1, hNc, hQD, s, d, hd, hsd, ?_⟩
    rcases t with _ | t
    · left
      apply dvd_of_ordProj_dvd N hN0
      intro p hp
      obtain ⟨hpp, -, -⟩ := Nat.mem_primeFactors.mp hp
      rw [rank_crit L _ d (pow_pos hpp.pos _) hd.pos (hcf p), hpow p hp]
      simpa only [pow_zero, one_mul] using (hinfo p hp).2.1
    · right
      refine ⟨t, by have := (hinfo p₀ hp₀).1; omega, ?_⟩
      apply dvd_of_ordProj_dvd N hN0
      intro p hp
      obtain ⟨hpp, hpN, -⟩ := Nat.mem_primeFactors.mp hp
      have hpc := hQ.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN)
      have hi0 : 0 < 2 ^ t * d := Nat.mul_pos (pow_pos two_pos t) hd.pos
      have hpUi : ¬ (p : ℤ) ∣ lucasU L (2 ^ t * d) := fun h =>
        (hinfo p hp).2.2 t (Nat.lt_succ_self t) ((rank_crit L p _ hpp.pos hi0 hpc).mp h)
      have hprod : ((p ^ N.factorization p : ℕ) : ℤ) ∣
          lucasU L (2 ^ t * d) * lucasV L (2 ^ t * d) := by
        rw [← (lucasU_two_mul_and_lucasU_dvd L).1,
          rank_crit L _ _ (pow_pos hpp.pos _) (Nat.mul_pos two_pos hi0) (hcf p), hpow p hp]
        have h := (hinfo p hp).2.1
        rwa [pow_succ, mul_comm (2 ^ t) 2, mul_assoc] at h
      have hcancel := (Nat.prime_iff_prime_int.mp hpp).coprime_iff_not_dvd.mpr hpUi
      have hcancel' : IsCoprime ((p ^ N.factorization p : ℕ) : ℤ) (lucasU L (2 ^ t * d)) := by
        simpa only [Nat.cast_pow] using hcancel.pow_left (m := N.factorization p)
      exact hcancel'.dvd_of_dvd_mul_left hprod

end

end MetaMathlibExt
