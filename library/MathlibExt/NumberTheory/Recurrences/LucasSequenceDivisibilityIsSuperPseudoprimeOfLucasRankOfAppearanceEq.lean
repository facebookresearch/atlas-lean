/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceEqLcmAndIsSuperPseudoprimeIff
import Mathlib.Data.Nat.Factorization.Induction
import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsStrongLucasPseudoprime
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties


/-! # Super strong Lucas pseudoprimes from equal ranks

For a nondegenerate Lucas pair, an odd composite number greater than one and coprime
to the product of both parameters and the discriminant has the conclusions below when
all its prime ranks agree and remain unchanged at the exact prime-power exponents.
The proof constructs a common-rank certificate for every composite divisor.

## Main results

* `MetaMathlibExt.isSuperPseudoprime_of_lucasRankOfAppearance_eq` proves super strong
  Lucas pseudoprimality from equal prime and exact prime-power ranks, and super Frobenius
  pseudoprimality when the second parameter is one or negative one.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
  INTEGERS 25 (2025), Article A107, Theorem 3.17.
-/

namespace MetaMathlibExt

private theorem strong_of_common_rank (L : LucasSequenceParams) (N R : ℕ)
    (hNodd : Odd N) (hN1 : 1 < N) (hNc : ¬ N.Prime)
    (hcop : Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1) (hR : 0 < R)
    (hU : (N : ℤ) ∣ lucasU L R)
    (hρ : ∀ p ∈ N.primeFactors, lucasRankOfAppearance L p = R) :
    IsStrongLucasPseudoprime L N := by
  have hN0 : N ≠ 0 := by omega
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcong : ∀ a : ℕ, a ∣ N →
      (a : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) a [ZMOD (R : ℤ)] := by
    apply Nat.recOnMul
    · intro ha
      have := zero_dvd_iff.mp ha
      omega
    · intro _
      simp
    · intro p hp hpN
      have hpm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩
      have hpc := hc.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN)
      have hQ : ¬ (p : ℤ) ∣ L.q :=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp hpc.of_mul_right_left
      have hp2 : p ≠ 2 := by
        intro heq
        have ho := hNodd.of_dvd_nat hpN
        rw [heq] at ho
        exact (by decide : ¬ Odd (2 : ℕ)) ho
      have hidx : 0 < lucasPseudoprimeIndex L p := by
        have := hp.one_lt
        rcases jacobiSym.eq_one_or_neg_one
          (Int.isCoprime_iff_gcd_eq_one.mp hpc.of_mul_right_right.symm) with hj | hj <;>
          simp only [lucasPseudoprimeIndex, hj] <;> omega
      have hd := ((lucasRankOfAppearance_properties L).1 p
        (lucasPseudoprimeIndex L p) hp.pos hidx
        (Int.isCoprime_iff_gcd_eq_one.mp hpc.of_mul_right_left)).mp
        ((lucasRankOfAppearance_properties L).2.1 p hp hp2 hQ)
      rw [hρ p hpm] at hd
      have hi : (lucasPseudoprimeIndex L p : ℤ) =
          (p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p := by
        apply Int.toNat_of_nonneg
        change 0 < ((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat at hidx
        omega
      rw [Int.modEq_iff_dvd]
      convert dvd_neg.mpr (hi ▸ Int.natCast_dvd_natCast.mpr hd) using 1; ring
    · intro a b ha hb hab
      have haN : a ∣ N := (dvd_mul_right a b).trans hab
      have hbN : b ∣ N := (dvd_mul_left b a).trans hab
      have ha0 : a ≠ 0 := by intro h; subst a; simp at hab; omega
      have hb0 : b ≠ 0 := by intro h; subst b; simp at hab; omega
      simpa only [Nat.cast_mul, jacobiSym.mul_right' _ ha0 hb0] using
        (ha haN).mul (hb hbN)
  have hidx : 0 < lucasPseudoprimeIndex L N := by
    rcases jacobiSym.eq_one_or_neg_one
      (Int.isCoprime_iff_gcd_eq_one.mp hc.of_mul_right_right.symm) with hj | hj <;>
      simp only [lucasPseudoprimeIndex, hj] <;> omega
  have hi : (lucasPseudoprimeIndex L N : ℤ) =
      (N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N := by
    apply Int.toNat_of_nonneg
    change 0 < ((N : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) N).toNat at hidx
    omega
  have hRi : R ∣ lucasPseudoprimeIndex L N := by
    apply Int.natCast_dvd_natCast.mp
    rw [hi]
    simpa only [neg_sub] using dvd_neg.mpr (hcong N (dvd_refl N)).dvd
  obtain ⟨t, u, hu, hRu⟩ := Nat.exists_eq_two_pow_mul_odd hR.ne'
  obtain ⟨s, d, hd, hsd⟩ := Nat.exists_eq_two_pow_mul_odd hidx.ne'
  have h2 : 2 ^ t ∣ 2 ^ s := by
    apply (hd.coprime_two_left.pow_left t).dvd_of_dvd_mul_right
    rw [← hsd]
    exact (hRu ▸ dvd_mul_right (2 ^ t) u).trans hRi
  have hts : t ≤ s := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h2
  have hud : u ∣ d := by
    apply (hu.coprime_two_right.pow_right s).dvd_of_dvd_mul_left
    rw [← hsd]
    exact (hRu ▸ dvd_mul_left u (2 ^ t)).trans hRi
  refine ⟨hNodd, hN1, hNc, hcop, s, d, hd, hsd, ?_⟩
  by_cases ht : t = 0
  · left
    have hRd : R ∣ d := by
      rw [hRu, ht, pow_zero, one_mul]
      exact hud
    exact hU.trans ((lucasU_two_mul_and_lucasU_dvd L).2.2 R d hRd)
  · right
    refine ⟨t - 1, by omega, ?_⟩
    let i := 2 ^ (t - 1) * d
    have hi0 : 0 < i := Nat.mul_pos (pow_pos (by decide) _) hd.pos
    have hR2i : R ∣ 2 * i := by
      obtain ⟨v, hv⟩ := hud
      refine ⟨v, ?_⟩
      have htt : t = (t - 1) + 1 := by omega
      dsimp [i]
      have hpowt : 2 ^ t = 2 ^ (t - 1) * 2 := by
        conv_lhs => rw [htt]
        rw [pow_succ]
      rw [hRu, hv, hpowt]
      ring
    have hRni : ¬ R ∣ i := by
      intro h
      have hpow : 2 ^ t ∣ i := (hRu ▸ dvd_mul_right (2 ^ t) u).trans h
      have hsmall := (hd.coprime_two_left.pow_left t).dvd_of_dvd_mul_right hpow
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hsmall
      omega
    apply Int.natCast_dvd.mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ N).mpr
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    have hpN : p ∣ N := (dvd_pow_self p hk).trans hpk
    have hpm : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩
    have hpc := hc.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hpN)
    have hpUi : ¬ (p : ℤ) ∣ lucasU L i := by
      intro h
      have hr := ((lucasRankOfAppearance_properties L).1 p i hp.pos hi0
        (Int.isCoprime_iff_gcd_eq_one.mp hpc.of_mul_right_left)).mp h
      exact hRni (hρ p hpm ▸ hr)
    have hcancel := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpUi
    have hprod : ((p ^ k : ℕ) : ℤ) ∣ lucasU L i * lucasV L i := by
      rw [← (lucasU_two_mul_and_lucasU_dvd L).1 i]
      exact (Int.natCast_dvd_natCast.mpr hpk).trans
        (hU.trans ((lucasU_two_mul_and_lucasU_dvd L).2.2 R (2 * i) hR2i))
    have hv : ((p ^ k : ℕ) : ℤ) ∣ lucasV L i := by
      apply (hcancel.pow_left (m := k)).dvd_of_dvd_mul_left
      simpa only [Nat.cast_pow] using hprod
    exact Int.natCast_dvd.mp hv

@[expose] public section

/-- **Super strong Lucas pseudoprimes from equal ranks of appearance.** Let $P, Q$ be integers
with $Q \neq 0$ such that the pair $(P, Q)$ is nondegenerate, let $D = P^2 - 4Q$, and write
$\rho(m)$ for the rank of appearance of $m$ in the Lucas sequence $U(P, Q)$. Let $N > 1$ be an
odd number that is not prime, with $\gcd(N, PQD) = 1$, such that for every prime $p \mid N$,
with $p^{k}$ the exact power of $p$ dividing $N$, $\rho(p^{k}) = \rho(p)$, and $\rho(p) = \rho(q)$
for all primes $p, q \mid N$. Then $N$ is a super strong Lucas pseudoprime with parameters
$(P, Q)$, and if $Q = \pm 1$ it is also a super Frobenius pseudoprime with parameters $(P, Q)$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 3.17 (`integers-2025-A107-thm-3-17`). -/
public theorem isSuperPseudoprime_of_lucasRankOfAppearance_eq
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (N : ℕ) (hNodd : Odd N)
    (hN1 : 1 < N)
    (hNc : ¬ N.Prime) (hcop : Int.gcd N (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (hρ : ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors,
      lucasRankOfAppearance L (p ^ N.factorization p) = lucasRankOfAppearance L p ∧
        lucasRankOfAppearance L p = lucasRankOfAppearance L q) :
    IsSuperPseudoprime L (IsStrongLucasPseudoprime L) N ∧
      (L.q = 1 ∨ L.q = -1 → IsSuperPseudoprime L (IsLucasFrobeniusPseudoprime L) N)
    := by
  have hN0 : N ≠ 0 := by omega
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcQD := hc.of_mul_right_left.of_mul_right_right.mul_right hc.of_mul_right_right
  have hcopQD := Int.isCoprime_iff_gcd_eq_one.mp hcQD
  obtain ⟨p₀, hp₀prime, hp₀N⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
  have hp₀ : p₀ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀prime, hp₀N, hN0⟩
  let R := lucasRankOfAppearance L p₀
  have hpc := hcQD.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hp₀N)
  have hp₀2 : p₀ ≠ 2 := by
    intro heq
    have ho := hNodd.of_dvd_nat hp₀N
    rw [heq] at ho
    exact (by decide : ¬ Odd (2 : ℕ)) ho
  have hQ : ¬ (p₀ : ℤ) ∣ L.q :=
    (Nat.prime_iff_prime_int.mp hp₀prime).coprime_iff_not_dvd.mp hpc.of_mul_right_left
  have hidx : 0 < lucasPseudoprimeIndex L p₀ := by
    have := hp₀prime.one_lt
    rcases jacobiSym.eq_one_or_neg_one
      (Int.isCoprime_iff_gcd_eq_one.mp hpc.of_mul_right_right.symm) with hj | hj <;>
      simp only [lucasPseudoprimeIndex, hj] <;> omega
  have hR : 0 < R := (lucasRankOfAppearance_spec L
    ⟨lucasPseudoprimeIndex L p₀, hidx,
      (lucasRankOfAppearance_properties L).2.1 p₀ hp₀prime hp₀2 hQ⟩).1
  have hprime (p : ℕ) (hp : p ∈ N.primeFactors) : lucasRankOfAppearance L p = R :=
    (hρ p hp p₀ hp₀).2
  have hU : (N : ℤ) ∣ lucasU L R := by
    apply Int.natCast_dvd.mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ N).mpr
    intro p k hpp hpk
    by_cases hk : k = 0
    · simp [hk]
    have hpN : p ∣ N := (dvd_pow_self p hk).trans hpk
    have hp : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpN, hN0⟩
    have hpPow : p ^ N.factorization p ∣ N := Nat.ordProj_dvd N p
    have hpCop := hcQD.of_mul_right_left.of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr hpPow)
    have heq : lucasRankOfAppearance L (p ^ N.factorization p) = R :=
      (hρ p hp p₀ hp₀).1.trans (hprime p hp)
    have hpU : ((p ^ N.factorization p : ℕ) : ℤ) ∣ lucasU L R := by
      apply ((lucasRankOfAppearance_properties L).1 (p ^ N.factorization p) R
        (pow_pos hpp.pos _) hR (Int.isCoprime_iff_gcd_eq_one.mp hpCop)).mpr
      rw [heq]
    have hkp : p ^ k ∣ p ^ N.factorization p :=
      Nat.pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hN0).mp hpk)
    exact Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr hkp).trans hpU)
  have hsuper : IsSuperPseudoprime L (IsStrongLucasPseudoprime L) N := by
    refine ⟨hNodd, hN1, hNc, hcopQD, ?_⟩
    intro d hdN hd1
    by_cases hdp : d.Prime
    · exact Or.inl hdp
    · apply Or.inr
      apply strong_of_common_rank L d R (hNodd.of_dvd_nat hdN) hd1 hdp
        (Int.isCoprime_iff_gcd_eq_one.mp (hcQD.of_isCoprime_of_dvd_left
          (Int.natCast_dvd_natCast.mpr hdN))) hR
        ((Int.natCast_dvd_natCast.mpr hdN).trans hU)
      intro p hp
      exact hprime p (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1.trans hdN, hN0⟩)
  refine ⟨hsuper, ?_⟩
  intro hq
  refine ⟨hNodd, hN1, hNc, hcopQD, ?_⟩
  intro d hdN hd1
  rcases hsuper.2.2.2.2 d hdN hd1 with hdp | hds
  · exact Or.inl hdp
  · apply Or.inr
    apply isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime L hL hq d _ hds
    have hcPD := hc.of_mul_right_left.of_mul_right_left.mul_right hc.of_mul_right_right
    exact Int.isCoprime_iff_gcd_eq_one.mp
      (hcPD.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hdN))

end

end MetaMathlibExt
