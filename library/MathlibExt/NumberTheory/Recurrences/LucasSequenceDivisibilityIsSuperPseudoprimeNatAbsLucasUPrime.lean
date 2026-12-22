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

import Mathlib.Algebra.BigOperators.ModEq

/-!
# Super pseudoprimes from Lucas terms of prime index

`MetaMathlibExt.isSuperPseudoprime_natAbs_lucasU_prime` proves the super strong Lucas
property for composite absolute values of prime-index terms and the super Frobenius
property when the second parameter is a unit.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem coprime_q_succ (L : LucasSequenceParams) (hc : IsCoprime L.p L.q) (n : ℕ) :
    IsCoprime (lucasU L (n + 1)) L.q := by
  induction n with
  | zero => exact isCoprime_one_left
  | succ n ih =>
    rw [lucasU_add_two]
    simpa only [sub_eq_add_neg, neg_mul, mul_comm (lucasU L n) L.q] using
      (hc.mul_left ih).add_mul_right_left (-lucasU L n)

private theorem rank_of_term_divisor (L : LucasSequenceParams) {p d : ℕ} (hp : p.Prime)
    (hd : d ∣ (lucasU L p).natAbs) (hd1 : 1 < d) (hq : IsCoprime (d : ℤ) L.q) :
    lucasRankOfAppearance L d = p := by
  have hu : (d : ℤ) ∣ lucasU L p := Int.natCast_dvd.mpr hd
  have hr := ((lucasRankOfAppearance_properties L).1 d p (by omega) hp.pos
    (Int.isCoprime_iff_gcd_eq_one.mp hq)).mp hu
  rcases hp.eq_one_or_self_of_dvd _ hr with h | h
  · have hdvd := (lucasRankOfAppearance_spec L ⟨p, hp.pos, hu⟩).2
    rw [h, lucasU_one] at hdvd
    have : d ∣ 1 := Int.natCast_dvd.mp hdvd
    exact (hd1.not_ge (Nat.le_of_dvd Nat.one_pos this)).elim
  · exact h

-- Multiply the prime congruences with multiplicity, since a divisor can contain prime powers.
private theorem divisor_congruence (L : LucasSequenceParams) (hc : Int.gcd L.p L.q = 1)
    {p d : ℕ} (hp : p.Prime) (hd : d ∣ (lucasU L p).natAbs) (ho : Odd d)
    (hq : IsCoprime (d : ℤ) L.q) :
    (d : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) d [ZMOD p] := by
  obtain ⟨_, _, _, _, _, _, _, _, hexcl, hcong⟩ := lucasRankOfAppearance_properties L
  have hd0 := ho.pos.ne'
  have hprime (r : ℕ) (hr : r ∈ d.primeFactorsList) :
      (r : ℤ) ≡ jacobiSym (L.p ^ 2 - 4 * L.q) r [ZMOD p] := by
    obtain ⟨hrp, hrd⟩ := (Nat.mem_primeFactorsList hd0).mp hr
    have hrU := hrd.trans hd
    have hr2 : r ≠ 2 := by
      have := ho.of_dvd_nat hrd
      rintro rfl
      exact absurd this (by decide)
    have hrq : ¬ (r : ℤ) ∣ L.q := fun h =>
      hexcl hc r hrp h p hp.pos (Int.natCast_dvd.mpr hrU)
    have he := hcong hc r hrp hr2 hrq
    rw [rank_of_term_divisor L hp hrU hrp.one_lt
      (hq.of_isCoprime_of_dvd_left (Int.natCast_dvd_natCast.mpr hrd))] at he
    exact he
  have hn (r : ℕ) (hr : r ∈ d.primeFactorsList) : r ≠ 0 :=
    (Nat.prime_of_mem_primeFactorsList hr).ne_zero
  simpa only [← Nat.cast_list_prod, ← jacobiSym.list_prod_right hn,
    Nat.prod_primeFactorsList hd0] using Int.ModEq.listProd_map (l := d.primeFactorsList) hprime

end Helpers

/-- **Composite terms $|U_p|$ are super strong Lucas pseudoprimes.** Let $P, Q$ be integers with
$\gcd(P, Q) = 1$ such that the Lucas pair $(P, Q)$ is nondegenerate, let $U_n$ be the Lucas
sequence of $(P, Q)$ and let $D = P^2 - 4Q$. Let $p \ge 5$ be a prime with $\gcd(p, PQD) = 1$
such that $|U_p|$ is composite. Then $|U_p|$ is a super strong Lucas pseudoprime with parameters
$P, Q$, and if $Q = \pm 1$ it is also a super Frobenius pseudoprime with parameters $P, Q$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 5.1, first two sentences
(`integers-2025-A107-thm-5-1`). -/
public theorem isSuperPseudoprime_natAbs_lucasU_prime
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1)
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpD : Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h1 : 1 < (lucasU L p).natAbs) (hc : ¬ (lucasU L p).natAbs.Prime) :
    IsSuperPseudoprime L (IsStrongLucasPseudoprime L) (lucasU L p).natAbs ∧
      (L.q = 1 ∨ L.q = -1 →
        IsSuperPseudoprime L (IsLucasFrobeniusPseudoprime L) (lucasU L p).natAbs)
    := by
  have hpo := hp.odd_of_ne_two (by omega)
  have hP : L.p ≠ 0 := by
    intro hz
    simp only [hz, zero_mul, Int.gcd_zero_right, Int.natAbs_natCast] at hpD
    omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd _ h with h | h <;> omega
  obtain ⟨ho, _, hD, _⟩ := odd_lucasU_coprime_discr L hcop hP p hpo hpD (fun _ _ => h3)
  have hodd := Int.natAbs_odd.mpr ho
  have hq : IsCoprime (lucasU L p) L.q := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [hn]
    exact coprime_q_succ L (Int.isCoprime_iff_gcd_eq_one.mpr hcop) n
  have hQD : Int.gcd (lucasU L p).natAbs (L.q * (L.p ^ 2 - 4 * L.q)) = 1 := by
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp (hq.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hD))
  have hstrong : IsSuperPseudoprime L (IsStrongLucasPseudoprime L) (lucasU L p).natAbs := by
    refine ⟨hodd, h1, hc, hQD, ?_⟩
    intro d hd hd1
    by_cases hprime : d.Prime
    · exact Or.inl hprime
    have hdo := hodd.of_dvd_nat hd
    have hdc := (Int.isCoprime_iff_gcd_eq_one.mpr hQD).of_isCoprime_of_dvd_left
      (Int.natCast_dvd_natCast.mpr hd)
    have hdq := hdc.of_mul_right_left
    have hr := rank_of_term_divisor L hp hd hd1 hdq
    refine Or.inr (isStrongLucasPseudoprime_of_odd_lucasRankOfAppearance L hL d
      ⟨hdo, hd1, hprime, Int.isCoprime_iff_gcd_eq_one.mp hdc, ?_⟩ (by rw [hr]; exact hpo))
    have hi : 0 < (d : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) d := by
      rcases jacobiSym.eq_one_or_neg_one
        (Int.isCoprime_iff_gcd_eq_one.mp hdc.of_mul_right_right.symm) with h | h <;>
        rw [h] <;> omega
    unfold lucasPseudoprimeIndex
    apply ((lucasRankOfAppearance_properties L).1 d
      ((d : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) d).toNat (by omega) (by omega)
      (Int.isCoprime_iff_gcd_eq_one.mp hdq)).mpr
    rw [hr, ← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hi.le]
    exact (divisor_congruence L hcop hp hd hdo hdq).symm.dvd
  refine ⟨hstrong, fun hQ => ⟨hodd, h1, hc, hQD, ?_⟩⟩
  intro d hd hd1
  refine (hstrong.2.2.2.2 d hd hd1).imp_right fun hs =>
    isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime L hL hQ d ?_ hs
  have hg := (lucasRankOfAppearance_properties L).2.2.2.2.2.2.1 hcop p 2 hp.pos (by decide)
  rw [hpo.coprime_two_right.gcd_eq_one, lucasU_one, abs_one, lucasU_two] at hg
  have hUP : Int.gcd (lucasU L p) L.p = 1 := by exact_mod_cast hg
  have hPD := (Int.isCoprime_iff_gcd_eq_one.mpr hUP).mul_right
    (Int.isCoprime_iff_gcd_eq_one.mpr hD)
  exact Int.isCoprime_iff_gcd_eq_one.mp (hPD.of_isCoprime_of_dvd_left (Int.natCast_dvd.mpr hd))

end

end MetaMathlibExt
