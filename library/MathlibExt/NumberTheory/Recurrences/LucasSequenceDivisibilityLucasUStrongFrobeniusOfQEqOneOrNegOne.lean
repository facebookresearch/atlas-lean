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

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Strong Lucas and Frobenius pseudoprimes for unit second parameter

`MetaMathlibExt.lucasU_strong_frobenius_of_q_eq_one_or_neg_one` gives both pseudoprime
properties of the absolute value of a Lucas term under the stated index and parity conditions.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem unit_discr_pos (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (hP : L.p ≠ 0) (hd : L.p ^ 2 - 4 * L.q ≠ 0) : 0 < L.p ^ 2 - 4 * L.q := by
  rcases hQ with hq | hq
  · rw [hq] at hd ⊢
    by_contra! hn
    have hlt := lt_of_le_of_ne hn hd
    have hp : L.p ^ 2 = 1 := by
      have hl : -2 < L.p := by nlinarith
      have hu : L.p < 2 := by nlinarith
      rcases (show L.p = -1 ∨ L.p = 1 by omega) with h | h <;> norm_num [h]
    -- The roots have equal cubes when their sum squared equals their product.
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 2)
    let a : ℂ := ((L.p : ℂ) + s) / 2
    let b : ℂ := ((L.p : ℂ) - s) / 2
    have hp' : (L.p : ℂ) ^ 2 = 1 := by exact_mod_cast hp
    have hab : a + b = L.p := by unfold a b; ring
    have hm : a * b = 1 := by
      unfold a b
      linear_combination (hp' - hs) / 4
    have hb : b ≠ 0 := by intro he; simp [he] at hm
    apply hL.2 a b hab (by simpa [hq] using hm)
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨3, by decide, ?_⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hb)]
    rw [← hab] at hp'
    linear_combination (a - b) * (hp' - hm)
  · rw [hq]
    nlinarith [sq_nonneg L.p]

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
private theorem composite_odd_q_one (L : LucasSequenceParams) (hq : L.q = 1)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm : Odd m) (hm5 : 5 ≤ m) :
    ¬ (lucasU L m).natAbs.Prime := by
  have hp : 3 ≤ |L.p| := by
    rw [hq] at hD
    by_contra! h
    have hu : |L.p| ≤ 2 := by omega
    nlinarith [sq_abs L.p, abs_nonneg L.p]
  have gap (n : ℕ) : |lucasU L n| + 2 ≤ |lucasU L (n + 1)| ∨ n = 0 := by
    induction n with
    | zero => exact Or.inr rfl
    | succ n ih =>
      left
      rcases ih with h | rfl
      · rw [lucasU_add_two, hq, one_mul]
        have ht := abs_sub_abs_le_abs_sub (L.p * lucasU L (n + 1)) (lucasU L n)
        rw [abs_mul] at ht
        nlinarith [abs_nonneg (lucasU L n)]
      · simpa [lucasU_one, lucasU_two] using hp
  obtain ⟨k, rfl⟩ := hm
  have hg := (gap k).resolve_right (by omega)
  have hf : lucasU L (2 * k + 1) =
      (lucasU L (k + 1) - lucasU L k) * (lucasU L (k + 1) + lucasU L k) := by
    rw [show 2 * k + 1 = k + (k + 1) by omega]
    have ha := two_mul_lucasU_add L k (k + 1)
    rw [lucasV_eq_two_mul_lucasU_add_one_sub, lucasV_eq_two_mul_lucasU_add_one_sub,
      lucasU_add_two, hq] at ha
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination ha
  rw [hf, Int.natAbs_mul]
  have hsub := abs_sub_abs_le_abs_sub (lucasU L (k + 1)) (lucasU L k)
  have hadd := abs_sub_abs_le_abs_sub (lucasU L (k + 1)) (-lucasU L k)
  rw [abs_neg, sub_neg_eq_add] at hadd
  simp only [← Int.natCast_natAbs] at hg hsub hadd
  exact Nat.not_prime_mul (by omega) (by omega)

end Helpers

/-- **$|U_m|$ is a strong Lucas and Frobenius pseudoprime when $Q = \pm 1$.** Let $P$ and $Q$ be
integers with $Q = 1$ or $Q = -1$ such that the Lucas pair $(P, Q)$ is nondegenerate, let $U_n$
be the Lucas sequence $U(P, Q)$, and let $D = P^2 - 4Q$. Let $m \ge 5$ be either an odd prime or
a Lucas pseudoprime of the second kind for $(P, Q)$, with $\gcd(m, PD) = 1$ and with $3 \nmid m$
if $P$ is odd. Then $D > 0$, $\gcd(U_m, PD) = 1$, and $3 \nmid U_m$ if $P$ is odd. Suppose
moreover that $|U_m|$ is not prime whenever $m$ is prime and $Q = -1$, and that $P$ is odd, or
$P$ is even and $Q = -1$. Then $|U_m|$ is both a strong Lucas pseudoprime and a Frobenius
pseudoprime for $(P, Q)$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.3 (`integers-2025-A107-thm-6-3`). -/
public theorem lucasU_strong_frobenius_of_q_eq_one_or_neg_one
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (m : ℕ)
    (hm5 : 5 ≤ m) (hm : (m.Prime ∧ Odd m) ∨ IsLucasPseudoprimeSecondKind L m)
    (hmD : Int.gcd m (L.p * (L.p ^ 2 - 4 * L.q)) = 1) (h3 : Odd L.p → ¬ 3 ∣ m) :
    0 < L.p ^ 2 - 4 * L.q ∧ Int.gcd (lucasU L m) (L.p * (L.p ^ 2 - 4 * L.q)) = 1 ∧
      (Odd L.p → ¬ 3 ∣ lucasU L m) ∧
      ((m.Prime → L.q = -1 → ¬ (lucasU L m).natAbs.Prime) →
        (Odd L.p ∨ (Even L.p ∧ L.q = -1)) →
          IsStrongLucasPseudoprime L (lucasU L m).natAbs ∧
            IsLucasFrobeniusPseudoprime L (lucasU L m).natAbs)
    := by
  have ho : Odd m := hm.elim (fun h => h.2) (fun h => h.1)
  have hne : L.p * (L.p ^ 2 - 4 * L.q) ≠ 0 := by
    intro hz
    rw [hz, Int.gcd_zero_right, Int.natAbs_natCast] at hmD
    omega
  obtain ⟨hp, hd⟩ := mul_ne_zero_iff.mp hne
  have hD := unit_discr_pos L hL hQ hp hd
  have hc : Int.gcd L.p L.q = 1 := by rcases hQ with h | h <;> simp [h]
  have hmc : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 := by
    rcases hQ with h | h <;> simpa [h, mul_assoc] using hmD
  obtain ⟨hu, _, _, _, hg, _⟩ :=
    lucasU_pseudoprime_candidates_jacobiSym L hc hp hD m (by omega) ho hmc (fun h _ => h3 h)
  have hcop : Int.gcd (lucasU L m) (L.p * (L.p ^ 2 - 4 * L.q)) = 1 := by
    have h := Int.isCoprime_iff_gcd_eq_one.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hg).of_mul_left_left
    rcases hQ with he | he <;> simpa [he, mul_assoc] using h
  refine ⟨hD, hcop, ?_, ?_⟩
  · intro hodd hdiv
    have ht := lucasU_mod_three L (by rw [hc]; decide)
    obtain ⟨k, hk⟩ := ho
    by_cases h : 3 ∣ L.p
    · have := (ht.2.2.1 h m).mp hdiv
      omega
    rcases hQ with he | he
    · exact h3 hodd ((ht.2.2.2.2 h (by rw [he])).1 m |>.mp hdiv)
    · have := (ht.2.2.2.1 h (by rw [he]) m).mp hdiv
      omega
  · intro hcomp hpar
    have hs : IsStrongLucasPseudoprime L (lucasU L m).natAbs := by
      apply isStrongLucasPseudoprime_natAbs_lucasU L hL hc hD m hm5 hm hmc (fun h _ => h3 h)
      · intro hm'
        exact hQ.elim (fun he => composite_odd_q_one L he hD m ho hm5) (hcomp hm')
      · rcases hpar with h | ⟨⟨k, hk⟩, he⟩
        · exact Or.inl h
        right
        by_cases hz : L.p % 4 = 0
        · exact Or.inl ⟨by unfold Int.ModEq; omega, by rw [he]⟩
        · exact Or.inr ⟨by unfold Int.ModEq; omega, by rw [he]⟩
    exact ⟨hs, isLucasFrobeniusPseudoprime_of_isStrongLucasPseudoprime L hL hQ _
      (by rwa [Int.natAbs_of_nonneg hu.le]) hs⟩

end

end MetaMathlibExt
