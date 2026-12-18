/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantGcd
import MathlibExt.NumberTheory.Recurrences.LucasParityDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo

/-! # Odd Lucas terms coprime to the discriminant

Let $P,Q$ be coprime nonzero integers and $D=P^2-4Q$. If $m$ is an odd natural number with
$\gcd(m,PQD)=1$ and $3\nmid m$ when $P$ and $Q$ are both odd, then $U_m$ and $U_{2m}/P$
are odd and coprime to $D$. The proof also covers $D=0$, where the hypotheses force $m=1$.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25 (2025),
  Article A107, Lemma 4.10 (pp. 13–14), <https://math.colgate.edu/~integers/z107/z107.pdf#page=13>.
  Their proof uses Proposition 2.3 (v) and Lemmas 2.6, 2.7 and 4.9 of the same paper.
* At odd primes dividing $D$, this proof uses `lucas_binet_formulas_of_field` from
  `MathlibExt.NumberTheory.Recurrences.LucasBinetFormula` instead of the binomial expansion.
-/

namespace MetaMathlibExt

/-- **Parity of $U_m$ and $U_{2m}/P$ and their coprimality to $D$.** Let $P$ and $Q$ be coprime
integers with $P \ne 0$ and $Q \ne 0$, let $U_n$ be the Lucas sequence $U(P, Q)$, and let
$D = P^2 - 4Q$. Let $m$ be an odd natural number with $\gcd(m, PQD) = 1$, and with $3 \nmid m$ if
$P$ and $Q$ are both odd. Then $U_m$ and $U_{2m}/P$ are odd, and each of them is coprime to $D$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Lemma 4.10 (`integers-2025-A107-lem-4-10`). -/
public theorem odd_lucasU_coprime_discr
    (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0)
    (m : ℕ) (hm : Odd m) (hmc : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → Odd L.q → ¬ 3 ∣ m) :
    Odd (lucasU L m) ∧ Odd (lucasU L (2 * m) / L.p) ∧
      Int.gcd (lucasU L m) (L.p ^ 2 - 4 * L.q) = 1 ∧
      Int.gcd (lucasU L (2 * m) / L.p) (L.p ^ 2 - 4 * L.q) = 1 := by
  let D := L.p ^ 2 - 4 * L.q
  have hmc' : IsCoprime (m : ℤ) (L.p * L.q * D) := Int.isCoprime_iff_gcd_eq_one.mpr hmc
  have hmpos : 0 < m := by
    obtain ⟨k, hk⟩ := hm
    omega
  have hquot : L.p * (lucasU L (2 * m) / L.p) = lucasU L (2 * m) :=
    Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)
  have hpar := lucasU_mod_two L (by rw [hcop]; decide)
  have parity : Odd (lucasU L m) ∧ Odd (lucasU L (2 * m) / L.p) := by
    rcases Int.even_or_odd L.p with hp | hp
    · have hp₂ := even_iff_two_dvd.mp hp
      have hq : Odd L.q := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro hq₂
        have h := Int.dvd_gcd hp₂ hq₂
        rw [hcop] at h
        norm_num at h
      have hUc := gcd_lucasU_two_mul_div_p_eq_one L hcop hP m hmpos
        (Int.isCoprime_iff_gcd_eq_one.mp hmc'.of_mul_right_left.of_mul_right_left)
      constructor
      · rw [← Int.not_even_iff_odd, even_iff_two_dvd, (hpar.2.2.1 hp hq).1 m]
        exact even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hm)
      · rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro h₂
        have h := Int.dvd_gcd h₂ hp₂
        rw [hUc] at h
        norm_num at h
    · have hu (k : ℕ) (hk : 0 < k) (hk3 : Odd L.q → ¬ 3 ∣ k) : Odd (lucasU L k) := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        rcases Int.even_or_odd L.q with hq | hq
        · exact hpar.2.1 hp hq k hk
        · exact (hpar.2.2.2 hp hq k).not.mpr (hk3 hq)
      have h₂ := hu (2 * m) (by omega) (fun hq => by have := h3 hp hq; omega)
      rw [← hquot, Int.odd_mul] at h₂
      exact ⟨hu m hmpos (h3 hp), h₂.2⟩
  -- At an odd prime dividing D the characteristic polynomial has a nonzero double root.
  have no_odd_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hD : (ℓ : ℤ) ∣ D) :
      (¬ (ℓ : ℤ) ∣ lucasU L m) ∧ (¬ (ℓ : ℤ) ∣ lucasU L (2 * m) / L.p) := by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have htwo : (2 : ZMod ℓ) ≠ 0 := by
      intro hz
      have hdiv : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hz
      exact hℓ2 ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hℓ.ne_one)
    have hPcop : IsCoprime L.p (ℓ : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
      ((gcd_p_discr_dvd_four L.p L.q hcop).2 ℓ (by exact_mod_cast hℓ.odd_of_ne_two hℓ2) hD)
    have hPunit : IsUnit (L.p : ZMod ℓ) := by
      simpa only [Int.cast_natCast, ZMod.natCast_self, isCoprime_zero_right] using
        hPcop.intCast (R := ZMod ℓ)
    have hDzero := (ZMod.intCast_zmod_eq_zero_iff_dvd D ℓ).mpr hD
    have hmunit : IsUnit (m : ZMod ℓ) := by
      simpa only [Int.cast_natCast, hDzero, isCoprime_zero_right] using
        hmc'.of_mul_right_right.intCast (R := ZMod ℓ)
    let c := (L.p : ZMod ℓ) / 2
    have hc : 2 * c = (L.p : ZMod ℓ) := by
      dsimp [c]
      field_simp
    have hcne : c ≠ 0 := div_ne_zero hPunit.ne_zero htwo
    have hsum : c + c = (L.p : ZMod ℓ) := by rw [← two_mul, hc]
    have hprod : c * c = (L.q : ZMod ℓ) := by
      have hD' : (L.p : ZMod ℓ) ^ 2 - 4 * (L.q : ZMod ℓ) = 0 := by
        simpa only [D, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using hDzero
      rw [← hc] at hD'
      have hfour : (4 : ZMod ℓ) ≠ 0 := by
        rw [show (4 : ZMod ℓ) = 2 * 2 by ring]
        exact mul_ne_zero htwo htwo
      apply mul_left_cancel₀ hfour
      linear_combination hD'
    have hU (n : ℕ) (hn : (n : ZMod ℓ) ≠ 0) : ¬ (ℓ : ℤ) ∣ lucasU L n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,
        ((lucas_binet_formulas_of_field L c c hsum hprod).2 rfl n).1]
      exact mul_ne_zero hn (pow_ne_zero _ hcne)
    refine ⟨hU m hmunit.ne_zero, fun h => hU (2 * m) ?_ ?_⟩
    · exact_mod_cast mul_ne_zero htwo hmunit.ne_zero
    · rw [← hquot]
      exact dvd_mul_of_dvd_right h _
  have gcd_eq (a : ℤ) (ha : Odd a)
      (hodd : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ D → ¬ (ℓ : ℤ) ∣ a) :
      Int.gcd a D = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro ℓ hℓ hd
    have h := Int.natCast_dvd_natCast.mpr hd
    have hda := h.trans (Int.gcd_dvd_left a D)
    rcases eq_or_ne ℓ 2 with rfl | hne
    · exact (Int.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr hda)
    · exact hodd ℓ hℓ hne (h.trans (Int.gcd_dvd_right a D)) hda
  exact ⟨parity.1, parity.2, gcd_eq _ parity.1 (fun ℓ hp hne hd => (no_odd_prime ℓ hp hne hd).1),
    gcd_eq _ parity.2 (fun ℓ hp hne hd => (no_odd_prime ℓ hp hne hd).2)⟩

end MetaMathlibExt
