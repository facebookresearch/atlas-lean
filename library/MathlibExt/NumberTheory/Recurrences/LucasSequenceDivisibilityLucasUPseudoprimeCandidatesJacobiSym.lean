/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityGcdLucasUTwoMulDivPEqOne
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantCoprimality
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasUCompositeOfDiscrPos

/-!
# Pseudoprime candidates from a Lucas sequence

For coprime integer Lucas parameters $P \ne 0$, $Q \ne 0$ with $D=P^2-4Q>0$, and odd
$m>1$ coprime to $PQD$, with $3\nmid m$ when both parameters are odd, this module proves
positivity and oddness of $U_m$ and $U_{2m}/P$, coprimality of their product to $PQD$,
and their compositeness when $m$ is not prime. It proves the Jacobi identities when $P$ is odd,
when $P\equiv0\pmod4$ and $Q\equiv-1\pmod4$, or when $P\equiv2\pmod4$ and $Q\equiv-1\pmod8$.

The proof reuses the Lucas divisibility and growth results, applies the double-root Binet
formula at odd primes dividing the discriminant, and uses quadratic reciprocity and
congruences modulo eight.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Lemma 6.1.
-/

namespace MetaMathlibExt

private theorem candidates_pos (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm1 : 1 < m) (hm : Odd m) :
    0 < lucasU L m ∧ 0 < lucasU L (2 * m) / L.p := by
  have positive (M : LucasSequenceParams) (hp : 0 < M.p)
      (hd : 0 < M.p ^ 2 - 4 * M.q) :
      0 < lucasU M m ∧ 0 < lucasU M (2 * m) / M.p := by
    have hg := (lucas_abs_strictMono_of_discr_pos M (ne_of_gt hp) hd).2.2.1 hp
    have hmul := Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd M).1 m)
    exact ⟨hg.1 m (by omega), by nlinarith [hg.1 (2 * m) (by omega)]⟩
  by_cases hp : 0 < L.p
  · exact positive L hp hD
  · let M : LucasSequenceParams := ⟨-L.p, L.q, L.q_ne_zero⟩
    have hp' : 0 < M.p := by change 0 < -L.p; omega
    have hd' : 0 < M.p ^ 2 - 4 * M.q := by
      change 0 < (-L.p) ^ 2 - 4 * L.q
      simpa only [neg_sq] using hD
    have hU : lucasU M m = lucasU L m := by
      change lucasU ⟨-L.p, L.q, L.q_ne_zero⟩ m = _
      rw [(lucasU_lucasV_neg_p L m).1, (hm.add_odd (by decide)).neg_one_pow, one_mul]
    have hU2 : lucasU M (2 * m) = -lucasU L (2 * m) := by
      change lucasU ⟨-L.p, L.q, L.q_ne_zero⟩ (2 * m) = _
      rw [(lucasU_lucasV_neg_p L (2 * m)).1, (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_pow,
        neg_one_mul]
    have hquot : lucasU M (2 * m) / M.p = lucasU L (2 * m) / L.p := by
      change lucasU M (2 * m) / -L.p = _
      rw [hU2, Int.ediv_neg, Int.neg_ediv_of_dvd
        ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m), neg_neg]
    simpa only [hU, hquot] using positive M hp' hd'

private theorem candidates_coprime (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (m : ℕ) (hm1 : 1 < m) (hm : Odd m)
    (hmc : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → Odd L.q → ¬ 3 ∣ m) :
    Int.gcd (lucasU L m * (lucasU L (2 * m) / L.p))
      (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 := by
  have hpq : IsCoprime L.p L.q := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hq (n : ℕ) : IsCoprime (lucasU L (n + 1)) L.q := by
    induction n with
    | zero => exact isCoprime_one_left
    | succ n ih =>
      rw [lucasU_add_two]
      exact IsCoprime.sub_mul_left_left_iff.mpr (hpq.mul_left ih)
  have huq : IsCoprime (lucasU L m) L.q := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using hq (m - 1)
  have hu2q : IsCoprime (lucasU L (2 * m)) L.q := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2 * m by omega)] using hq (2 * m - 1)
  have hmc' := Int.isCoprime_iff_gcd_eq_one.mpr hmc
  have hwp := Int.isCoprime_iff_gcd_eq_one.mpr
    (gcd_lucasU_two_mul_div_p_eq_one L hcop hP m (by omega)
      (Int.isCoprime_iff_gcd_eq_one.mp hmc'.of_mul_right_left.of_mul_right_left))
  have hwq : IsCoprime (lucasU L (2 * m) / L.p) L.q := by
    rw [← Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 m)] at hu2q
    exact hu2q.of_mul_left_right
  have hfactor : lucasU L (2 * m) / L.p =
      lucasU L m * (lucasV L m / L.p) := by
    rw [lucasU_two_mul_eq_lucasU_mul_lucasV, Int.mul_ediv_assoc _
      ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).2 m hm)]
  have hup : IsCoprime (lucasU L m) L.p := by
    rw [hfactor] at hwp
    exact hwp.of_mul_left_left
  have hd := odd_lucasU_coprime_discr L hcop hP m hm hmc h3
  exact Int.isCoprime_iff_gcd_eq_one.mp
    (((hup.mul_right huq).mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hd.2.2.1)).mul_left
      ((hwp.mul_right hwq).mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hd.2.2.2)))

private theorem candidates_legendre (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (m p : ℕ) (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpD : (p : ℤ) ∣ L.p ^ 2 - 4 * L.q) :
    @legendreSym p ⟨hp⟩ (lucasU L m) = @legendreSym p ⟨hp⟩ m ∧
      @legendreSym p ⟨hp⟩ (lucasU L (2 * m) / L.p) = @legendreSym p ⟨hp⟩ m := by
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz) |>.resolve_left hp.ne_one)
  have hPc : IsCoprime L.p (p : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
    ((gcd_p_discr_dvd_four L.p L.q hcop).2 p (by exact_mod_cast hp.odd_of_ne_two hp2) hpD)
  have hPunit : IsUnit (L.p : ZMod p) := by
    simpa only [Int.cast_natCast, ZMod.natCast_self, isCoprime_zero_right] using
      hPc.intCast (R := ZMod p)
  let c : ZMod p := L.p / 2
  have hcne : c ≠ 0 := div_ne_zero hPunit.ne_zero htwo
  have hP : (L.p : ZMod p) = 2 * c := by
    dsimp [c]
    field_simp
  have hsum : c + c = (L.p : ZMod p) := by rw [hP]; ring
  have hprod : c * c = (L.q : ZMod p) := by
    have hdz := (ZMod.intCast_zmod_eq_zero_iff_dvd (L.p ^ 2 - 4 * L.q) p).mpr hpD
    push_cast at hdz
    dsimp [c]
    field_simp
    linear_combination hdz
  have hb := (lucas_binet_formulas_of_field L c c hsum hprod).2 rfl
  obtain ⟨k, rfl⟩ := hm
  have hu : (lucasU L (2 * k + 1) : ZMod p) = ((2 * k + 1 : ℕ) : ZMod p) * (c ^ k) ^ 2 := by
    rw [(hb (2 * k + 1)).1, show 2 * k + 1 - 1 = k * 2 by omega, pow_mul]
  have hquot : (L.p : ZMod p) * ((lucasU L (2 * (2 * k + 1)) / L.p : ℤ) : ZMod p) =
      (lucasU L (2 * (2 * k + 1)) : ZMod p) := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod p))
      (Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 (2 * k + 1)))
  have hdouble : (lucasU L (2 * (2 * k + 1)) : ZMod p) =
      (lucasU L (2 * k + 1) : ZMod p) * (lucasV L (2 * k + 1) : ZMod p) := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod p))
      (lucasU_two_mul_eq_lucasU_mul_lucasV L (2 * k + 1))
  have hw' : ((lucasU L (2 * (2 * k + 1)) / L.p : ℤ) : ZMod p) =
      ((2 * k + 1 : ℕ) : ZMod p) * (c ^ (2 * k)) ^ 2 := by
    apply mul_left_cancel₀ hPunit.ne_zero
    rw [hquot, hdouble, hu, (hb (2 * k + 1)).2, hP]
    simp only [pow_add, pow_mul, pow_one]
    ring
  constructor
  · simp only [legendreSym, Int.cast_natCast]
    rw [hu, map_mul, quadraticChar_sq_one' (pow_ne_zero k hcne), mul_one]
  · simp only [legendreSym, Int.cast_natCast]
    rw [hw', map_mul, quadraticChar_sq_one' (pow_ne_zero (2 * k) hcne), mul_one]

private theorem candidates_jacobi_right (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (m d : ℕ) (hm : Odd m) (hd : Odd d) (hdD : (d : ℤ) ∣ L.p ^ 2 - 4 * L.q) :
    jacobiSym (lucasU L m) d = jacobiSym m d ∧
      jacobiSym (lucasU L (2 * m) / L.p) d = jacobiSym m d := by
  have local_eq (p : ℕ) (hmem : p ∈ d.primeFactorsList) :
      @legendreSym p ⟨Nat.prime_of_mem_primeFactorsList hmem⟩ (lucasU L m) =
          @legendreSym p ⟨Nat.prime_of_mem_primeFactorsList hmem⟩ m ∧
        @legendreSym p ⟨Nat.prime_of_mem_primeFactorsList hmem⟩ (lucasU L (2 * m) / L.p) =
          @legendreSym p ⟨Nat.prime_of_mem_primeFactorsList hmem⟩ m :=
    candidates_legendre L hcop m p hm (Nat.prime_of_mem_primeFactorsList hmem)
      (hd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hmem))
      ((Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactorsList hmem)).trans hdD)
  constructor <;> unfold jacobiSym <;> congr 1 <;> apply List.pmap_congr_left
  · intro p hp _ _
    exact (local_eq p hp).1
  · intro p hp _ _
    exact (local_eq p hp).2

private theorem candidates_mod_eight (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hp : L.p ≡ 2 [ZMOD 4]) (hq : L.q ≡ -1 [ZMOD 8]) (m : ℕ) (hm : Odd m) :
    (lucasU L m : ZMod 8) = (-1 : ZMod 8) ^ (m / 2) * (m : ZMod 8) ∧
      ((lucasU L (2 * m) / L.p : ℤ) : ZMod 8) = (m : ZMod 8) := by
  have hp4 : L.p % 4 = 2 := by simpa [Int.ModEq] using hp
  have hp8 : L.p % 8 = 2 ∨ L.p % 8 = 6 := by omega
  have hpz : (L.p : ZMod 8) = 2 ∨ (L.p : ZMod 8) = 6 := by
    rcases hp8 with hp8 | hp8
    · left
      exact (ZMod.intCast_eq_intCast_iff' L.p 2 8).mpr (by simpa using hp8)
    · right
      exact (ZMod.intCast_eq_intCast_iff' L.p 6 8).mpr (by simpa using hp8)
  have hp2 : (L.p : ZMod 8) ^ 2 = 4 := by rcases hpz with hpz | hpz <;> rw [hpz] <;> decide
  have hqz : (L.q : ZMod 8) = -1 := (ZMod.intCast_eq_intCast_iff L.q (-1) 8).mpr hq
  have hcoef : (L.p : ZMod 8) ^ 2 - 2 * (L.q : ZMod 8) = -2 := by
    rw [hp2, hqz]
    decide
  have hq2 : (L.q : ZMod 8) ^ 2 = 1 := by rw [hqz]; ring
  have hv2 : lucasV L 2 = L.p ^ 2 - 2 * L.q := by
    simpa only [Nat.mul_one, lucasV_one, pow_one] using lucasV_two_mul L 1
  have huodd (k : ℕ) :
      (lucasU L (2 * k + 1) : ZMod 8) = (-1 : ZMod 8) ^ k * ((2 * k + 1 : ℕ) : ZMod 8) := by
    induction k using Nat.twoStepInduction with
    | zero => simp [lucasU]
    | one =>
      change (lucasU L 3 : ZMod 8) = (-1 : ZMod 8) ^ 1 * 3
      rw [lucasU_three]
      push_cast
      rw [hp2, hqz]
      decide
    | more k ih0 ih1 =>
      have hs := (subsequence_secondOrderRecurrence L (lucasU L) (lucasU_add_two L) 2 1
        (by decide)).1 k
      rw [hv2] at hs
      have hs' := congrArg (fun z : ℤ => (z : ZMod 8)) hs
      push_cast at hs'
      rw [hcoef, hq2, ih0, ih1] at hs'
      rw [hs']
      simp only [pow_add, pow_one, pow_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
  let W (n : ℕ) : ℤ := lucasU L (2 * n) / L.p
  have hquot (n : ℕ) : L.p * W n = lucasU L (2 * n) :=
    Int.mul_ediv_cancel' ((p_dvd_lucasU_two_mul_and_lucasV_of_odd L).1 n)
  have hwrec (n : ℕ) : W (n + 2) = (L.p ^ 2 - 2 * L.q) * W (n + 1) - L.q ^ 2 * W n := by
    have hs := (subsequence_secondOrderRecurrence L (lucasU L) (lucasU_add_two L) 2 0
      (by decide)).1 n
    simp only [Nat.add_zero, hv2] at hs
    apply mul_left_cancel₀ hP
    linear_combination hs + hquot (n + 2) - (L.p ^ 2 - 2 * L.q) * hquot (n + 1) +
      L.q ^ 2 * hquot n
  have hw (n : ℕ) : (W n : ZMod 8) = (-1 : ZMod 8) ^ (n + 1) * (n : ZMod 8) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [W, lucasU]
    | one => simp [W, lucasU_two, Int.ediv_self hP]
    | more n ih0 ih1 =>
      have hs := congrArg (fun z : ℤ => (z : ZMod 8)) (hwrec n)
      push_cast at hs
      rw [hcoef, hq2, ih0, ih1] at hs
      rw [hs]
      simp only [pow_add, pow_one, pow_two, Nat.cast_add, Nat.cast_ofNat]
      ring
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hm
    simpa only [show (2 * k + 1) / 2 = k by omega] using huodd k
  · rw [hw, (hm.add_odd (by decide)).neg_one_pow, one_mul]

private theorem candidates_jacobi_factor (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (m d : ℕ) (hm : Odd m) (hd : d % 4 = 1) (hdD : (d : ℤ) ∣ L.p ^ 2 - 4 * L.q)
    (hu : 0 ≤ lucasU L m) (hw : 0 ≤ lucasU L (2 * m) / L.p)
    (huo : Odd (lucasU L m).natAbs) (hwo : Odd (lucasU L (2 * m) / L.p).natAbs) :
    jacobiSym d m = jacobiSym d (lucasU L m).natAbs ∧
      jacobiSym d m = jacobiSym d (lucasU L (2 * m) / L.p).natAbs := by
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hr := candidates_jacobi_right L hcop m d hm hdodd hdD
  constructor
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hd hm,
      jacobiSym.quadratic_reciprocity_one_mod_four hd huo, Int.natAbs_of_nonneg hu]
    exact hr.1.symm
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hd hm,
      jacobiSym.quadratic_reciprocity_one_mod_four hd hwo, Int.natAbs_of_nonneg hw]
    exact hr.2.symm

/-- **Pseudoprime candidates from a Lucas sequence.** Let $U = U(P, Q)$ be the Lucas sequence with
integer parameters $P \ne 0$ and $Q \ne 0$ such that $\gcd(P, Q) = 1$ and $D = P^2 - 4Q > 0$.
Let $m > 1$ be an odd integer with $\gcd(m, PQD) = 1$, and assume $3 \nmid m$ when $P$ and $Q$
are both odd. Put $N_1 = U_m$ and $N_2 = U_{2m}/P$. Then $N_1$ and $N_2$ are positive and odd,
and $\gcd(N_1 N_2, PQD) = 1$. If $m$ is not prime, then $N_1$ and $N_2$ are composite, that is,
$|N_i| > 1$ and $|N_i|$ is not prime for $i = 1, 2$. If $P$ is odd, or $P \equiv 0 \pmod 4$ and
$Q \equiv -1 \pmod 4$, or $P \equiv 2 \pmod 4$ and $Q \equiv -1 \pmod 8$, then the Jacobi
symbols satisfy $(D/m) = (D/|N_1|) = (D/|N_2|)$.

Since $D > 0$, the conditions $P \ne 0$ and $Q \ne 0$ say that $U$ is nondegenerate. The quotient
$U_{2m}/P$ is an integer because $P \mid U_{2m}$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Lemma 6.1 (`integers-2025-A107-lem-6-1`). -/
public theorem lucasU_pseudoprime_candidates_jacobiSym
    (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ) (hm1 : 1 < m) (hm : Odd m)
    (hmc : Int.gcd m (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1)
    (h3 : Odd L.p → Odd L.q → ¬ 3 ∣ m) :
    0 < lucasU L m ∧ 0 < lucasU L (2 * m) / L.p ∧
      Odd (lucasU L m) ∧ Odd (lucasU L (2 * m) / L.p) ∧
      Int.gcd (lucasU L m * (lucasU L (2 * m) / L.p))
        (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 ∧
      (¬ m.Prime →
        (1 < (lucasU L m).natAbs ∧ ¬ (lucasU L m).natAbs.Prime) ∧
          (1 < (lucasU L (2 * m) / L.p).natAbs ∧
            ¬ (lucasU L (2 * m) / L.p).natAbs.Prime)) ∧
      (Odd L.p ∨ (L.p ≡ 0 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 4]) ∨
          (L.p ≡ 2 [ZMOD 4] ∧ L.q ≡ -1 [ZMOD 8]) →
        jacobiSym (L.p ^ 2 - 4 * L.q) m =
            jacobiSym (L.p ^ 2 - 4 * L.q) (lucasU L m).natAbs ∧
          jacobiSym (L.p ^ 2 - 4 * L.q) m =
            jacobiSym (L.p ^ 2 - 4 * L.q) (lucasU L (2 * m) / L.p).natAbs)
    := by
  have hpos := candidates_pos L hP hD m hm1 hm
  have hodd := odd_lucasU_coprime_discr L hcop hP m hm hmc h3
  refine ⟨hpos.1, hpos.2, hodd.1, hodd.2.1,
    candidates_coprime L hcop hP m hm1 hm hmc h3, ?_, ?_⟩
  · intro hprime
    have hm5 : 5 ≤ m := by
      by_contra h
      have hm3 : m = 3 := by obtain ⟨k, hk⟩ := hm; omega
      exact hprime (hm3 ▸ Nat.prime_three)
    have hc := lucasU_composite_of_discr_pos L hcop hP hD m hm5 hm
    exact ⟨hc.1 hprime, hc.2⟩
  · intro hcase
    have huo : Odd (lucasU L m).natAbs := by
      have h := hodd.1
      rw [← Int.natAbs_of_nonneg hpos.1.le] at h
      exact_mod_cast h
    have hwo : Odd (lucasU L (2 * m) / L.p).natAbs := by
      have h := hodd.2.1
      rw [← Int.natAbs_of_nonneg hpos.2.le] at h
      exact_mod_cast h
    have transfer (d : ℕ) (hd : d % 4 = 1) (hdD : (d : ℤ) ∣ L.p ^ 2 - 4 * L.q) :=
      candidates_jacobi_factor L hcop m d hm hd hdD hpos.1.le hpos.2.le huo hwo
    rcases hcase with hp | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · obtain ⟨k, hk⟩ := hp
      have hD4 : (L.p ^ 2 - 4 * L.q) % 4 = 1 := by
        have he : L.p ^ 2 - 4 * L.q = 4 * (k * (k + 1) - L.q) + 1 := by rw [hk]; ring
        omega
      have hDn : ((L.p ^ 2 - 4 * L.q).toNat : ℤ) = L.p ^ 2 - 4 * L.q :=
        Int.toNat_of_nonneg hD.le
      have hr := transfer (L.p ^ 2 - 4 * L.q).toNat (by omega) (by rw [hDn])
      simpa only [hDn] using hr
    · have hp4 : L.p % 4 = 0 := by simpa only [Int.ModEq, Int.zero_emod] using hp
      obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hp4
      let d : ℤ := 4 * a ^ 2 - L.q
      have hDd : L.p ^ 2 - 4 * L.q = 4 * d := by dsimp [d]; rw [ha]; ring
      have hdpos : 0 ≤ d := by nlinarith
      have hq4 : L.q % 4 = 3 := by simpa [Int.ModEq] using hq
      have hd4 : d % 4 = 1 := by dsimp [d]; omega
      have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hdpos
      have hr := transfer d.toNat (by omega) (by rw [hdn, hDd]; exact dvd_mul_left d 4)
      rw [hdn] at hr
      rw [hDd, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_four hm, jacobiSym.at_four huo, jacobiSym.at_four hwo,
        one_mul, one_mul, one_mul]
      exact hr
    · have hp4 : L.p % 4 = 2 := by simpa [Int.ModEq] using hp
      have hq8 : L.q % 8 = 7 := by simpa [Int.ModEq] using hq
      let a : ℤ := L.p / 4
      let b : ℤ := L.q / 8
      have hpa : L.p = 4 * a + 2 := by dsimp [a]; omega
      have hqb : L.q = 8 * b + 7 := by dsimp [b]; omega
      let d : ℤ := 2 * (a * (a + 1)) - 4 * b - 3
      have hDd : L.p ^ 2 - 4 * L.q = 8 * d := by dsimp [d]; rw [hpa, hqb]; ring
      have hdpos : 0 ≤ d := by nlinarith
      have hd4 : d % 4 = 1 := by
        obtain ⟨k, hk⟩ := Int.even_mul_succ_self a
        have he : d = 4 * (k - b - 1) + 1 := by dsimp [d]; rw [hk]; ring
        omega
      have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hdpos
      have hr := transfer d.toNat (by omega) (by rw [hdn, hDd]; exact dvd_mul_left d 8)
      rw [hdn] at hr
      have he := candidates_mod_eight L hP hp hq m hm
      have hu8 : jacobiSym 2 (lucasU L m).natAbs = jacobiSym 2 m := by
        rw [jacobiSym.at_two huo, jacobiSym.at_two hm]
        have hcast : ((lucasU L m).natAbs : ZMod 8) = (lucasU L m : ZMod 8) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.1.le]
        rw [hcast, he.1, map_mul, map_pow, show ZMod.χ₈ (-1) = 1 by decide, one_pow, one_mul]
      have hw8 : jacobiSym 2 (lucasU L (2 * m) / L.p).natAbs = jacobiSym 2 m := by
        rw [jacobiSym.at_two hwo, jacobiSym.at_two hm]
        have hcast : ((lucasU L (2 * m) / L.p).natAbs : ZMod 8) =
            ((lucasU L (2 * m) / L.p : ℤ) : ZMod 8) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.2.le]
        rw [hcast, he.2]
      have hDfactor : L.p ^ 2 - 4 * L.q = 4 * (2 * d) := by rw [hDd]; ring
      simp only [hDfactor, jacobiSym.mul_left, jacobiSym.at_four hm, jacobiSym.at_four huo,
        jacobiSym.at_four hwo, one_mul, hu8, hw8, ← hr.1, ← hr.2, and_self]

end MetaMathlibExt
