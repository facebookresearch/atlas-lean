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
import Mathlib.NumberTheory.LSeries.PrimesInAP
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
import Mathlib.Tactic.LinearCombination

/-! # Frobenius and non-Frobenius pseudoprimes of the form `U_{2m}/P`

This module proves `infinite_lucasU_two_mul_div_frobenius_and_not`: for a nondegenerate Lucas
pair `(P, Q)` with `Q = ±1` and `P` odd when `Q = 1`, infinitely many numbers
`N = |U_{2m}/P|` with `m` an odd prime are Lucas and Frobenius pseudoprimes, and infinitely
many are Lucas but not Frobenius pseudoprimes.

The proof writes `U_{2m}/P` as the term `W_m` of the Lucas sequence with parameters
`(P² - 2Q, 1)`. By Dirichlet's theorem there are infinitely many primes `m ≡ 1` and
infinitely many primes `m ≡ -1` modulo `12 |P| |D|`, where `D = P² - 4Q`. For these, `W_m`
is congruent to `m` modulo `4` and modulo `D`, which fixes the Jacobi symbol `(D/N)` and the
residue of `N - (D/N)` modulo `4m`. The sequences `U` and `V` are periodic modulo `N` with
period `4m`, so the four Frobenius congruences hold when `m ≡ 1`, and the Dickson congruence
of the second kind fails when `m ≡ -1`.

## References

* Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25
  (2025), Article A107, Theorem 6.11.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-- For the parameters of the theorem, `P ≠ 0` and `D ≠ 0`. -/
private theorem p_ne_zero_and_discr_ne_zero (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (hP : L.q = 1 → Odd L.p) : L.p ≠ 0 ∧ L.p ^ 2 - 4 * L.q ≠ 0 := by
  rcases hQ with hq | hq
  · obtain ⟨k, hk⟩ := hP hq
    rw [hq, hk]
    have h : (2 * k + 1) ^ 2 - 4 * 1 = 2 * (2 * k ^ 2 + 2 * k - 2) + 1 := by ring
    rw [h]
    omega
  · constructor
    · intro hp
      apply hL.2 1 (-1)
      · simp [hp]
      · simp [hq]
      · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩
    · rw [hq]
      nlinarith [sq_nonneg L.p]

/-- The parameters `(P² - 2Q, 1)` of the even-index subsequence. -/
private def evenParams (L : LucasSequenceParams) : LucasSequenceParams :=
  ⟨L.p ^ 2 - 2 * L.q, 1, one_ne_zero⟩

private theorem evenParams_p (L : LucasSequenceParams) :
    (evenParams L).p = L.p ^ 2 - 2 * L.q := rfl

private theorem evenParams_q (L : LucasSequenceParams) : (evenParams L).q = 1 := rfl

/-- `U_{2n} = P W_n` when `Q² = 1`. -/
private theorem lucasU_two_mul_eq_mul_evenParams (L : LucasSequenceParams) (hq : L.q ^ 2 = 1)
    (n : ℕ) : lucasU L (2 * n) = L.p * lucasU (evenParams L) n := by
  have hrec := (subsequence_secondOrderRecurrence L (lucasU L) (lucasU_add_two L) 2 0
    (by norm_num)).1
  have hV2 : lucasV L 2 = L.p ^ 2 - 2 * L.q := by simp only [lucasV]; ring
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU]
  | more n ih0 ih1 =>
    have h := hrec n
    simp only [add_zero] at h
    rw [h, hV2, hq, ih0, ih1, lucasU_add_two (evenParams L) n, evenParams_p, evenParams_q]
    ring

/-- A Lucas sequence with `Q = 1` and `P ≥ 2` satisfies `n ≤ W_n < W_{n+1}`. -/
private theorem lucasU_growth_of_q_eq_one (M : LucasSequenceParams) (hq : M.q = 1)
    (hc : 2 ≤ M.p) (n : ℕ) :
    (n : ℤ) ≤ lucasU M n ∧ lucasU M n + 1 ≤ lucasU M (n + 1) := by
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hnn : 0 ≤ lucasU M (n + 1) := by
      linarith [show (0 : ℤ) ≤ n from Nat.cast_nonneg n]
    refine ⟨by push_cast; linarith, ?_⟩
    change lucasU M (n + 1) + 1 ≤ lucasU M (n + 2)
    rw [lucasU_add_two, hq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hnn]

/-- For `Q = 1` and `P ≡ 2, 3 (mod 4)`, `W_m ≡ m (mod 4)` when `m ≡ ±1 (mod 12)`. -/
private theorem lucasU_emod_four_of_q_eq_one (M : LucasSequenceParams) (hq : M.q = 1)
    (hc : M.p % 4 = 2 ∨ M.p % 4 = 3) (m : ℕ) (hm : m % 12 = 1 ∨ m % 12 = 11) :
    lucasU M m % 4 = (m : ℤ) % 4 := by
  have hrec (n : ℕ) : ((lucasU M (n + 2) : ℤ) : ZMod 4) =
      (M.p : ZMod 4) * (lucasU M (n + 1) : ZMod 4) - (lucasU M n : ZMod 4) := by
    rw [lucasU_add_two, hq]
    push_cast
    ring
  rcases hc with hc | hc
  · have hp : (M.p : ZMod 4) = 2 := by
      have h := (ZMod.intCast_eq_intCast_iff' M.p 2 4).mpr (by push_cast; omega)
      simpa using h
    have key (n : ℕ) : ((lucasU M n : ℤ) : ZMod 4) = ((n : ℤ) : ZMod 4) := by
      induction n using Nat.twoStepInduction with
      | zero => simp [lucasU]
      | one => simp [lucasU]
      | more n ih0 ih1 =>
        rw [hrec, hp, ih0, ih1]
        push_cast
        ring
    have h := (ZMod.intCast_eq_intCast_iff' _ _ 4).mp (key m)
    push_cast at h
    exact h
  · have hp : (M.p : ZMod 4) = 3 := by
      have h := (ZMod.intCast_eq_intCast_iff' M.p 3 4).mpr (by push_cast; omega)
      simpa using h
    have h4 : (4 : ZMod 4) = 0 := rfl
    have hper (n : ℕ) : ((lucasU M (n + 3) : ℤ) : ZMod 4) = (lucasU M n : ZMod 4) := by
      have e1 : ((lucasU M (n + 3) : ℤ) : ZMod 4) =
          (M.p : ZMod 4) * (lucasU M (n + 2) : ZMod 4) - (lucasU M (n + 1) : ZMod 4) :=
        hrec (n + 1)
      rw [e1, hrec n, hp]
      linear_combination (2 * ((lucasU M (n + 1) : ℤ) : ZMod 4) - (lucasU M n : ZMod 4)) * h4
    have key (k : ℕ) : ((lucasU M (3 * k + 1) : ℤ) : ZMod 4) = 1 ∧
        ((lucasU M (3 * k + 2) : ℤ) : ZMod 4) = 3 := by
      induction k with
      | zero => simp [lucasU, hp]
      | succ k ih =>
        rw [show 3 * (k + 1) + 1 = 3 * k + 1 + 3 by ring,
          show 3 * (k + 1) + 2 = 3 * k + 2 + 3 by ring, hper, hper]
        exact ih
    rcases hm with hm | hm
    · have h1 := (key (m / 3)).1
      rw [show 3 * (m / 3) + 1 = m by omega] at h1
      have h := (ZMod.intCast_eq_intCast_iff' (lucasU M m) 1 4).mp (by rw [h1]; simp)
      push_cast at h
      omega
    · have h1 := (key (m / 3)).2
      rw [show 3 * (m / 3) + 2 = m by omega] at h1
      have h := (ZMod.intCast_eq_intCast_iff' (lucasU M m) 3 4).mp (by rw [h1]; simp)
      push_cast at h
      omega

/-- `W_n ≡ n Q^{n+1} (mod D)` when `Q² = 1`. -/
private theorem discr_dvd_lucasU_evenParams_sub (L : LucasSequenceParams) (hq : L.q ^ 2 = 1)
    (n : ℕ) : L.p ^ 2 - 4 * L.q ∣ lucasU (evenParams L) n - n * L.q ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU]
  | one => simp [lucasU, hq]
  | more n ih0 ih1 =>
    obtain ⟨a, ha⟩ := ih0
    obtain ⟨b, hb⟩ := ih1
    refine ⟨lucasU (evenParams L) (n + 1) + 2 * L.q * b - a, ?_⟩
    rw [lucasU_add_two, evenParams_p, evenParams_q]
    push_cast
    push_cast at hb
    linear_combination 2 * L.q * hb - ha + (n : ℤ) * L.q ^ (n + 1) * hq

open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
/-- If `N` is odd, `N ∣ U_X` and `V_X ≡ 2 (mod N)`, then `U` and `V` are periodic modulo `N`
with period `X`. -/
private theorem lucas_periodic (L : LucasSequenceParams) (N : ℤ) (X : ℕ) (hN : IsCoprime N 2)
    (hU : N ∣ lucasU L X) (hV : N ∣ lucasV L X - 2) (r j : ℕ) :
    N ∣ lucasU L (r + X * j) - lucasU L r ∧ N ∣ lucasV L (r + X * j) - lucasV L r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu := two_mul_lucasU_add L (r + X * j) X
    have hv := two_mul_lucasV_add L (r + X * j) X
    rw [show r + X * (j + 1) = r + X * j + X by ring]
    obtain ⟨a, ha⟩ := hU
    obtain ⟨b, hb⟩ := hV
    obtain ⟨c, hc⟩ := ih.1
    obtain ⟨d, hd⟩ := ih.2
    constructor
    · apply hN.dvd_of_dvd_mul_left
      refine ⟨lucasU L (r + X * j) * b + lucasV L (r + X * j) * a + 2 * c, ?_⟩
      linear_combination hu + lucasU L (r + X * j) * hb + lucasV L (r + X * j) * ha + 2 * hc
    · apply hN.dvd_of_dvd_mul_left
      refine ⟨lucasV L (r + X * j) * b +
        (L.p ^ 2 - 4 * L.q) * lucasU L (r + X * j) * a + 2 * d, ?_⟩
      linear_combination hv + lucasV L (r + X * j) * hb +
        (L.p ^ 2 - 4 * L.q) * lucasU L (r + X * j) * ha + 2 * hd

/-- If `N ∣ U_{2m}` and `Q² = 1`, then `N ∣ U_{4m}` and `V_{4m} ≡ 2 (mod N)`. -/
private theorem dvd_lucasU_four_mul (L : LucasSequenceParams) (hq2 : L.q ^ 2 = 1) (N : ℤ)
    (m : ℕ) (hN : N ∣ lucasU L (2 * m)) :
    N ∣ lucasU L (2 * (2 * m)) ∧ N ∣ lucasV L (2 * (2 * m)) - 2 := by
  have hU := lucasU_two_mul_eq_lucasU_mul_lucasV L (2 * m)
  have hV := lucasV_two_mul L (2 * m)
  have hsq := lucasV_sq_eq L (2 * m)
  have hq : L.q ^ (2 * m) = 1 := by rw [pow_mul, hq2, one_pow]
  obtain ⟨a, ha⟩ := hN
  refine ⟨⟨a * lucasV L (2 * m), by rw [hU, ha]; ring⟩,
    ⟨(L.p ^ 2 - 4 * L.q) * a * lucasU L (2 * m), ?_⟩⟩
  linear_combination hV + hsq + (L.p ^ 2 - 4 * L.q) * lucasU L (2 * m) * ha + 2 * hq

/-- If `N ∣ U_{2m}` with `m` prime and `N` coprime to `P`, then `m` divides every positive
index `k` with `N ∣ U_k`. -/
private theorem dvd_of_dvd_lucasU (L : LucasSequenceParams) (hQ : L.q = 1 ∨ L.q = -1)
    (N m k : ℕ) (hm : m.Prime) (hN1 : 1 < N) (hNP : IsCoprime (N : ℤ) L.p)
    (hNU : (N : ℤ) ∣ lucasU L (2 * m)) (hk : 0 < k) (hNk : (N : ℤ) ∣ lucasU L k) : m ∣ k := by
  have hrank := (lucasRankOfAppearance_properties L).1
  have hNq : Int.gcd N L.q = 1 := by rcases hQ with h | h <;> simp [h]
  have h1 := (hrank N (2 * m) (by omega) (by have := hm.pos; omega) hNq).mp hNU
  have h2 := (hrank N k (by omega) hk hNq).mp hNk
  by_contra hmk
  have hcop : Nat.Coprime (lucasRankOfAppearance L N) m :=
    ((Nat.Prime.coprime_iff_not_dvd hm).mpr (fun h => hmk (h.trans h2))).symm
  have h3 : lucasRankOfAppearance L N ∣ 2 := hcop.dvd_of_dvd_mul_right h1
  have h4 := (hrank N 2 (by omega) (by norm_num) hNq).mpr h3
  rw [lucasU_two] at h4
  have h5 : (N : ℤ) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hNP
    rw [← huv]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h4 _)
  have h6 : N ∣ 1 := by exact_mod_cast h5
  have := Nat.le_of_dvd one_pos h6
  omega

/-- `V_{2m} ≢ 2 (mod N)` for `N = U_{2m}/P` odd and coprime to `D`, `m ≥ 3` odd. -/
private theorem not_dvd_lucasV_two_mul_sub_two (L : LucasSequenceParams)
    (hQ : L.q = 1 ∨ L.q = -1) (hP0 : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) (m : ℕ)
    (hm3 : 3 ≤ m) (hmodd : Odd m) (N : ℤ) (hNodd : Odd N) (hPN : L.p * N = lucasU L (2 * m))
    (hND : IsCoprime N (L.p ^ 2 - 4 * L.q)) : ¬ N ∣ lucasV L (2 * m) - 2 := by
  intro hdvd
  have hUV := lucasU_two_mul_eq_lucasU_mul_lucasV L m
  obtain ⟨w, hw⟩ := (p_dvd_lucasU_two_mul_and_lucasV_of_odd L).2 m hmodd
  have hNw : N = lucasU L m * w :=
    mul_left_cancel₀ hP0 (by rw [hPN, hUV, hw]; ring)
  have hsq := lucasV_sq_eq L m
  have hV2 := lucasV_two_mul L m
  have hQm : L.q ^ m = L.q := by
    rcases hQ with h | h
    · rw [h, one_pow]
    · rw [h]
      exact Odd.neg_one_pow hmodd
  obtain ⟨hgu, hgv, -⟩ := lucas_abs_strictMono_of_discr_pos L hP0 hD
  have hVm : |L.p| < |lucasV L m| := by
    have key (k : ℕ) : |lucasV L 1| < |lucasV L (k + 2)| := by
      induction k with
      | zero => exact hgv 1 le_rfl
      | succ k ih => exact ih.trans (hgv (k + 2) (by omega))
    have h := key (m - 2)
    have h1 : lucasV L 1 = L.p := rfl
    rwa [h1, show m - 2 + 2 = m by omega] at h
  have hUm : |L.p| < |lucasU L m| := by
    have key (k : ℕ) : |lucasU L 2| < |lucasU L (k + 3)| := by
      induction k with
      | zero => exact hgu 2 le_rfl
      | succ k ih => exact ih.trans (hgu (k + 3) (by omega))
    have h := key (m - 3)
    rwa [lucasU_two, show m - 3 + 3 = m by omega] at h
  obtain ⟨p, hp, hpU, hpV, hpN⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lucasU L m ∧
      (p : ℤ) ∣ lucasV L m ∧ (p : ℤ) ∣ N := by
    rcases hQ with hq | hq
    · have hw1 : w.natAbs ≠ 1 := by
        intro h1
        have habs : |w| = 1 := by rw [Int.abs_eq_natAbs, h1, Nat.cast_one]
        rw [hw, abs_mul, habs, mul_one] at hVm
        exact lt_irrefl _ hVm
      obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd hw1
      have hpw' : (p : ℤ) ∣ w := Int.ofNat_dvd_left.mpr hpw
      have hpN : (p : ℤ) ∣ N := by
        rw [hNw]
        exact dvd_mul_of_dvd_right hpw' _
      have hNU : N ∣ lucasU L m ^ 2 := by
        apply hND.dvd_of_dvd_mul_left
        have h : lucasV L (2 * m) - 2 = (L.p ^ 2 - 4 * L.q) * lucasU L m ^ 2 := by
          rw [hV2, hsq, hQm, hq]
          ring
        rwa [h] at hdvd
      refine ⟨p, hp, (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (hpN.trans hNU), ?_, hpN⟩
      rw [hw]
      exact dvd_mul_of_dvd_right hpw' _
    · have hu1 : (lucasU L m).natAbs ≠ 1 := by
        intro h1
        have habs : |lucasU L m| = 1 := by rw [Int.abs_eq_natAbs, h1, Nat.cast_one]
        linarith [Int.one_le_abs hP0]
      obtain ⟨p, hp, hpu⟩ := Nat.exists_prime_and_dvd hu1
      have hpU : (p : ℤ) ∣ lucasU L m := Int.ofNat_dvd_left.mpr hpu
      have hpN : (p : ℤ) ∣ N := by
        rw [hNw]
        exact dvd_mul_of_dvd_left hpU _
      have hNV : N ∣ lucasV L m ^ 2 := by
        have h : lucasV L (2 * m) - 2 = lucasV L m ^ 2 := by
          rw [hV2, hQm, hq]
          ring
        rwa [h] at hdvd
      exact ⟨p, hp, hpU, (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (hpN.trans hNV), hpN⟩
  have hpp : (p : ℤ) * p ∣ 4 * L.q ^ m := by
    have h : 4 * L.q ^ m =
        lucasV L m * lucasV L m - (L.p ^ 2 - 4 * L.q) * (lucasU L m * lucasU L m) := by
      linear_combination -hsq
    rw [h]
    exact dvd_sub (mul_dvd_mul hpV hpV) (dvd_mul_of_dvd_right (mul_dvd_mul hpU hpU) _)
  have h4 : (p : ℤ) * p ∣ 4 := by
    rw [hQm] at hpp
    rcases hQ with h | h <;> rw [h] at hpp <;> simpa using hpp
  have hp2 : p = 2 := by
    have h : p * p ∣ 4 := by exact_mod_cast h4
    have hle := Nat.le_of_dvd (by norm_num) h
    have := hp.two_le
    have : p ≤ 2 := by nlinarith
    omega
  rw [hp2] at hpN
  exact (Int.not_even_iff_odd.mpr hNodd) (even_iff_two_dvd.mpr (by exact_mod_cast hpN))

/-- If `N ≡ 1 (mod 4a)` then the Jacobi symbol `(a/N)` is `1`. -/
private theorem jacobi_eq_one_of_modEq_one (a : ℤ) (ha : a ≠ 0) (N : ℕ) (hN : Odd N)
    (h : (N : ℤ) ≡ 1 [ZMOD 4 * a]) : jacobiSym a N = 1 := by
  rw [jacobiSym.mod_right a hN]
  have hK : 1 < 4 * a.natAbs := by
    have := Int.natAbs_pos.mpr ha
    omega
  have h' : N ≡ 1 [MOD 4 * a.natAbs] := by
    apply Int.natCast_modEq_iff.mp
    apply Int.modEq_iff_dvd.mpr
    have h2 := Int.modEq_iff_dvd.mp h
    push_cast
    rw [show (4 : ℤ) * |a| = |4 * a| by rw [abs_mul]; norm_num]
    exact (abs_dvd _ _).mpr h2
  rw [show N % (4 * a.natAbs) = 1 % (4 * a.natAbs) from h', Nat.mod_eq_of_lt hK,
    jacobiSym.one_right]

/-- If `a > 0`, `a ≡ 1 (mod 4)` and `N ≡ -1 (mod 4a)`, then `(a/N) = 1`. -/
private theorem jacobi_eq_one_of_modEq_neg_one (a : ℤ) (ha : 0 < a) (ha4 : a % 4 = 1) (N : ℕ)
    (hN : Odd N) (h : (N : ℤ) ≡ -1 [ZMOD 4 * a]) : jacobiSym a N = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n := ⟨a.toNat, (Int.toNat_of_nonneg ha.le).symm⟩
  have hn1 : 1 ≤ n := by omega
  have hn4 : n % 4 = 1 := by omega
  rw [jacobiSym.mod_right _ hN, Int.natAbs_natCast]
  have h' : N % (4 * n) = 4 * n - 1 := by
    have h2 : N ≡ 4 * n - 1 [MOD 4 * n] := by
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
      refine ⟨k + 1, ?_⟩
      push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * n)]
      linear_combination hk
    rw [show N % (4 * n) = (4 * n - 1) % (4 * n) from h2, Nat.mod_eq_of_lt (by omega)]
  rw [h', jacobiSym.quadratic_reciprocity_one_mod_four hn4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (((4 * n - 1 : ℕ) : ℤ)) % (n : ℕ) = (-1 : ℤ) % (n : ℕ) := by
    change Int.ModEq (n : ℕ) _ _
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-4, ?_⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ 4 * n)]
    ring
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four hn4]

/-- Facts shared by both residue classes `m ≡ s (mod 12 |P| |D|)`, `s = ±1`. -/
private theorem candidate_facts (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q)
    (hQ : L.q = 1 ∨ L.q = -1) (hP : L.q = 1 → Odd L.p) (m : ℕ) (hm : m.Prime) (hm5 : 5 ≤ m)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hmod : (m : ℤ) ≡ s [ZMOD (12 * L.p.natAbs * (L.p ^ 2 - 4 * L.q).natAbs : ℕ)])
    (N : ℕ) (hN : N = (lucasU L (2 * m) / L.p).natAbs) :
    Odd m ∧ L.p ≠ 0 ∧ 0 < L.p ^ 2 - 4 * L.q ∧ m ≤ N ∧ IsLucasPseudoprime L N ∧
      IsCoprime (N : ℤ) (L.p * (L.p ^ 2 - 4 * L.q)) ∧ L.p * N = lucasU L (2 * m) ∧
      (N : ℤ) ≡ s [ZMOD 4] ∧ (N : ℤ) ≡ s [ZMOD (L.p ^ 2 - 4 * L.q)] := by
  obtain ⟨hP0, -⟩ := p_ne_zero_and_discr_ne_zero L hL hQ hP
  have hq2 : L.q ^ 2 = 1 := by rcases hQ with h | h <;> rw [h] <;> norm_num
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hcast : ((12 * L.p.natAbs * (L.p ^ 2 - 4 * L.q).natAbs : ℕ) : ℤ) =
      12 * (|L.p| * |L.p ^ 2 - 4 * L.q|) := by
    push_cast
    ring
  have h12 : (m : ℤ) ≡ s [ZMOD 12] :=
    hmod.of_dvd (by rw [hcast]; exact dvd_mul_right _ _)
  have hPD : (m : ℤ) ≡ s [ZMOD (L.p * (L.p ^ 2 - 4 * L.q))] :=
    hmod.of_dvd (by
      rw [hcast]
      exact Dvd.dvd.mul_left (mul_dvd_mul (self_dvd_abs _) (self_dvd_abs _)) _)
  have hmD' : (m : ℤ) ≡ s [ZMOD (L.p ^ 2 - 4 * L.q)] :=
    hPD.of_dvd (dvd_mul_left _ _)
  have hm12 : m % 12 = 1 ∨ m % 12 = 11 := by
    unfold Int.ModEq at h12
    rcases hs with rfl | rfl <;> omega
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h3 : ¬ 3 ∣ m := by omega
  have hmD : Int.gcd m (L.p * (L.p ^ 2 - 4 * L.q)) = 1 := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hPD.symm
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨s, -s * k, by linear_combination s * hk + hs2⟩
  have hpar : Odd L.p ∨ (Even L.p ∧ L.q = -1) := by
    rcases Int.even_or_odd L.p with he | ho
    · right
      refine ⟨he, ?_⟩
      rcases hQ with h | h
      · exact absurd (hP h) (Int.not_odd_iff_even.mpr he)
      · exact h
    · exact Or.inl ho
  obtain ⟨hD, hNPD, -, hLuc⟩ := lucasU_two_mul_div_isLucasPseudoprime_of_q_eq_one_or_neg_one
    L hL hQ m hm5 (Or.inl ⟨hm, hmodd⟩) hmD (fun _ => h3)
  have hW := lucasU_two_mul_eq_mul_evenParams L hq2 m
  have hquot : lucasU L (2 * m) / L.p = lucasU (evenParams L) m := by
    rw [hW]
    exact Int.mul_ediv_cancel_left _ hP0
  have hc : 2 ≤ (evenParams L).p := by
    rw [evenParams_p]
    rcases hQ with h | h <;> rw [h] at hD ⊢ <;> nlinarith [sq_nonneg L.p]
  have hgrow := (lucasU_growth_of_q_eq_one (evenParams L) rfl hc m).1
  have hNW : (N : ℤ) = lucasU (evenParams L) m := by
    rw [hN, hquot]
    exact Int.natAbs_of_nonneg (by linarith [show (0 : ℤ) ≤ m from Nat.cast_nonneg m])
  have hc4 : (evenParams L).p % 4 = 2 ∨ (evenParams L).p % 4 = 3 := by
    rw [evenParams_p]
    rcases hpar with ⟨k, hk⟩ | ⟨⟨k, hk⟩, hq⟩
    · have h : L.p ^ 2 - 2 * L.q = 4 * (k ^ 2 + k) + 1 - 2 * L.q := by rw [hk]; ring
      rw [h]
      generalize k ^ 2 + k = t
      rcases hQ with hq | hq <;> rw [hq] <;> omega
    · have h : L.p ^ 2 - 2 * L.q = 4 * k ^ 2 + 2 := by rw [hk, hq]; ring
      rw [h]
      generalize k ^ 2 = t
      omega
  refine ⟨hmodd, hP0, hD, ?_, by rw [hN]; exact hLuc hpar, ?_, ?_, ?_, ?_⟩
  · have h : (m : ℤ) ≤ N := by rw [hNW]; exact hgrow
    exact_mod_cast h
  · rw [hNW, ← hquot]
    exact Int.isCoprime_iff_gcd_eq_one.mpr hNPD
  · rw [hNW, hW]
  · have h := lucasU_emod_four_of_q_eq_one (evenParams L) rfl hc4 m hm12
    unfold Int.ModEq at h12 ⊢
    rw [hNW, h]
    rcases hs with rfl | rfl <;> omega
  · have h := discr_dvd_lucasU_evenParams_sub L hq2 m
    have hQm : L.q ^ (m + 1) = 1 := by
      obtain ⟨j, hj⟩ := hmodd
      rw [show m + 1 = 2 * (j + 1) by omega, pow_mul, hq2, one_pow]
    rw [hQm, mul_one] at h
    rw [hNW]
    exact (Int.modEq_iff_dvd.mpr h).symm.trans hmD'

/-- For a prime `m ≡ 1 (mod 12 |P| |D|)`, `|U_{2m}/P|` is a Lucas and Frobenius pseudoprime. -/
private theorem frobenius_case (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q)
    (hQ : L.q = 1 ∨ L.q = -1) (hP : L.q = 1 → Odd L.p) (m : ℕ) (hm : m.Prime) (hm5 : 5 ≤ m)
    (hmod : (m : ℤ) ≡ 1 [ZMOD (12 * L.p.natAbs * (L.p ^ 2 - 4 * L.q).natAbs : ℕ)]) :
    Odd m ∧ m ≤ (lucasU L (2 * m) / L.p).natAbs ∧
      IsLucasPseudoprime L (lucasU L (2 * m) / L.p).natAbs ∧
      IsLucasFrobeniusPseudoprime L (lucasU L (2 * m) / L.p).natAbs := by
  set N := (lucasU L (2 * m) / L.p).natAbs with hN
  obtain ⟨hmodd, hP0, hD, hmN, hLuc, hNPD, hPN, hN4, hND⟩ :=
    candidate_facts L hL hQ hP m hm hm5 1 (Or.inl rfl) hmod N hN
  have hq2 : L.q ^ 2 = 1 := by rcases hQ with h | h <;> rw [h] <;> norm_num
  have hNodd := hLuc.1
  have hNU : (N : ℤ) ∣ lucasU L (2 * m) := ⟨L.p, by rw [← hPN]; ring⟩
  have hJ : jacobiSym (L.p ^ 2 - 4 * L.q) N = 1 := by
    rcases Int.even_or_odd L.p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hDk : L.p ^ 2 - 4 * L.q = 4 * (k ^ 2 - L.q) := by rw [hk]; ring
      have h2N : Int.gcd 2 N = 1 :=
        Int.isCoprime_iff_gcd_eq_one.mp ((Int.odd_natCast N).mpr hNodd).isCoprime_two.symm
      have hk0 : k ^ 2 - L.q ≠ 0 := by
        intro h
        rw [h, mul_zero] at hDk
        exact hD.ne' hDk
      rw [hDk, jacobiSym.mul_left, show (4 : ℤ) = 2 ^ 2 by norm_num, jacobiSym.sq_one' h2N,
        one_mul]
      apply jacobi_eq_one_of_modEq_one _ hk0 N hNodd
      rw [show (4 : ℤ) * (k ^ 2 - L.q) = L.p ^ 2 - 4 * L.q from hDk.symm]
      exact hND
    · apply jacobi_eq_one_of_modEq_one _ hD.ne' N hNodd
      have hDodd : Odd (L.p ^ 2 - 4 * L.q) := ⟨2 * k ^ 2 + 2 * k - 2 * L.q, by rw [hk]; ring⟩
      have hcop : (4 : ℤ).natAbs.Coprime (L.p ^ 2 - 4 * L.q).natAbs := by
        change Nat.Coprime (2 ^ 2) _
        exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (Int.natAbs_odd.mpr hDodd))
      exact (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hN4, hND⟩
  set I := lucasPseudoprimeIndex L N with hI
  have hIN : I + 1 = N := by
    have h : (I : ℤ) = N - 1 := by
      rw [hI]
      unfold lucasPseudoprimeIndex
      rw [hJ]
      exact Int.toNat_of_nonneg (by have := hLuc.2.1; omega)
    omega
  have hmI : m ∣ I :=
    dvd_of_dvd_lucasU L hQ N m I hm hLuc.2.1 hNPD.of_mul_right_left hNU
      (by have := hLuc.2.1; omega) hLuc.2.2.2.2
  have h4I : 4 ∣ I := by
    unfold Int.ModEq at hN4
    omega
  have hcop4 : Nat.Coprime 4 m := by
    change Nat.Coprime (2 ^ 2) m
    exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hmodd)
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop4 h4I hmI
  have hX := dvd_lucasU_four_mul L hq2 N m hNU
  have hN2 : IsCoprime (N : ℤ) 2 := ((Int.odd_natCast N).mpr hNodd).isCoprime_two
  have hper (r : ℕ) := lucas_periodic L N (2 * (2 * m)) hN2 hX.1 hX.2 r j
  have hN1 : N = 1 + 2 * (2 * m) * j := by rw [← hIN, hj]; ring
  have hI0 : I = 0 + 2 * (2 * m) * j := by rw [hj]; ring
  have hU1 := (hper 1).1
  have hV1 := (hper 1).2
  have hV0 := (hper 0).2
  rw [← hN1] at hU1 hV1
  rw [← hI0] at hV0
  have hNQD : Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1 := hLuc.2.2.2.1
  refine ⟨hmodd, hmN, hLuc, ?_, hLuc, ⟨hNodd, hLuc.2.1, hLuc.2.2.1, hNQD, ?_⟩,
    ⟨hNodd, hLuc.2.1, hLuc.2.2.1, hNQD, ?_⟩, ⟨hNodd, hLuc.2.1, hLuc.2.2.1, hNQD, ?_⟩⟩
  · have hq : IsCoprime (N : ℤ) L.q := by
      rcases hQ with h | h <;> rw [h]
      · exact isCoprime_one_right
      · exact isCoprime_one_right.neg_right
    apply Int.isCoprime_iff_gcd_eq_one.mp
    rw [show L.p * L.q * (L.p ^ 2 - 4 * L.q) = L.p * (L.p ^ 2 - 4 * L.q) * L.q by ring]
    exact hNPD.mul_right hq
  · rw [hJ]
    exact (Int.modEq_iff_dvd.mpr hU1).symm
  · exact (Int.modEq_iff_dvd.mpr hV1).symm
  · rw [hJ]
    norm_num
    exact (Int.modEq_iff_dvd.mpr hV0).symm

/-- For a prime `m ≡ -1 (mod 12 |P| |D|)`, `|U_{2m}/P|` is a Lucas pseudoprime but not a
Frobenius pseudoprime. -/
private theorem not_frobenius_case (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1) (hP : L.q = 1 → Odd L.p)
    (m : ℕ) (hm : m.Prime) (hm5 : 5 ≤ m)
    (hmod : (m : ℤ) ≡ -1 [ZMOD (12 * L.p.natAbs * (L.p ^ 2 - 4 * L.q).natAbs : ℕ)]) :
    Odd m ∧ m ≤ (lucasU L (2 * m) / L.p).natAbs ∧
      IsLucasPseudoprime L (lucasU L (2 * m) / L.p).natAbs ∧
      ¬ IsLucasFrobeniusPseudoprime L (lucasU L (2 * m) / L.p).natAbs := by
  set N := (lucasU L (2 * m) / L.p).natAbs with hN
  obtain ⟨hmodd, hP0, hD, hmN, hLuc, hNPD, hPN, hN4, hND⟩ :=
    candidate_facts L hL hQ hP m hm hm5 (-1) (Or.inr rfl) hmod N hN
  have hq2 : L.q ^ 2 = 1 := by rcases hQ with h | h <;> rw [h] <;> norm_num
  have hNodd := hLuc.1
  have hNU : (N : ℤ) ∣ lucasU L (2 * m) := ⟨L.p, by rw [← hPN]; ring⟩
  refine ⟨hmodd, hmN, hLuc, fun hF => ?_⟩
  have hcong := hF.2.2.2.2.2.2.2.2
  have hNQD : Int.gcd N (L.q * (L.p ^ 2 - 4 * L.q)) = 1 := hLuc.2.2.2.1
  have hJ : jacobiSym (L.p ^ 2 - 4 * L.q) N = 1 ∨
      (jacobiSym (L.p ^ 2 - 4 * L.q) N = -1 ∧ L.q = -1) := by
    rcases Int.even_or_odd L.p with he | ⟨k, hk⟩
    · have hq : L.q = -1 := by
        rcases hQ with h | h
        · exact absurd (hP h) (Int.not_odd_iff_even.mpr he)
        · exact h
      have hg : Int.gcd (L.p ^ 2 - 4 * L.q) N = 1 := by
        have h := Int.isCoprime_iff_gcd_eq_one.mpr hNQD
        exact Int.isCoprime_iff_gcd_eq_one.mp h.of_mul_right_right.symm
      rcases jacobiSym.eq_one_or_neg_one hg with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hq⟩
    · left
      have hD4 : (L.p ^ 2 - 4 * L.q) % 4 = 1 := by
        have h : L.p ^ 2 - 4 * L.q = 4 * (k ^ 2 + k - L.q) + 1 := by rw [hk]; ring
        rw [h]
        generalize k ^ 2 + k - L.q = t
        omega
      apply jacobi_eq_one_of_modEq_neg_one _ hD hD4 N hNodd
      have hDodd : Odd (L.p ^ 2 - 4 * L.q) :=
        ⟨2 * k ^ 2 + 2 * k - 2 * L.q, by rw [hk]; ring⟩
      have hcop : (4 : ℤ).natAbs.Coprime (L.p ^ 2 - 4 * L.q).natAbs := by
        change Nat.Coprime (2 ^ 2) _
        exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (Int.natAbs_odd.mpr hDodd))
      exact (Int.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hN4, hND⟩
  have hX := dvd_lucasU_four_mul L hq2 N m hNU
  have hN2 : IsCoprime (N : ℤ) 2 := ((Int.odd_natCast N).mpr hNodd).isCoprime_two
  set I := lucasPseudoprimeIndex L N with hI
  rcases hJ with hJ | ⟨hJ, hq⟩
  · have hIN : I + 1 = N := by
      have h : (I : ℤ) = N - 1 := by
        rw [hI]
        unfold lucasPseudoprimeIndex
        rw [hJ]
        exact Int.toNat_of_nonneg (by have := hLuc.2.1; omega)
      omega
    have hmI : m ∣ I :=
      dvd_of_dvd_lucasU L hQ N m I hm hLuc.2.1 hNPD.of_mul_right_left hNU
        (by have := hLuc.2.1; omega) hLuc.2.2.2.2
    have hI4 : I % 4 = 2 := by
      unfold Int.ModEq at hN4
      omega
    have hcop2 : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hmodd
    obtain ⟨u, hu⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop2 (by omega : 2 ∣ I) hmI
    rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
    · have h : I = 4 * (m * v) := by rw [hu, hv]; ring
      omega
    · have hIv : I = 2 * m + 2 * (2 * m) * v := by rw [hu, hv]; ring
      have hV := (lucas_periodic L N (2 * (2 * m)) hN2 hX.1 hX.2 (2 * m) v).2
      rw [← hIv] at hV
      rw [hJ] at hcong
      norm_num at hcong
      have h2 : (N : ℤ) ∣ lucasV L (2 * m) - 2 := by
        have h := (Int.modEq_iff_dvd.mpr hV).symm.symm.trans hcong
        have h' := Int.modEq_iff_dvd.mp h.symm
        exact h'
      exact not_dvd_lucasV_two_mul_sub_two L hQ hP0 hD m (by omega) hmodd N
        ((Int.odd_natCast N).mpr hNodd) hPN hNPD.of_mul_right_right h2
  · have hIN : (I : ℤ) = N + 1 := by
      rw [hI]
      unfold lucasPseudoprimeIndex
      rw [hJ]
      exact Int.toNat_of_nonneg (by omega)
    have hmI : m ∣ I :=
      dvd_of_dvd_lucasU L hQ N m I hm hLuc.2.1 hNPD.of_mul_right_left hNU
        (by omega) hLuc.2.2.2.2
    have h4I : 4 ∣ I := by
      unfold Int.ModEq at hN4
      omega
    have hcop4 : Nat.Coprime 4 m := by
      change Nat.Coprime (2 ^ 2) m
      exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hmodd)
    obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop4 h4I hmI
    have hI0 : I = 0 + 2 * (2 * m) * j := by rw [hj]; ring
    have hV := (lucas_periodic L N (2 * (2 * m)) hN2 hX.1 hX.2 0 j).2
    rw [← hI0] at hV
    rw [hJ, hq] at hcong
    norm_num at hcong
    have h1 : lucasV L I ≡ 2 [ZMOD N] := (Int.modEq_iff_dvd.mpr hV).symm
    have h2 : (N : ℤ) ∣ 4 := by
      have h := Int.modEq_iff_dvd.mp (h1.symm.trans hcong)
      have h' : (N : ℤ) ∣ -4 := by simpa using h
      exact (dvd_neg).mp h'
    have h3 : N ∣ 4 := by exact_mod_cast h2
    have h5 := Nat.le_of_dvd (by norm_num) h3
    have h6 := hLuc.2.1
    have h7 : N = 3 := by
      obtain ⟨t, ht⟩ := hNodd
      omega
    rw [h7] at h3
    norm_num at h3

end Helpers

/-- **Frobenius and non-Frobenius pseudoprimes of the form $U_{2m}/P$.** Let $P$ and $Q$ be
integers forming a nondegenerate Lucas pair with $Q = \pm 1$, with $P$ odd if $Q = 1$, and let
$(U_n)$ be the Lucas sequence $U(P, Q)$. Call $m$ admissible if it is an odd prime or a Lucas
pseudoprime with parameters $P$ and $Q$. Then infinitely many natural numbers $N = |U_{2m}/P|$
with $m$ admissible are both Lucas pseudoprimes and Frobenius pseudoprimes with parameters $P$
and $Q$, and infinitely many such $N$ are Lucas pseudoprimes but not Frobenius pseudoprimes.

Nondegeneracy is assumed explicitly, and the statement fails without it: for $(P, Q) = (1, 1)$
the sequence $U$ runs $0, 1, 1, 0, -1, -1, \dots$, so $U_{2m}/P \in \{0, \pm 1\}$ is never a
pseudoprime.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 6.11 (`integers-2025-A107-thm-6-11`). -/
public theorem infinite_lucasU_two_mul_div_frobenius_and_not
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hQ : L.q = 1 ∨ L.q = -1)
    (hP : L.q = 1 → Odd L.p) :
    {N : ℕ | ∃ m : ℕ, ((m.Prime ∧ Odd m) ∨ IsLucasPseudoprime L m) ∧
      N = (lucasU L (2 * m) / L.p).natAbs ∧ IsLucasPseudoprime L N ∧
        IsLucasFrobeniusPseudoprime L N}.Infinite ∧
    {N : ℕ | ∃ m : ℕ, ((m.Prime ∧ Odd m) ∨ IsLucasPseudoprime L m) ∧
      N = (lucasU L (2 * m) / L.p).natAbs ∧ IsLucasPseudoprime L N ∧
        ¬ IsLucasFrobeniusPseudoprime L N}.Infinite := by
  obtain ⟨hP0, hD0⟩ := p_ne_zero_and_discr_ne_zero L hL hQ hP
  have hM0 : 12 * L.p.natAbs * (L.p ^ 2 - 4 * L.q).natAbs ≠ 0 := by
    have h1 := Int.natAbs_pos.mpr hP0
    have h2 := Int.natAbs_pos.mpr hD0
    positivity
  constructor
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨m, hmB, hm, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_zmodEq (B + 5) hM0 (a := 1) isCoprime_one_left
    obtain ⟨hmodd, hle, hLuc, hFrob⟩ := frobenius_case L hL hQ hP m hm (by omega) hmod
    have h := hB ⟨m, Or.inl ⟨hm, hmodd⟩, rfl, hLuc, hFrob⟩
    omega
  · apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨m, hmB, hm, hmod⟩ :=
      Nat.forall_exists_prime_gt_and_zmodEq (B + 5) hM0 (a := -1) isCoprime_one_left.neg_left
    obtain ⟨hmodd, hle, hLuc, hFrob⟩ := not_frobenius_case L hL hQ hP m hm (by omega) hmod
    have h := hB ⟨m, Or.inl ⟨hm, hmodd⟩, rfl, hLuc, hFrob⟩
    omega

end

end MetaMathlibExt
