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
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsSuperPseudoprimeOfLucasRankOfAppearanceEq

import MathlibExt.NumberTheory.RidoutPadicRoth
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Compositeness criteria for Lucas terms at prime indices

`MetaMathlibExt.natAbs_lucasU_prime_composite_criteria` factors odd terms for square
second parameters and tests divisibility by primes of the form `2p ± 1`. For negative
discriminants the companion identity gives a rational approximation to a square root
with a denominator supported on the prime divisors of the second parameter.

## References

Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*, INTEGERS 25
(2025), Article A107, Theorem 5.1 (i)–(iii).
-/

namespace MetaMathlibExt

open Filter
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

-- The primes in the denominator of the approximants are fixed as the index varies.
private def denominatorPrimes (q : ℕ) : Finset Nat.Primes :=
  q.primeFactors.attach.image fun p => ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩

private theorem mem_denominatorPrimes (b : ℕ) (p : Nat.Primes) :
    p ∈ denominatorPrimes b ↔ p.val ∈ b.primeFactors := by
  constructor
  · intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact i.property
  · intro hp
    exact Finset.mem_image.mpr ⟨⟨p.val, hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private theorem denominator_product (a b : ℕ) (hb : 0 < b) (hc : a.Coprime b) :
    ∏ p ∈ denominatorPrimes b, padicNorm p.val (a : ℚ) * padicNorm p.val (b : ℚ) =
      (b : ℚ)⁻¹ := by
  have hv := mem_denominatorPrimes b
  calc
    _ = ∏ p ∈ b.primeFactors, ((p ^ b.factorization p : ℕ) : ℚ)⁻¹ := by
      refine Finset.prod_bij (fun p _ => p.val) (fun p hp => (hv p).mp hp)
        (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro p hp
        exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, (hv _).mpr hp, rfl⟩
      · intro p hp
        have hnd : ¬ p.val ∣ a := fun h =>
          (Nat.Prime.not_coprime_iff_dvd.mpr
            ⟨_, p.property, h, Nat.dvd_of_mem_primeFactors ((hv p).mp hp)⟩) hc
        let hp' : Fact p.val.Prime := ⟨p.property⟩
        rw [(padicNorm.nat_eq_one_iff a).mpr hnd, one_mul,
          padicNorm.eq_zpow_of_ne_zero (by positivity), padicValRat.of_nat, zpow_neg,
          Nat.factorization_def b p.property]
        norm_cast
    _ = _ := by
      rw [Finset.prod_inv_distrib, ← Nat.cast_prod,
        ← Nat.prod_primeFactors_pow_factorization hb.ne']

-- Squaring the height bound with exponent 5/2 removes all fractional powers.
private theorem small_gap_approximation (A a b e : ℕ) (hA : 1 ≤ A) (hb : 0 < b)
    (he : A * b ^ 2 = a ^ 2 + e) (hsmall : e ^ 2 * A ^ 5 < b) :
    (b : ℝ)⁻¹ * |√(A : ℝ) - (a : ℝ) / b| <
      (((max a b : ℕ) : ℝ) ^ (2 + (1 / 2 : ℝ)))⁻¹ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hroot := Real.one_le_sqrt.mpr hA'
  have hgap : (√(A : ℝ) * b) ^ 2 = (a : ℝ) ^ 2 + e := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact_mod_cast he
  have ha : (a : ℝ) ≤ √(A : ℝ) * b := by
    nlinarith [show (0 : ℝ) ≤ e by positivity, show 0 ≤ √(A : ℝ) * b by positivity]
  have hbound : ((max a b : ℕ) : ℝ) ≤ A * (b : ℝ) := by
    rw [Nat.cast_max]
    exact max_le (ha.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ A by positivity)]) hb'.le))
      (le_mul_of_one_le_left hb'.le hA')
  have hdist : (b : ℝ)⁻¹ * |√(A : ℝ) - (a : ℝ) / b| ≤ e / (b : ℝ) ^ 3 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hb').mpr ha))]
    have hmul := mul_le_mul_of_nonneg_left
      (show (b : ℝ) ≤ √(A : ℝ) * b + a from
        (le_mul_of_one_le_left hb'.le hroot).trans (le_add_of_nonneg_right (by positivity)))
      (sub_nonneg.mpr ha)
    field_simp
    nlinarith only [hmul, hgap]
  refine hdist.trans_lt ?_
  have hmax : 0 < ((max a b : ℕ) : ℝ) := by positivity
  rw [← one_div (_ ^ (2 + (1 / 2 : ℝ))), lt_div_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, div_pow, ← Real.rpow_mul_natCast hmax.le,
    show (2 + (1 / 2 : ℝ)) * ↑(2 : ℕ) = ↑(5 : ℕ) by norm_num, Real.rpow_natCast]
  have hh : (e : ℝ) ^ 2 * (A : ℝ) ^ 5 < b := by exact_mod_cast hsmall
  calc
    _ ≤ ((e : ℝ) ^ 2 / ((b : ℝ) ^ 3) ^ 2) * ((A : ℝ) * b) ^ 5 := by gcongr
    _ < _ := by
      field_simp
      nlinarith only [hh]

private theorem gap_bound (q A : ℕ) (hq : 1 < q) (hA : 1 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ a e : ℕ, a.Coprime (q ^ k) →
      A * (q ^ k) ^ 2 = a ^ 2 + e → q ^ k ≤ e ^ 2 * A ^ 5 := by
  by_cases hs : IsSquare A
  · obtain ⟨t, ht⟩ := hs
    filter_upwards [eventually_ge_atTop 1] with k hk a e hc he
    have hb : 1 < q ^ k := one_lt_pow₀ hq (by omega)
    have heq : (t * q ^ k) ^ 2 = a ^ 2 + e := by rw [← he, ht]; ring
    have hlt : a < t * q ^ k := by
      have hne : a ≠ t * q ^ k := by
        intro h
        exact hb.ne' (hc.symm.eq_one_of_dvd (by rw [h]; exact dvd_mul_left _ _))
      apply lt_of_le_of_ne _ hne
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [heq]
      exact Nat.le_add_right _ _
    have h₁ : q ^ k ≤ t * q ^ k := le_mul_of_one_le_left (by omega) (by nlinarith)
    have h₂ : t * q ^ k ≤ e := by nlinarith
    exact h₁.trans (h₂.trans ((show e ≤ e ^ 2 by nlinarith).trans
      (Nat.le_mul_of_pos_right _ (by positivity))))
  have halg : IsAlgebraic ℚ (√(A : ℝ)) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by positivity)]
    exact isAlgebraic_natCast A
  have hf := ridout_padic_roth _ halg (irrational_sqrt_natCast_iff.mpr hs)
    (1 / 2) (by norm_num) (denominatorPrimes q)
  obtain ⟨N, hN⟩ := (hf.image Rat.den).bddAbove
  filter_upwards [eventually_ge_atTop (N + 1)] with k hk a e hc he
  by_contra! hsmall
  let b := q ^ k
  have hb : 0 < b := pow_pos (by omega : 0 < q) _
  have hcop : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs := by simpa using hc
  let r : ℚ := (a : ℤ) / ((b : ℤ) : ℚ)
  have hd : r.den = b := by
    exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime (by positivity) hcop)
  have hn : r.num = (a : ℤ) := Rat.num_div_eq_of_coprime (by positivity) hcop
  have hS : denominatorPrimes q = denominatorPrimes b := by
    ext p
    rw [mem_denominatorPrimes, mem_denominatorPrimes, show b = q ^ k from rfl,
      Nat.primeFactors_pow q (show k ≠ 0 by omega)]
  have hle : b ≤ N := by
    apply hN
    refine ⟨r, ?_, hd⟩
    simp only [Set.mem_ofPred_eq, hn, hd, Int.natAbs_natCast, Int.cast_natCast, hS,
      denominator_product a b hb hc, Rat.cast_inv, Rat.cast_natCast]
    simpa [r] using small_gap_approximation A a b e hA hb he hsmall
  exact (Nat.lt_pow_self hq (n := k)).not_ge (hle.trans (by omega))

-- The vanishing of either of the next two terms would give a root of unity.
private theorem parameter_restrictions (L : LucasSequenceParams)
    (hL : IsNondegenerateLucasPair L.p L.q) : L.p ≠ 0 ∧ L.p ^ 2 ≠ L.q := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((L.p : ℂ) ^ 2 - 4 * L.q) (by decide : 0 < 2)
  let x := ((L.p : ℂ) + w) / 2
  let y := ((L.p : ℂ) - w) / 2
  have hs : x + y = L.p := by unfold x y; ring
  have hm : x * y = L.q := by
    unfold x y
    linear_combination -hw / 4
  have hy : y ≠ 0 := right_ne_zero_of_mul (by rw [hm]; exact_mod_cast L.q_ne_zero)
  have hn (n : ℕ) (hn : 0 < n) (he : x ^ n = y ^ n) : False := by
    apply hL.2 x y hs hm
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, by rw [div_pow, he, div_self (pow_ne_zero _ hy)]⟩
  constructor
  · intro h
    apply hn 2 (by decide)
    rw [h, Int.cast_zero] at hs
    linear_combination (x - y) * hs
  · intro h
    apply hn 3 (by decide)
    have hsq : (x + y) ^ 2 = x * y := by rw [hs, hm, ← Int.cast_pow, h]
    linear_combination (x - y) * hsq

private theorem fourth_power_bound (q M : ℕ) (hq : 1 < q) :
    ∀ᶠ k : ℕ in atTop, k ^ 4 * M < q ^ k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (show (1 : ℝ) < q by exact_mod_cast hq)).mul_const (M : ℝ)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hk
  change (k : ℝ) ^ 4 / q ^ k * M < 1 at hk
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at hk
  exact_mod_cast hk

private theorem companion_coprime (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (k : ℕ) : (lucasV L (2 * k + 1)).natAbs.Coprime (L.q.natAbs ^ k) := by
  have h := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hc (n : ℕ) : IsCoprime (lucasV L (n + 1)) L.q := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Nat.add_assoc, lucasV_add_two]
      exact IsCoprime.sub_mul_left_left_iff.mpr (h.mul_left ih)
  exact (Int.isCoprime_iff_nat_coprime.mp (hc (2 * k))).pow_right _

-- At an odd index the companion identity has a fixed coefficient times a square.
private theorem large_odd_terms (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hq : 1 < L.q) (hD : L.p ^ 2 - 4 * L.q < 0) :
    ∀ᶠ k : ℕ in atTop, 2 * (2 * k + 1) + 1 < (lucasU L (2 * k + 1)).natAbs := by
  let q := L.q.natAbs
  let d := (4 * L.q - L.p ^ 2).natAbs
  have hq' : 1 < q := by unfold q; omega
  filter_upwards [gap_bound q (4 * q) hq' (by omega),
    fourth_power_bound q (7 ^ 4 * d ^ 2 * (4 * q) ^ 5) hq', eventually_ge_atTop 1]
      with k hgap hpow hk
  let n := 2 * k + 1
  let u := (lucasU L n).natAbs
  have he : 4 * q * (q ^ k) ^ 2 = (lucasV L n).natAbs ^ 2 + d * u ^ 2 := by
    apply Int.ofNat_inj.mp
    unfold q u d
    push_cast
    rw [sq_abs, sq_abs,
      abs_of_pos (show 0 < L.q by omega), abs_of_pos (show 0 < 4 * L.q - L.p ^ 2 by omega),
      lucasV_sq_eq]
    unfold n
    rw [pow_succ L.q (2 * k), mul_comm 2 k, pow_mul]
    ring
  have hle := hgap _ _ (companion_coprime L hcop k) he
  by_contra! hsmall
  have hu : u ≤ 7 * k := by unfold u n; omega
  apply hpow.not_ge
  calc
    _ ≤ (d * u ^ 2) ^ 2 * (4 * q) ^ 5 := hle
    _ ≤ (d * (7 * k) ^ 2) ^ 2 * (4 * q) ^ 5 := by gcongr
    _ = _ := by ring

private theorem negative_growth (L : LucasSequenceParams)
    (hcop : Int.gcd L.p L.q = 1) (hp : L.p ≠ 0) (hsq : L.p ^ 2 ≠ L.q)
    (hD : L.p ^ 2 - 4 * L.q < 0) :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime → C ≤ p → 2 * p + 1 < (lucasU L p).natAbs := by
  have hq : 1 < L.q := by
    by_contra! h
    have he : L.q = 1 := by nlinarith [sq_nonneg L.p]
    have hl : -2 < L.p := by nlinarith
    have hu : L.p < 2 := by nlinarith
    rcases (show L.p = -1 ∨ L.p = 1 by omega) with h' | h' <;>
      exact hsq (by rw [h', he]; norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (large_odd_terms L hcop hq hD)
  refine ⟨2 * K + 3, ?_⟩
  intro p hprime hp'
  obtain ⟨k, rfl⟩ := hprime.odd_of_ne_two (by omega)
  exact hK k (by omega)

private theorem half_index_dvd (L : LucasSequenceParams) (p r : ℕ)
    (hr : r.Prime) (h2 : 2 < r) (hq : jacobiSym L.q r = 1)
    (hd : jacobiSym (L.p ^ 2 - 4 * L.q) r ≠ 0)
    (hi : (r : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) r = 2 * p) :
    r ∣ (lucasU L p).natAbs := by
  have hn (a : ℤ) (h : jacobiSym a r ≠ 0) : ¬ r ∣ a.natAbs := by
    apply hr.coprime_iff_not_dvd.mp
    have hg : Int.gcd a r = 1 := by
      by_contra hne
      exact h (jacobiSym.eq_zero_iff.mpr ⟨hr.ne_zero, hne⟩)
    simpa using (Int.isCoprime_iff_nat_coprime.mp
      (Int.isCoprime_iff_gcd_eq_one.mpr hg)).symm
  have hnot : ¬ (r : ℤ) ∣ 2 * L.q * (L.p ^ 2 - 4 * L.q) := by
    intro h
    have h' := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul] at h'
    have hm := (hr.dvd_mul.mp h').resolve_right (hn _ hd)
    have ht : r ∣ 2 := (hr.dvd_mul.mp hm).resolve_right (hn _ (by omega))
    exact h2.not_ge (Nat.le_of_dvd (by decide) ht)
  have h := ((lucasRankOfAppearance_properties L).2.2.2.1 r hr hnot).mpr hq
  rw [hi, show (2 * (p : ℤ)).toNat / 2 = p by omega] at h
  simpa using Int.natAbs_dvd_natAbs.mpr h

-- Normalizing the first parameter leaves all absolute values unchanged.
private theorem normalize_params (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) :
    ∃ M : LucasSequenceParams, M.p = |L.p| ∧ M.q = L.q ∧ 0 < M.p ∧
      0 < M.p ^ 2 - 4 * M.q ∧ ∀ n, (lucasU L n).natAbs = (lucasU M n).natAbs := by
  rcases lt_or_gt_of_ne hp with h | h
  · refine ⟨⟨-L.p, L.q, L.q_ne_zero⟩, (abs_of_neg h).symm, rfl, neg_pos.mpr h, ?_, ?_⟩
    · change 0 < (-L.p) ^ 2 - 4 * L.q
      rwa [neg_sq]
    · intro n
      rw [(lucasU_lucasV_neg_p L n).1]
      simp [Int.natAbs_mul]
  · exact ⟨L, (abs_of_pos h).symm, rfl, h, hD, fun _ => rfl⟩

private theorem positive_step (L : LucasSequenceParams) (hp : 0 < L.p)
    (hq : 0 < L.q) (hD : 0 < L.p ^ 2 - 4 * L.q) (n : ℕ) (hn : 1 ≤ n) :
    3 ≤ L.p ∧ (L.p + 1) * lucasU L n < 2 * lucasU L (n + 1) := by
  obtain ⟨hu, hv⟩ := (lucas_abs_strictMono_of_discr_pos L hp.ne' hD).2.2.1 hp
  have hsq : lucasU L n ^ 2 < lucasV L n ^ 2 := by
    rw [lucasV_sq_eq]
    have h : 1 ≤ L.p ^ 2 - 4 * L.q := by omega
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (lucasU L n)), pow_pos hq n]
  have hlt : lucasU L n < lucasV L n := by nlinarith [hu n hn, hv n]
  rw [lucasV_eq_two_mul_lucasU_add_one_sub] at hlt
  exact ⟨by nlinarith, by linarith⟩

private theorem odd_prime_term (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬ (2 : ℤ) ∣ lucasU L p := by
  have h2 : ¬ 2 ∣ Int.gcd L.p L.q := by rw [hcop]; decide
  obtain ⟨_, he, ho, hb⟩ := lucasU_mod_two L h2
  rcases Int.even_or_odd L.p with hP | hP <;> rcases Int.even_or_odd L.q with hQ | hQ
  · exact (h2 (Int.dvd_gcd (even_iff_two_dvd.mp hP) (even_iff_two_dvd.mp hQ))).elim
  · intro h
    have := (Nat.dvd_prime hp).mp ((ho hP hQ).1 p |>.mp h)
    omega
  · exact he hP hQ p hp.pos
  · intro h
    have := (Nat.dvd_prime hp).mp ((hb hP hQ p).mp h)
    omega

private theorem odd_factorization (L : LucasSequenceParams) (c : ℤ) (hc : L.q = c ^ 2)
    (k : ℕ) : lucasU L (2 * k + 1) =
      (lucasU L (k + 1) - c * lucasU L k) * (lucasU L (k + 1) + c * lucasU L k) := by
  have h := two_mul_lucasU_add L k (k + 1)
  rw [show k + (k + 1) = 2 * k + 1 by omega, lucasV_eq_two_mul_lucasU_add_one_sub,
    lucasV_eq_two_mul_lucasU_add_one_sub, lucasU_add_two L k, hc] at h
  linarith only [h]

-- A common prime would divide both the full term and twice the middle term.
private theorem factors_separate (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (k : ℕ) (hp : (2 * k + 1).Prime) (h5 : 5 ≤ 2 * k + 1)
    (a b : ℤ) (he : lucasU L (2 * k + 1) = a * b)
    (hs : a + b = 2 * lucasU L (k + 1)) :
    a.natAbs.Coprime b.natAbs := by
  by_contra h
  obtain ⟨r, hr, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have ha' : (r : ℤ) ∣ a := Int.natCast_dvd.mpr ha
  have hb' : (r : ℤ) ∣ b := Int.natCast_dvd.mpr hb
  have hfull : (r : ℤ) ∣ lucasU L (2 * k + 1) := he ▸ dvd_mul_of_dvd_left ha' b
  have htwo : ¬ (r : ℤ) ∣ 2 := by
    intro h2
    have h2' : r ∣ 2 := Int.natCast_dvd.mp h2
    have hr2 := ((Nat.dvd_prime Nat.prime_two).mp h2').resolve_left hr.ne_one
    subst r
    exact odd_prime_term L hcop hp h5 hfull
  have hr' : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hr)
  have hmid : (r : ℤ) ∣ lucasU L (k + 1) :=
    (hr'.dvd_mul.mp (hs ▸ dvd_add ha' hb')).resolve_left htwo
  have hg : Nat.gcd (2 * k + 1) (k + 1) = 1 := by
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left _ (k + 1)) with h1 | h1
    · exact h1
    · have := Nat.le_of_dvd (by omega : 0 < k + 1) (Nat.gcd_dvd_right (2 * k + 1) (k + 1))
      omega
  have hU := (lucasRankOfAppearance_properties L).2.2.2.2.2.2.1 hcop
    (2 * k + 1) (k + 1) hp.pos (by omega)
  rw [hg, lucasU_one, abs_one] at hU
  have hd := Int.dvd_gcd (c := r) hfull hmid
  exact hr.not_dvd_one (by rwa [show Int.gcd (lucasU L (2 * k + 1))
    (lucasU L (k + 1)) = 1 by omega] at hd)

private theorem product_criteria (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : a.Coprime b) :
    1 < a * b ∧ ¬ (a * b).Prime ∧ 2 ≤ (a * b).primeFactors.card := by
  have h : 1 < a * b := ha.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨h, Nat.not_prime_mul ha.ne' hb.ne', Finset.one_lt_card.mpr ?_⟩
  obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd ha.ne'
  obtain ⟨s, hs, hsb⟩ := Nat.exists_prime_and_dvd hb.ne'
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_of_dvd_left hra _, by omega⟩,
    s, Nat.mem_primeFactors.mpr ⟨hs, dvd_mul_of_dvd_right hsb _, by omega⟩, ?_⟩
  rintro rfl
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, hra, hsb⟩) hc

private theorem lower_estimate (L : LucasSequenceParams) (hp : 0 < L.p)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (k : ℕ) (hk : 2 ≤ k) :
    L.p + k - 2 ≤ lucasU L k := by
  obtain ⟨hmono, _, hpos, _⟩ := lucas_abs_strictMono_of_discr_pos L hp.ne' hD
  have hu := (hpos hp).1
  induction k, hk using Nat.le_induction with
  | base => rw [lucasU_two]; norm_num
  | succ j hj ih =>
    have h := hmono j hj
    rw [abs_of_pos (hu j (by omega)), abs_of_pos (hu (j + 1) (by omega))] at h
    omega

private theorem square_criteria (L : LucasSequenceParams) (hp : 0 < L.p)
    (hcop : Int.gcd L.p L.q = 1) (hD : 0 < L.p ^ 2 - 4 * L.q)
    (c : ℤ) (hc : L.q = c ^ 2) (p : ℕ) (hprime : p.Prime) (h5 : 5 ≤ p) :
    1 < (lucasU L p).natAbs ∧ ¬ (lucasU L p).natAbs.Prime ∧
      2 ≤ (lucasU L p).natAbs.primeFactors.card := by
  obtain ⟨k, rfl⟩ := hprime.odd_of_ne_two (by omega)
  have hq : 0 < L.q := lt_of_le_of_ne (hc ▸ sq_nonneg c) L.q_ne_zero.symm
  have hk : 2 ≤ k := by omega
  have hu := (lucas_abs_strictMono_of_discr_pos L hp.ne' hD).2.2.1 hp |>.1
  obtain ⟨hp3, hstep⟩ := positive_step L hp hq hD k (by omega)
  have huk : 3 ≤ lucasU L k := by have := lower_estimate L hp hD k hk; omega
  have hminus : 1 < lucasU L (k + 1) - c * lucasU L k := by
    have h : 2 * c < L.p := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * c + 1 ≤ L.p by omega) (hu k (by omega)).le]
  have hplus : 1 < lucasU L (k + 1) + c * lucasU L k := by
    have h : -(2 * c) < L.p := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show -(2 * c) + 1 ≤ L.p by omega) (hu k (by omega)).le]
  have hf := odd_factorization L c hc k
  have hsep := factors_separate L hcop k hprime h5 _ _ hf (by ring)
  rw [hf, Int.natAbs_mul]
  exact product_criteria _ _ (by omega) (by omega) hsep

private theorem growth_from_five (L : LucasSequenceParams) (hp : 0 < L.p)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (m n : ℕ) (hm : 5 ≤ m) (hn : m ≤ n) :
    lucasU L m + 3 * ((n : ℤ) - m) ≤ lucasU L n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hstep : lucasU L j + 3 ≤ lucasU L (j + 1) := by
      rcases lt_or_gt_of_ne L.q_ne_zero with hq | hq
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        have h₀ : 3 ≤ lucasU L i := by
          have := lower_estimate L hp hD i (by omega)
          omega
        have h₁ : 0 ≤ lucasU L (i + 1) := by
          have := lower_estimate L hp hD (i + 1) (by omega)
          omega
        change lucasU L (i + 1) + 3 ≤ lucasU L (i + 2)
        rw [lucasU_add_two]
        nlinarith
      · obtain ⟨hp3, h⟩ := positive_step L hp hq hD j (by omega)
        have hj' : 3 ≤ lucasU L j := by
          have := lower_estimate L hp hD j (by omega)
          omega
        nlinarith
    omega

private theorem small_fifth (L : LucasSequenceParams) (hp : 0 < L.p)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (h : lucasU L 5 ≤ 11) :
    L.p = 1 ∧ (L.q = -1 ∨ L.q = -2) := by
  have he : lucasU L 5 = L.p ^ 2 * (L.p ^ 2 - 3 * L.q) + L.q ^ 2 := by
    simp only [lucasU]
    ring
  rw [he] at h
  rcases lt_trichotomy L.p 2 with hl | heq | hu
  · have h1 : L.p = 1 := by omega
    rw [h1] at hD h
    refine ⟨h1, ?_⟩
    by_contra hq
    have hne := L.q_ne_zero
    have : L.q ≤ -3 := by omega
    nlinarith
  · rw [heq] at hD h
    have : L.q ≤ 0 := by omega
    nlinarith [sq_nonneg L.q]
  · have h₁ : 9 ≤ L.p ^ 2 := by nlinarith
    have h₂ : 2 ≤ L.p ^ 2 - 3 * L.q := by omega
    nlinarith [sq_nonneg L.q, mul_le_mul_of_nonneg_left h₂ (sq_nonneg L.p)]

-- The only odd terms in the interval [2p - 1, 2p + 1] come from two small indices.
private theorem near_linear (L : LucasSequenceParams) (hp : 0 < L.p)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (p : ℕ) (h5 : 5 ≤ p) (ho : Odd p)
    (hlo : 2 * (p : ℤ) - 1 ≤ lucasU L p) (hhi : lucasU L p ≤ 2 * (p : ℤ) + 1) :
    L.p = 1 ∧ ((p = 5 ∧ L.q = -2 ∧ lucasU L p = 11) ∨
      (p = 7 ∧ L.q = -1 ∧ lucasU L p = 13)) := by
  have h := growth_from_five L hp hD 5 p le_rfl h5
  obtain ⟨hP, hQ⟩ := small_fifth L hp hD (by omega)
  refine ⟨hP, ?_⟩
  rcases hQ with hQ | hQ
  · have h8 : lucasU L 8 = 21 := by norm_num [lucasU, hP, hQ]
    have hlt : p < 8 := by
      by_contra! he
      have := growth_from_five L hp hD 8 p (by decide) he
      omega
    have h7 : p = 7 := by
      have hne : p ≠ 5 := by
        rintro rfl
        norm_num [lucasU, hP, hQ] at hlo
      obtain ⟨k, hk⟩ := ho
      omega
    exact .inr ⟨h7, hQ, by norm_num [h7, lucasU, hP, hQ]⟩
  · have he : lucasU L 5 = 11 := by norm_num [lucasU, hP, hQ]
    have h5' : p = 5 := by omega
    exact .inl ⟨h5', hQ, by rwa [h5']⟩

private theorem small_multiple (L : LucasSequenceParams) (hp : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (p r : ℕ) (h5 : 5 ≤ p) (ho : Odd p)
    (hr₁ : 2 * p - 1 ≤ r) (hr₂ : r ≤ 2 * p + 1)
    (hd : r ∣ (lucasU L p).natAbs) (hle : (lucasU L p).natAbs ≤ r) :
    |L.p| = 1 ∧ ((p = 5 ∧ L.q = -2 ∧ r = 11) ∨ (p = 7 ∧ L.q = -1 ∧ r = 13)) := by
  obtain ⟨M, hP, hQ, hpos, hD', hu⟩ := normalize_params L hp hD
  have h := (lucas_abs_strictMono_of_discr_pos M hpos.ne' hD').2.2.1 hpos |>.1 p (by omega)
  have he : ((lucasU L p).natAbs : ℤ) = lucasU M p := by
    rw [hu, Int.natCast_natAbs, abs_of_pos h]
  have := Nat.le_of_dvd (by omega : 0 < (lucasU L p).natAbs) hd
  have hnear := near_linear M hpos hD' p h5 ho (by omega) (by omega)
  omega

@[expose] public section

/-- **Compositeness criteria for $|U_p|$.** Let $P$ and $Q$ be coprime integers such that the
Lucas pair $(P, Q)$ is nondegenerate, let $U_n$ be the Lucas sequence $U(P, Q)$, let
$D = P^2 - 4Q$, and write $\left(\frac{a}{b}\right)$ for the Jacobi symbol. Call a prime $p$
admissible if $p \ge 5$ and $\gcd(p, PQD) = 1$. Then the following hold.

First, if $Q$ is the square of an integer and $D > 0$, then for every admissible prime $p$, $|U_p|$
is greater than $1$, is not prime, and has at least two distinct prime factors.

Second, let $p$ be an admissible prime such that $2p + 1$ is prime and
$\left(\frac{D}{2p+1}\right) = \left(\frac{Q}{2p+1}\right) = 1$. Then $2p + 1 \mid |U_p|$ if
$|U_p| > 2p + 1$; and if $D > 0$, then $|U_p| > 2p + 1$ unless $p = 5$, $|P| = 1$ and $Q = -2$.

Third, if $D < 0$, there is a constant $C$ such that $|U_p| > 2p + 1$ for every prime $p \ge C$.

Fourth, let $p$ be an admissible prime such that $2p - 1$ is prime,
$\left(\frac{D}{2p-1}\right) = -1$ and $\left(\frac{Q}{2p-1}\right) = 1$. Then $2p - 1 \mid |U_p|$
if $|U_p| > 2p - 1$; and if $D > 0$, then $|U_p| > 2p - 1$ unless $p = 7$, $|P| = 1$ and $Q = -1$.

The source states the bound for $D < 0$ in both parts (ii) and (iii) of Theorem 5.1, as printed
with $2p + 1$ in each; the third claim above is that bound.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 5.1 (i)–(iii) (`integers-2025-A107-thm-5-1`). -/
public theorem natAbs_lucasU_prime_composite_criteria
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1) :
    (∀ p : ℕ, p.Prime → 5 ≤ p → Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 →
      (∃ c : ℤ, L.q = c ^ 2) → 0 < L.p ^ 2 - 4 * L.q →
        1 < (lucasU L p).natAbs ∧ ¬ (lucasU L p).natAbs.Prime ∧
          2 ≤ (lucasU L p).natAbs.primeFactors.card) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 →
      (2 * p + 1).Prime → jacobiSym (L.p ^ 2 - 4 * L.q) (2 * p + 1) = 1 →
        jacobiSym L.q (2 * p + 1) = 1 →
          (2 * p + 1 < (lucasU L p).natAbs → 2 * p + 1 ∣ (lucasU L p).natAbs) ∧
          (0 < L.p ^ 2 - 4 * L.q → ¬ (p = 5 ∧ |L.p| = 1 ∧ L.q = -2) →
            2 * p + 1 < (lucasU L p).natAbs)) ∧
    (L.p ^ 2 - 4 * L.q < 0 → ∃ C : ℕ, ∀ p : ℕ, p.Prime → C ≤ p →
      2 * p + 1 < (lucasU L p).natAbs) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → Int.gcd p (L.p * L.q * (L.p ^ 2 - 4 * L.q)) = 1 →
      (2 * p - 1).Prime → jacobiSym (L.p ^ 2 - 4 * L.q) (2 * p - 1) = -1 →
        jacobiSym L.q (2 * p - 1) = 1 →
          (2 * p - 1 < (lucasU L p).natAbs → 2 * p - 1 ∣ (lucasU L p).natAbs) ∧
          (0 < L.p ^ 2 - 4 * L.q → ¬ (p = 7 ∧ |L.p| = 1 ∧ L.q = -1) →
            2 * p - 1 < (lucasU L p).natAbs))
    := by
  obtain ⟨hp, hsq⟩ := parameter_restrictions L hL
  refine ⟨?_, ?_, negative_growth L hcop hp hsq, ?_⟩
  · intro p hprime h5 _ hs hD
    obtain ⟨c, hc⟩ := hs
    obtain ⟨M, hP, hQ, hpos, hd, hu⟩ := normalize_params L hp hD
    have hg : Int.gcd M.p M.q = 1 := by
      rw [hP, hQ, ← Int.natCast_natAbs]
      simpa only [Int.gcd, Int.natAbs_natCast] using hcop
    rw [hu]
    exact square_criteria M hpos hg hd c (hQ.trans hc) p hprime h5
  · intro p hprime h5 _ hr hd hq
    have hdiv := half_index_dvd L p (2 * p + 1) hr (by omega) hq (by omega) (by omega)
    refine ⟨fun _ => hdiv, ?_⟩
    intro hD hne
    by_contra! hle
    have := small_multiple L hp hD p (2 * p + 1) h5 (hprime.odd_of_ne_two (by omega))
      (by omega) (by omega) hdiv hle
    omega
  · intro p hprime h5 _ hr hd hq
    have hdiv := half_index_dvd L p (2 * p - 1) hr (by omega) hq (by omega) (by omega)
    refine ⟨fun _ => hdiv, ?_⟩
    intro hD hne
    by_contra! hle
    have := small_multiple L hp hD p (2 * p - 1) h5 (hprime.odd_of_ne_two (by omega))
      (by omega) (by omega) hdiv hle
    omega

end

end MetaMathlibExt
