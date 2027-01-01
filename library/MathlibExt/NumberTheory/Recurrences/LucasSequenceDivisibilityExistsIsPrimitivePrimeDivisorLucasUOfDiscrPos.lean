/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
import MathlibExt.NumberTheory.BangZsigmondy
import MathlibExt.NumberTheory.Recurrences.FibonacciPrimitiveDivisor
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasOddMultipleDivisibility
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasPseudoprimeNatAbsLucasUTwoMulDiv
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilitySubsequence
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo
import MathlibExt.NumberTheory.Recurrences.LucasSequenceNegation
import MathlibExt.NumberTheory.Recurrences.LucasUniformTwo
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Primitive prime divisors of real Lucas sequences

For coprime, nondegenerate Lucas parameters with positive discriminant, each positive index
other than `1`, `2`, `6`, and `12` introduces a new prime divisor.

## References

* [L. Somer and M. Křížek, *On Lucas and Frobenius Pseudoprimes*
  (Theorem 4.1)][somer2025lucasfrobenius]
-/

namespace MetaMathlibExt

private theorem primitive_prime_index (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hcop : Int.gcd L.p L.q = 1) (hD : 0 < L.p ^ 2 - 4 * L.q) {n : ℕ}
    (hn : n.Prime) (hn3 : 3 ≤ n) :
    ∃ p : ℕ, IntegerSequence.IsPrimitivePrimeDivisor (lucasU L) n p := by
  have hu : (lucasU L n).natAbs ≠ 1 := by
    intro h
    apply not_lucasU_dvd_lucasU_of_lt L hP hD n hn3 1 (by decide) (by omega)
    rw [lucasU_one, ← Int.natAbs_dvd_natAbs, h]
    decide
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hu
  refine ⟨p, hp, hn.pos, hp.two_le, Int.natCast_dvd.mpr hpn, ?_⟩
  intro s hs hsn hps
  have hc : Nat.Coprime n s := hn.coprime_iff_not_dvd.mpr fun hd =>
    (Nat.not_le_of_lt hsn) (Nat.le_of_dvd hs hd)
  have hg := (lucasRankOfAppearance_properties L).2.2.2.2.2.2.1 hcop n s hn.pos hs
  rw [hc, lucasU_one, abs_one] at hg
  have hd : p ∣ Int.gcd (lucasU L n) (lucasU L s) :=
    Nat.dvd_gcd hpn (Int.natCast_dvd.mp hps)
  have hg' : Int.gcd (lucasU L n) (lucasU L s) = 1 := by exact_mod_cast hg
  exact hp.not_dvd_one (hg' ▸ hd)

private abbrev absTerm (L : LucasSequenceParams) (n : ℕ) := (lucasU L n).natAbs

private theorem absTerm_ne_zero (L : LucasSequenceParams) (hP : L.p ≠ 0)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (n : ℕ) (hn : 0 < n) : absTerm L n ≠ 0 := by
  rcases n with _ | _ | n
  · omega
  · simp [absTerm, lucasU]
  · cases n with
    | zero => simpa [absTerm, lucasU_two] using hP
    | succ n =>
      have hlt := (lucas_abs_strictMono_of_discr_pos L hP hD).1 (n + 2) (by omega)
      rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hlt
      exact (Nat.zero_lt_of_lt (Int.ofNat_lt.mp hlt)).ne'

private theorem rank_pow_iff (L : LucasSequenceParams) {p : ℕ} (hp : p.Prime)
    (hq : ¬ (p : ℤ) ∣ L.q) (j n : ℕ) (hn : 0 < n) :
    lucasRankOfAppearance L (p ^ j) ∣ n ↔ p ^ j ∣ absTerm L n := by
  have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hq
  have h := (lucasRankOfAppearance_properties L).1 (p ^ j) n (pow_pos hp.pos _) hn
    (by simpa only [Nat.cast_pow] using Int.isCoprime_iff_gcd_eq_one.mp (hc.pow_left (m := j)))
  exact h.symm.trans Int.natCast_dvd

-- The exponent contributed by prime powers making their first appearance at d.
private noncomputable def layers (L : LucasSequenceParams) (N p d : ℕ) : ℕ :=
  ((Finset.Icc 1 ((absTerm L N).factorization p)).filter
    (fun j => lucasRankOfAppearance L (p ^ j) = d)).card

-- In the factor at d, count p once for each power of p whose rank is d.
private noncomputable def atom (L : LucasSequenceParams) (N d : ℕ) : ℕ :=
  ∏ p ∈ (absTerm L N).primeFactors, p ^ layers L N p d

private theorem layer_sum (L : LucasSequenceParams) {N p d : ℕ} (hp : p.Prime)
    (hq : ¬ (p : ℤ) ∣ L.q) (hd : 0 < d) (hdN : d ∣ N)
    (huN : absTerm L N ≠ 0) (hud : absTerm L d ≠ 0) :
    ∑ e ∈ d.divisors, layers L N p e = (absTerm L d).factorization p := by
  have hdvd := Int.natAbs_dvd_natAbs.mpr (lucasU_dvd_and_lucasV_dvd_of_dvd L d N hdN).1
  have hle := (Nat.factorization_le_iff_dvd hud huN).mpr hdvd p
  unfold layers
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have he : ((Finset.Icc 1 ((absTerm L N).factorization p)).filter
      (fun j => lucasRankOfAppearance L (p ^ j) ∈ d.divisors)) =
      Finset.Icc 1 ((absTerm L d).factorization p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, hd.ne', ne_eq,
      not_false_eq_true, and_true, rank_pow_iff L hp hq j d hd, hp.pow_dvd_iff_le_factorization hud]
    omega
  rw [he, Nat.card_Icc]
  omega

-- Group all prime-power layers of the term at d by their first index.
private theorem atom_product (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (hdN : d ∣ N) (huN : absTerm L N ≠ 0)
    (hud : absTerm L d ≠ 0) : ∏ e ∈ d.divisors, atom L N e = absTerm L d := by
  have hdvd := Int.natAbs_dvd_natAbs.mpr (lucasU_dvd_and_lucasV_dvd_of_dvd L d N hdN).1
  unfold atom
  rw [Finset.prod_comm]
  calc
    _ = ∏ p ∈ (absTerm L N).primeFactors, p ^ (absTerm L d).factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hpp, hpN, _⟩ := Nat.mem_primeFactors.mp hp
      have hq : ¬ (p : ℤ) ∣ L.q := fun h =>
        (lucasRankOfAppearance_properties L).2.2.2.2.2.2.2.2.1 hcop p hpp h N hN
          (Int.natCast_dvd.mpr hpN)
      rw [Finset.prod_pow_eq_pow_sum, layer_sum L hpp hq hd hdN huN hud]
    _ = ∏ p ∈ (absTerm L d).primeFactors, p ^ (absTerm L d).factorization p := by
      symm
      apply Finset.prod_subset (Nat.primeFactors_mono hdvd huN)
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    _ = _ := (Nat.prod_primeFactors_pow_factorization hud).symm

-- Start the odd-prime lifting formula at the exact valuation of the first term divisible by p.
private theorem odd_rank_formula (L : LucasSequenceParams) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : ¬ (p : ℤ) ∣ L.q) {N : ℕ} (hN : 0 < N) (hpN : p ∣ absTerm L N)
    (hu : ∀ n, 0 < n → absTerm L n ≠ 0) :
    ∃ k, ∀ j, 1 ≤ j → lucasRankOfAppearance L (p ^ j) =
      p ^ (j - k) * lucasRankOfAppearance L p := by
  let r := lucasRankOfAppearance L p
  obtain ⟨hr, hpr⟩ := lucasRankOfAppearance_spec L ⟨N, hN, Int.natCast_dvd.mpr hpN⟩
  let k := (absTerm L r).factorization p
  have hpow (j : ℕ) : p ^ j ∣ absTerm L r ↔ j ≤ k := hp.pow_dvd_iff_le_factorization (hu r hr)
  have hk : 1 ≤ k := (hpow 1).mp (by simpa only [pow_one] using Int.natCast_dvd.mp hpr)
  have hpowk := (hpow k).mpr le_rfl
  have hpos := lucasRankOfAppearance_spec L ⟨r, hr, Int.natCast_dvd.mpr hpowk⟩
  have hkRank : lucasRankOfAppearance L (p ^ k) = r := by
    apply Nat.dvd_antisymm ((rank_pow_iff L hp hq k r hr).mpr hpowk)
    have hd : p ∣ absTerm L (lucasRankOfAppearance L (p ^ k)) :=
      (dvd_pow_self p (by omega : k ≠ 0)).trans (Int.natCast_dvd.mp hpos.2)
    simpa only [pow_one] using (rank_pow_iff L hp hq 1 _ hpos.1).mpr (by simpa using hd)
  have hnext : lucasRankOfAppearance L (p ^ (k + 1)) ≠ r := by
    intro h
    have := (rank_pow_iff L hp hq (k + 1) r hr).mp (h ▸ dvd_refl r)
    have := (hpow _).mp this
    omega
  exact ⟨k, (lucasRankOfAppearance_properties L).2.2.2.2.1 p k hp h2 hq hkRank hnext⟩

private theorem rank_from_criterion {r s : ℕ} (hs : 0 < s)
    (h : ∀ m, 0 < m → (r ∣ m ↔ s ∣ m)) : r = s := by
  have hrs := (h s hs).mpr (dvd_refl s)
  exact Nat.dvd_antisymm hrs ((h r (Nat.pos_of_dvd_of_pos hrs hs)).mp (dvd_refl r))

-- For odd parameters, the even terms occur at multiples of three. The subsequence
-- then has an even first parameter, so the rank formula for powers of two applies.
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted in
private theorem two_rank_odd (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) (hPo : Odd L.p) (hq : ¬ (2 : ℤ) ∣ L.q) :
    ∃ a b : ℕ, ∀ j : ℕ, 1 ≤ j → lucasRankOfAppearance L (2 ^ j) =
      if j ≤ a then 3 else 3 * 2 ^ max (j - a + 1 - b) 1 := by
  let M := lucasSubParams L 3
  let a := (absTerm L 3).factorization 2
  let b := padicValInt 2 M.p
  have hpar := (lucasU_mod_two L (by simp [hcop])).2.2.2 hPo (Int.odd_iff.mpr (by omega))
  have hj0 {j : ℕ} (hj : 1 ≤ j) : j ≠ 0 := by omega
  have hU := (hpar 3).mpr (dvd_refl 3)
  have hM : (2 : ℤ) ∣ M.p := by
    change (2 : ℤ) ∣ lucasV L 3
    rw [lucasV_eq_two_mul_lucasU_add_one_sub]
    exact (dvd_mul_right 2 _).sub (dvd_mul_of_dvd_right hU _)
  have hMn : M.p ≠ 0 := by
    have hv := (lucas_abs_strictMono_of_discr_pos L hP hD).2.1 2 (by decide)
    change lucasV L 3 ≠ 0
    intro hz
    rw [show 2 + 1 = 3 by decide, hz, abs_zero] at hv
    exact (not_lt_of_ge (abs_nonneg _)) hv
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (by simp [b, hMn, hM])
  have hMq : ¬ (2 : ℤ) ∣ M.q := fun h => hq (Int.prime_two.dvd_of_dvd_pow h)
  have hu3 := absTerm_ne_zero L hP hD 3 (by decide)
  refine ⟨a, b, fun j hj => ?_⟩
  split_ifs with hja
  · apply rank_from_criterion (by decide)
    intro m hm
    rw [rank_pow_iff L Nat.prime_two hq _ _ hm]
    constructor
    · exact fun h => (hpar m).mp (Int.natCast_dvd.mpr ((dvd_pow_self 2 (hj0 hj)).trans h))
    · intro h
      exact ((Nat.prime_two.pow_dvd_iff_le_factorization hu3).mpr hja).trans
        (Int.natAbs_dvd_natAbs.mpr (lucasU_dvd_and_lucasV_dvd_of_dvd L 3 m h).1)
  · have hr := LucasUniform.rank_two M hMq hM b hb rfl (j - a) (by omega)
    apply rank_from_criterion (by positivity)
    intro m hm
    rw [rank_pow_iff L Nat.prime_two hq _ _ hm]
    by_cases hd : 3 ∣ m
    · obtain ⟨t, rfl⟩ := hd
      have ht : 0 < t := by omega
      have he : absTerm L (3 * t) = absTerm L 3 * absTerm M t := by
        simp only [absTerm, lucasU_mul_eq L 3 t, Int.natAbs_mul, M]
      have hprod := absTerm_ne_zero L hP hD (3 * t) hm
      rw [he] at hprod
      have hut := right_ne_zero_of_mul hprod
      rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 3), ← hr,
        rank_pow_iff M Nat.prime_two hMq _ _ ht,
        he, Nat.prime_two.pow_dvd_iff_le_factorization hprod, Nat.factorization_mul hu3 hut,
        Finsupp.add_apply, Nat.prime_two.pow_dvd_iff_le_factorization hut]
      change j ≤ a + _ ↔ j - a ≤ _
      omega
    · exact iff_of_false (fun h => hd ((hpar m).mp
        (Int.natCast_dvd.mpr ((dvd_pow_self 2 (hj0 hj)).trans h))))
        (fun h => hd ((dvd_mul_right 3 _).trans h))

-- Away from the initial rank and the exceptional indices, a new power of an old prime
-- can only appear at an index r * p^t, with r ≤ p + 1 and t growing by one at each lift.
private theorem lift_shape (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) {N p : ℕ} (hN : 4 ≤ N) (h6 : N ≠ 6)
    (hp : p.Prime) (hpN : p ∣ absTerm L N) (hq : ¬ (p : ℤ) ∣ L.q)
    (hrN : lucasRankOfAppearance L p ≠ N) :
    ∃ r s k : ℕ, 0 < r ∧ r ≤ p + 1 ∧ ∀ j : ℕ, 0 < j → lucasRankOfAppearance L (p ^ j) = N →
      k < j + s ∧ N = p ^ (j + s - k) * r := by
  by_cases h2 : p = 2
  · subst p
    by_cases he : (2 : ℤ) ∣ L.p
    · let c := padicValInt 2 L.p
      have hc : 1 ≤ c := Nat.pos_of_ne_zero (by simp [c, hP, he])
      refine ⟨1, 1, c, by decide, by decide, fun j hj heq => ?_⟩
      rw [LucasUniform.rank_two L hq he c hc rfl j hj] at heq
      have hbig : 1 < j + 1 - c := by
        by_contra! h
        simp [max_eq_right h] at heq
        omega
      rw [max_eq_left hbig.le] at heq
      exact ⟨by omega, by simpa only [mul_one] using heq.symm⟩
    · obtain ⟨a, b, hf⟩ := two_rank_odd L hcop hP hD (Int.odd_iff.mpr (by omega)) hq
      refine ⟨3, 1, a + b, by decide, by decide, fun j hj heq => ?_⟩
      rw [hf j hj] at heq
      split_ifs at heq with h
      · omega
      · have hbig : 1 < j - a + 1 - b := by
          by_contra! hc
          simp [max_eq_right hc] at heq
          omega
        rw [max_eq_left hbig.le] at heq
        refine ⟨by omega, ?_⟩
        rw [show j + 1 - (a + b) = j - a + 1 - b by omega, mul_comm]
        exact heq.symm
  · obtain ⟨k, hf⟩ := odd_rank_formula L hp h2 hq (by omega : 0 < N) hpN (absTerm_ne_zero L hP hD)
    let r := lucasRankOfAppearance L p
    obtain ⟨hr, _⟩ := lucasRankOfAppearance_spec L ⟨N, by omega, Int.natCast_dvd.mpr hpN⟩
    have hi := (lucasRankOfAppearance_properties L).2.1 p hp h2 hq
    let i := ((p : ℤ) - jacobiSym (L.p ^ 2 - 4 * L.q) p).toNat
    have hib : 0 < i ∧ i ≤ p + 1 := by
      have := hp.two_le
      dsimp [i]
      rcases jacobiSym.trichotomy (L.p ^ 2 - 4 * L.q) p with h | h | h <;> rw [h] <;> omega
    refine ⟨r, 0, k, hr, (lucasRankOfAppearance_le_of_dvd L hib.1 hi).trans hib.2,
      fun j hj heq => ?_⟩
    rw [hf j hj] at heq
    have hkj : k < j := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h, pow_zero, one_mul] at heq
      exact hrN heq
    exact ⟨by omega, heq.symm⟩

private theorem layer_info (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) {N p : ℕ} (hN : 4 ≤ N) (h6 : N ≠ 6)
    (hp : p ∈ (absTerm L N).primeFactors) (hrN : lucasRankOfAppearance L p ≠ N) :
    layers L N p N ≤ 1 ∧
      (0 < layers L N p N → ∃ t r, 0 < t ∧ 0 < r ∧ r ≤ p + 1 ∧ N = p ^ t * r) := by
  obtain ⟨hpp, hpN, _⟩ := Nat.mem_primeFactors.mp hp
  have hq : ¬ (p : ℤ) ∣ L.q := fun h =>
    (lucasRankOfAppearance_properties L).2.2.2.2.2.2.2.2.1 hcop p hpp h N (by omega)
      (Int.natCast_dvd.mpr hpN)
  obtain ⟨r, s, k, hr, hle, hf⟩ := lift_shape L hcop hP hD hN h6 hpp hpN hq hrN
  unfold layers
  constructor
  · apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi', hi''⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj', hj''⟩ := Finset.mem_filter.mp hj
    obtain ⟨hki, hei⟩ := hf i (Finset.mem_Icc.mp hi').1 hi''
    obtain ⟨hkj, hej⟩ := hf j (Finset.mem_Icc.mp hj').1 hj''
    have := Nat.pow_right_injective hpp.two_le (Nat.eq_of_mul_eq_mul_right hr (hei.symm.trans hej))
    omega
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h
    obtain ⟨hj', hj''⟩ := Finset.mem_filter.mp hj
    obtain ⟨hkj, hej⟩ := hf j (Finset.mem_Icc.mp hj').1 hj''
    exact ⟨j + s - k, r, by omega, hr, hle, hej⟩

-- A squarefree product of old primes is a proper divisor of a nonexceptional composite index.
private theorem product_small {N : ℕ} (hN : 4 ≤ N) (hc : ¬ N.Prime) (h6 : N ≠ 6) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hrep : ∀ p ∈ S, ∃ t r, 0 < t ∧ 0 < r ∧ r ≤ p + 1 ∧ N = p ^ t * r) :
    (∏ p ∈ S, p) < N - 1 := by
  have hsub : S ⊆ N.primeFactors := by
    intro p h
    obtain ⟨t, r, ht, _, _, he⟩ := hrep p h
    exact Nat.mem_primeFactors.mpr ⟨hp p h, he ▸ dvd_mul_of_dvd_left (dvd_pow_self p ht.ne') r,
      by omega⟩
  have hd : (∏ p ∈ S, p) ∣ N :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  suffices hne : (∏ p ∈ S, p) ≠ N by
    let A := ∏ p ∈ S, p
    obtain ⟨k, hk⟩ := hd
    change N = A * k at hk
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · simp at hk; omega
      · simp [A] at hk; exact (hne hk.symm).elim
      · omega
    have := Nat.mul_le_mul_left A hk2
    change A < N - 1
    omega
  intro he
  have hne : S.Nonempty := by
    by_contra! hs
    simp [hs] at he
    omega
  let p := S.min' hne
  have hpS := S.min'_mem hne
  obtain ⟨t, r, _, hr, hrp, hNr⟩ := hrep p hpS
  have bound (q : ℕ) (hq : q ∈ S) (hne : q ≠ p) : q ≤ p + 1 := by
    have hqN := Nat.dvd_of_mem_primeFactors (hsub hq)
    rw [hNr] at hqN
    have hqr := ((hp q hq).dvd_mul.mp hqN).resolve_left (fun hd => hne
      ((Nat.prime_dvd_prime_iff_eq (hp q hq) (hp p hpS)).mp ((hp q hq).dvd_of_dvd_pow hd)))
    exact (Nat.le_of_dvd hr hqr).trans hrp
  by_cases hs : S = {p}
  · rw [hs, Finset.prod_singleton] at he
    exact hc (he ▸ hp p hpS)
  · obtain ⟨q, hqS, hqp⟩ : ∃ q ∈ S, q ≠ p := by
      by_contra! h
      exact hs (Finset.eq_singleton_iff_unique_mem.mpr ⟨hpS, h⟩)
    have hlt := lt_of_le_of_ne (S.min'_le q hqS) (Ne.symm hqp)
    have hqle := bound q hqS hqp
    have hp2 := (hp p hpS).two_le
    have hpq : p = 2 ∧ q = 3 := by
      rcases (hp p hpS).eq_two_or_odd with h | h <;>
        rcases (hp q hqS).eq_two_or_odd with h' | h' <;> omega
    have hs' : S = {p, q} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hx => ?_, fun h => h.elim (fun h => h ▸ hpS) (fun h => h ▸ hqS)⟩
      by_cases h : x = p
      · exact Or.inl h
      · have := bound x hx h
        have := S.min'_le x hx
        right
        omega
    rw [hs', Finset.prod_insert (by simpa using hqp.symm), Finset.prod_singleton,
      hpq.1, hpq.2] at he
    exact h6 he.symm

private theorem small_without_primitive (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) {N : ℕ} (hN : 4 ≤ N) (hc : ¬ N.Prime) (h6 : N ≠ 6)
    (hno : ¬ ∃ p, IntegerSequence.IsPrimitivePrimeDivisor (lucasU L) N p) : atom L N N < N - 1 := by
  let F := (absTerm L N).primeFactors
  have hi (p : ℕ) (hp : p ∈ F) := layer_info L hcop hP hD hN h6 hp (by
    intro hr
    have hpp := Nat.prime_of_mem_primeFactors hp
    apply hno
    refine ⟨p, hpp, by omega, hpp.two_le, Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp), ?_⟩
    intro m hm hmn hpm
    have := lucasRankOfAppearance_le_of_dvd L hm hpm
    omega)
  let S := F.filter (fun p => 0 < layers L N p N)
  have h := product_small hN hc h6 S
    (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (fun p hp => (hi p (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2)
  convert h using 1
  change ∏ p ∈ F, p ^ layers L N p N = ∏ p ∈ S, p
  calc
    _ = ∏ p ∈ S, p ^ layers L N p N := by
      symm
      refine Finset.prod_filter_of_ne fun p _ hp => ?_
      exact Nat.pos_of_ne_zero fun hz => hp (by rw [hz, pow_zero])
    _ = _ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hpF, hp'⟩ := Finset.mem_filter.mp hp
      rw [Nat.le_antisymm (hi p hpF).1 hp', pow_one]

private noncomputable def rootFactor (x y : ℂ) (d : ℕ) : ℝ :=
  ∏ z ∈ primitiveRoots d ℂ, ‖x - y * z‖

private theorem root_product (x y : ℂ) (hy : y ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∏ d ∈ n.divisors, rootFactor x y d = ‖x ^ n - y ^ n‖ := by
  have hfac (d : ℕ) (hd : 0 < d) : (∏ z ∈ primitiveRoots d ℂ, (x - y * z)) =
      y ^ d.totient * (Polynomial.cyclotomic d ℂ).eval (x / y) := by
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne'),
      Polynomial.eval_prod, ← Complex.card_primitiveRoots, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_sub,
      mul_div_cancel₀ _ hy]
  unfold rootFactor
  simp_rw [← norm_prod]
  congr 1
  rw [Finset.prod_congr rfl fun d hd => hfac d (Nat.pos_of_mem_divisors hd),
    Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.sum_totient, ← Polynomial.eval_prod,
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, mul_sub, div_pow,
    mul_div_cancel₀ _ (pow_ne_zero _ hy), mul_one]

private theorem equal_factors {N : ℕ} {f g : ℕ → ℝ} (hpos : ∀ i, 0 < i → f i ≠ 0)
    (heq : ∀ d, 0 < d → d ∣ N → ∏ i ∈ d.divisors, f i = ∏ i ∈ d.divisors, g i)
    {d : ℕ} (hd : 0 < d) (hdN : d ∣ N) : f d = g d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have h := heq d hd hdN
    rw [← Nat.cons_self_properDivisors hd.ne', Finset.prod_cons, Finset.prod_cons] at h
    have hc := Finset.prod_congr (s₁ := d.properDivisors) rfl (fun i hi =>
      ih i (Nat.mem_properDivisors.mp hi).2 (Nat.pos_of_mem_properDivisors hi)
        ((Nat.mem_properDivisors.mp hi).1.trans hdN))
    rw [← hc] at h
    exact mul_right_cancel₀
      (Finset.prod_ne_zero_iff.mpr fun i hi => hpos i (Nat.pos_of_mem_properDivisors hi)) h

private theorem atom_pos (L : LucasSequenceParams) (N d : ℕ) : 0 < atom L N d :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

-- Binet and the cyclotomic factorization give the same products over divisors.
-- The factor at index one accounts for the denominator x - y in Binet.
private theorem atom_eq_rootFactor (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) (N : ℕ) (hN : 1 < N)
    (x y : ℂ) (hs : x + y = L.p) (hp : x * y = L.q) (hxy : x ≠ y) :
    (atom L N N : ℝ) = rootFactor x y N := by
  let c := ‖x - y‖
  have hc : c ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hy : y ≠ 0 := by
    intro h
    rw [h, mul_zero] at hp
    exact L.q_ne_zero (Int.cast_eq_zero.mp hp.symm)
  let f (d : ℕ) := (if d = 1 then c else 1) * (atom L N d : ℝ)
  have hf (d : ℕ) (_ : 0 < d) : f d ≠ 0 :=
    mul_ne_zero (by split_ifs <;> first | exact hc | exact one_ne_zero)
      (Nat.cast_ne_zero.mpr (atom_pos L N d).ne')
  have hprod (d : ℕ) (hd : 0 < d) (hdN : d ∣ N) :
      ∏ i ∈ d.divisors, f i = ∏ i ∈ d.divisors, rootFactor x y i := by
    have hb := ((lucas_binet_formulas_of_field L x y hs hp).1 hxy d).1
    have he := congrArg norm ((eq_div_iff (sub_ne_zero.mpr hxy)).mp hb)
    rw [norm_mul, Complex.norm_intCast] at he
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Nat.one_mem_divisors,
      hd.ne', ne_eq, not_false_eq_true, ite_true]
    rw [← Nat.cast_prod, atom_product L hcop (by omega) hd hdN
      (absTerm_ne_zero L hP hD _ (by omega)) (absTerm_ne_zero L hP hD d hd),
      root_product x y hy d hd]
    simpa only [c, absTerm, Nat.cast_natAbs, Int.cast_abs, mul_comm] using he
  have he := equal_factors hf hprod (by omega : 0 < N) (dvd_refl N)
  simpa [f, show N ≠ 1 by omega] using he

private theorem large_with_primitive (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) {N p : ℕ}
    (h : IntegerSequence.IsPrimitivePrimeDivisor (lucasU L) N p) : N - 1 ≤ atom L N N := by
  have hp := h.prime
  have hN := h.one_le
  have hd := Int.natCast_dvd.mp h.dvd
  have hu := absTerm_ne_zero L hP hD N hN
  have hq : ¬ (p : ℤ) ∣ L.q := fun hq =>
    (lucasRankOfAppearance_properties L).2.2.2.2.2.2.2.2.1 hcop p hp hq N hN h.dvd
  have hmin (m : ℕ) (hm : 0 < m) (hdm : (p : ℤ) ∣ lucasU L m) : N ≤ m :=
    h.toIsPrimitiveDivisor.le_of_dvd hm hdm
  have hr := lucasRankOfAppearance_spec L ⟨N, hN, h.dvd⟩
  have heq := le_antisymm (lucasRankOfAppearance_le_of_dvd L hN h.dvd) (hmin _ hr.1 hr.2)
  have hmem : p ∈ (absTerm L N).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hu⟩
  have hl : 0 < layers L N p N := by
    apply Finset.card_pos.mpr
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp.factorization_pos_of_dvd hu hd⟩,
      by simpa only [pow_one] using heq⟩⟩
  have hA : p ≤ atom L N N := Nat.le_of_dvd (atom_pos L N N)
    ((dvd_pow_self p hl.ne').trans (Finset.dvd_prod_of_mem _ hmem))
  suffices N ≤ p + 1 by omega
  by_cases h2 : p = 2
  · subst p
    by_cases he : (2 : ℤ) ∣ L.p
    · have := hmin 2 (by decide) (by simpa [lucasU_two] using he)
      omega
    · have hpar := (lucasU_mod_two L (by simp [hcop])).2.2.2 (Int.odd_iff.mpr (by omega))
        (Int.odd_iff.mpr (by omega))
      exact hmin 3 (by decide) ((hpar 3).mpr (dvd_refl 3))
  · have hi := (lucasRankOfAppearance_properties L).2.1 p hp h2 hq
    have := hp.two_le
    rcases jacobiSym.trichotomy (L.p ^ 2 - 4 * L.q) p with hh | hh | hh <;>
      rw [hh] at hi <;> exact (hmin _ (by omega) hi).trans (by omega)

private theorem real_lucas_roots (L : LucasSequenceParams) (hd : 0 < L.p ^ 2 - 4 * L.q) :
    ∃ x y : ℝ, x + y = L.p ∧ x * y = L.q ∧ (x - y) ^ 2 = (L.p : ℝ) ^ 2 - 4 * L.q ∧ x ≠ y := by
  let D := (L.p : ℝ) ^ 2 - 4 * L.q
  have h : 0 < D := by dsimp [D]; exact_mod_cast hd
  refine ⟨((L.p : ℝ) + Real.sqrt D) / 2, ((L.p : ℝ) - Real.sqrt D) / 2, by ring, ?_, ?_, ?_⟩
  · have hs := Real.sq_sqrt h.le
    dsimp [D] at hs ⊢
    linarith only [hs]
  · convert Real.sq_sqrt h.le using 1
    ring
  · linarith only [Real.sqrt_pos.mpr h]

-- On the unit circle, the squared distance is a weighted mean of the squared
-- root difference (the discriminant) and the squared root sum.
private theorem root_distance (x y : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    2 * ‖(x : ℂ) - (y : ℂ) * z‖ ^ 2 = (1 + z.re) * (x - y) ^ 2 + (1 - z.re) * (x + y) ^ 2 := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero,
    add_zero]
  linear_combination 2 * y ^ 2 * h

private theorem fib_witness {n : ℕ} (hn : 4 ≤ n) (hc : ¬ n.Prime) (h6 : n ≠ 6) (h12 : n ≠ 12) :
    ∃ p, IntegerSequence.IsPrimitivePrimeDivisor (lucasU fibonacciLucasParams) n p := by
  by_cases h7 : 7 ≤ n
  · obtain ⟨p, hp⟩ := exists_isPrimitiveDivisor_fib h7 h12
    refine ⟨p, hp.prime, by omega, hp.prime.two_le, ?_, fun s hs hsn => ?_⟩
    · rw [lucasU_fibonacciLucasParams]
      exact hp.dvd_term
    · rw [lucasU_fibonacciLucasParams]
      exact hp.not_dvd_prior (Finset.mem_Ico.mpr ⟨hs, hsn⟩)
  · have h5 : n ≠ 5 := fun he => hc (he ▸ Nat.prime_five)
    have he : n = 4 := by omega
    subst n
    refine ⟨3, by decide, by decide, by decide, by decide, fun s hs hsn => ?_⟩
    interval_cases s <;> decide

private abbrev binaryParams : LucasSequenceParams := ⟨3, 2, by decide⟩

private theorem binary_witness {n : ℕ} (hn : 4 ≤ n) (h6 : n ≠ 6) :
    ∃ p, IntegerSequence.IsPrimitivePrimeDivisor (lucasU binaryParams) n p := by
  have hu (m : ℕ) : lucasU binaryParams m = (2 : ℤ) ^ m - (1 : ℤ) ^ m := by
    have h := ((lucas_binet_formulas_of_field (K := ℚ) binaryParams 2 1 (by norm_num [binaryParams])
      (by norm_num [binaryParams])).1 (by norm_num) m).1
    exact_mod_cast (by simpa only [show (2 : ℚ) - 1 = 1 by norm_num, div_one] using h :
      (lucasU binaryParams m : ℚ) = 2 ^ m - (1 : ℚ) ^ m)
  rw [show lucasU binaryParams = (fun m => (2 : ℤ) ^ m - (1 : ℤ) ^ m) from funext hu]
  apply bangZsigmondy_exists_primitivePrimeDivisor (a := 2) (b := 1) (by decide) (by decide)
    (by decide) (by omega)
  simp [IsBangZsigmondyExceptional, h6, show n ≠ 2 by omega]

private theorem atom_mono {L M : LucasSequenceParams} (hL : Int.gcd L.p L.q = 1)
    (hLP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) (hM : Int.gcd M.p M.q = 1)
    (hMP : M.p ≠ 0) (hE : 0 < M.p ^ 2 - 4 * M.q) {n : ℕ} (hn : 1 < n)
    (htr : M.p ^ 2 ≤ L.p ^ 2) (hdisc : M.p ^ 2 - 4 * M.q ≤ L.p ^ 2 - 4 * L.q) :
    atom M n n ≤ atom L n n := by
  obtain ⟨x, y, hxs, hxp, hxd, hxy⟩ := real_lucas_roots L hD
  obtain ⟨a, b, has, hap, had, hab⟩ := real_lucas_roots M hE
  have hx := atom_eq_rootFactor L hL hLP hD n hn (x : ℂ) (y : ℂ)
    (by rw [← Complex.ofReal_add, hxs, Complex.ofReal_intCast])
    (by rw [← Complex.ofReal_mul, hxp, Complex.ofReal_intCast]) (by exact_mod_cast hxy)
  have ha := atom_eq_rootFactor M hM hMP hE n hn (a : ℂ) (b : ℂ)
    (by rw [← Complex.ofReal_add, has, Complex.ofReal_intCast])
    (by rw [← Complex.ofReal_mul, hap, Complex.ofReal_intCast]) (by exact_mod_cast hab)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [ha, hx]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro z hz
  have hz1 := (isPrimitiveRoot_of_mem_primitiveRoots hz).norm'_eq_one (by omega)
  have hzre := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz1)
  have hd' : (a - b) ^ 2 ≤ (x - y) ^ 2 := by rw [had, hxd]; exact_mod_cast hdisc
  have ht' : (a + b) ^ 2 ≤ (x + y) ^ 2 := by rw [has, hxs]; exact_mod_cast htr
  have h := add_le_add (mul_le_mul_of_nonneg_left hd' (show 0 ≤ 1 + z.re by linarith))
    (mul_le_mul_of_nonneg_left ht' (show 0 ≤ 1 - z.re by linarith))
  rw [← root_distance a b hz1, ← root_distance x y hz1] at h
  nlinarith only [h, norm_nonneg ((x : ℂ) - y * z), norm_nonneg ((a : ℂ) - b * z)]

-- The endpoint squares dominate those of Fibonacci when D ≥ 5. Otherwise they
-- dominate those of the roots 2 and 1, whose sequence is 2^n - 1.
private theorem composite_lower (L : LucasSequenceParams) (hcop : Int.gcd L.p L.q = 1)
    (hP : L.p ≠ 0) (hD : 0 < L.p ^ 2 - 4 * L.q) {n : ℕ} (hn : 4 ≤ n)
    (hc : ¬ n.Prime) (h6 : n ≠ 6) (h12 : n ≠ 12) : n - 1 ≤ atom L n n := by
  by_cases h5 : 5 ≤ L.p ^ 2 - 4 * L.q
  · obtain ⟨p, hp⟩ := fib_witness hn hc h6 h12
    apply (large_with_primitive fibonacciLucasParams (by decide) (by decide) (by decide) hp).trans
    refine atom_mono (M := fibonacciLucasParams) (n := n) hcop hP hD (by decide) (by decide)
      (by decide) (by omega) ?_ h5
    change 1 ^ 2 ≤ L.p ^ 2
    nlinarith [sq_pos_of_ne_zero hP]
  · obtain ⟨p, hp⟩ := binary_witness hn h6
    apply (large_with_primitive binaryParams (by decide) (by decide) (by decide) hp).trans
    refine atom_mono (M := binaryParams) (n := n) hcop hP hD (by decide) (by decide)
      (by decide) (by omega) ?_ hD
    change 3 ^ 2 ≤ L.p ^ 2
    by_contra! h
    obtain ⟨hlo, hhi⟩ : -2 ≤ L.p ∧ L.p ≤ 2 := by constructor <;> nlinarith
    have hq := L.q_ne_zero
    interval_cases hp' : L.p <;> norm_num [hp'] at hD h5 <;> omega

/-- **Carmichael's primitive divisor theorem.** Let $P$ and $Q$ be coprime integers forming a
nondegenerate Lucas pair with discriminant $D = P^2 - 4Q > 0$, and let $(U_n)$ be the Lucas
sequence $U(P, Q)$. Then for every $n \ge 1$ with $n \notin \{1, 2, 6, 12\}$, the term $U_n$ has
a primitive prime divisor: a prime $p$ that divides $U_n$ but divides no $U_s$ with $1 \le s < n$.

Source: Lawrence Somer and Michal Křížek, *On Lucas and Frobenius Pseudoprimes*,
INTEGERS 25 (2025), Article A107, Theorem 4.1 (`integers-2025-A107-thm-4-1`). -/
public theorem exists_isPrimitivePrimeDivisor_lucasU_of_discr_pos
    (L : LucasSequenceParams) (hL : IsNondegenerateLucasPair L.p L.q) (hcop : Int.gcd L.p L.q = 1)
    (hD : 0 < L.p ^ 2 - 4 * L.q) (n : ℕ) (hn : 1 ≤ n) (hn' : n ∉ ({1, 2, 6, 12} : Finset ℕ)) :
    ∃ p : ℕ, IntegerSequence.IsPrimitivePrimeDivisor (lucasU L) n p := by
  have hP := nondegenerate_p_ne_zero L hL hD
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn'
  by_cases hp : n.Prime
  · exact primitive_prime_index L hP hcop hD hp (by omega)
  have hn4 : 4 ≤ n := by
    have h3 : n ≠ 3 := fun h => hp (h ▸ Nat.prime_three)
    omega
  by_contra hno
  exact (not_lt_of_ge (composite_lower L hcop hP hD hn4 hp (by omega) (by omega)))
    (small_without_primitive L hcop hP hD hn4 hp (by omega) hno)

end MetaMathlibExt
