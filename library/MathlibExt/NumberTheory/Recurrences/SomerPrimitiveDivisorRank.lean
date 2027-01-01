/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
public import Mathlib.Data.Nat.Factorization.Basic
import MathlibExt.NumberTheory.Recurrences.LucasCompanionSquare
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceModTwo
import Mathlib.Tactic.LinearCombination

/-!
# Prime exponents at multiples of a Lucas rank

Let `U` have integer Lucas parameters `P,Q` with `Q ≠ 0` and nonzero terms at positive
indices. For an odd prime `p` not dividing `Q`, let `k` be its exponent in the term at its
rank of appearance. If `n > 0` and `p` divides `U n`, then
`k ≤ v_p(U n) ≤ k + v_p(n)`.

For coprime `P,Q` and odd `Q`, the exponent of two at `12 * 2^j` is its value at twelve
plus `j`. For coprime `P,Q`, every prime `p` and positive index `n` satisfy the upper
bound given by the sum of the exponents of `p` at twelve, at its rank, and in `n`.
-/

namespace MetaMathlibExt.Somer

variable {L : LucasSequenceParams} {p n : ℕ}

private lemma rank_pow_dvd_iff_le_exponent (hp : p.Prime) (hq : ¬ (p : ℤ) ∣ L.q)
    (hn : 0 < n) (hu : lucasU L n ≠ 0) (i : ℕ) :
    lucasRankOfAppearance L (p ^ i) ∣ n ↔ i ≤ (lucasU L n).natAbs.factorization p := by
  have hcop := (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hq)).pow_left i
  rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hu), ← Int.natCast_dvd]
  exact ((lucasRankOfAppearance_properties L).1 _ _ (pow_pos hp.pos _) hn
    (by rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]; exact hcop)).symm

/-- Suppose the Lucas sequence with parameters `P,Q` and `Q ≠ 0` has no zero term at
a positive index. Let `p` be an odd prime not dividing `Q` and let `k` be its exponent
in the term at its rank of appearance. For `n > 0` with `p ∣ U n`, the exponent in
`U n` lies between `k` and `k + v_p(n)`, inclusive. -/
public theorem odd_rank_bound (hu : ∀ j : ℕ, 0 < j → lucasU L j ≠ 0)
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : ¬ (p : ℤ) ∣ L.q) (hn : 0 < n)
    (hd : p ∣ (lucasU L n).natAbs) :
    let k := (lucasU L (lucasRankOfAppearance L p)).natAbs.factorization p
    k ≤ (lucasU L n).natAbs.factorization p ∧
      (lucasU L n).natAbs.factorization p ≤ k + n.factorization p := by
  let r := lucasRankOfAppearance L p
  let k := (lucasU L r).natAbs.factorization p
  let j := (lucasU L n).natAbs.factorization p
  obtain ⟨hr, hdr⟩ := lucasRankOfAppearance_spec L ⟨n, hn, Int.natCast_dvd.mpr hd⟩
  have hcop := Int.isCoprime_iff_gcd_eq_one.mp
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hq)
  have hpow (i l : ℕ) (hl : 0 < l) :=
    rank_pow_dvd_iff_le_exponent hp hq hl (hu l hl) i
  have hk : 0 < k := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr (hu r hr))
    (Int.natCast_dvd.mp hdr)
  have hj : 0 < j := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr (hu n hn)) hd
  have heq : lucasRankOfAppearance L (p ^ k) = r := by
    apply Nat.dvd_antisymm ((hpow k r hr).mpr le_rfl)
    have hpk := (hp.pow_dvd_iff_le_factorization
      (Int.natAbs_ne_zero.mpr (hu r hr))).mpr (le_refl k)
    have hs := lucasRankOfAppearance_spec L ⟨r, hr, Int.natCast_dvd.mpr hpk⟩
    exact ((lucasRankOfAppearance_properties L).1 p _ hp.pos hs.1 hcop).mp
      (Int.natCast_dvd.mpr ((dvd_pow_self _ hk.ne').trans (Int.natCast_dvd.mp hs.2)))
  have hnext : lucasRankOfAppearance L (p ^ (k + 1)) ≠ r := by
    intro e
    exact Nat.not_succ_le_self k ((hpow _ _ hr).mp (dvd_of_eq e))
  have hlift := (lucasRankOfAppearance_properties L).2.2.2.2.1 p k hp hp2 hq heq hnext j hj
  have hdj := (hpow j n hn).mpr le_rfl
  rw [hlift] at hdj
  have hsub := (hp.pow_dvd_iff_le_factorization hn.ne').mp (dvd_of_mul_right_dvd hdj)
  change k ≤ j ∧ j ≤ k + n.factorization p
  have hrn := ((lucasRankOfAppearance_properties L).1 p n hp.pos hn hcop).mp
    (Int.natCast_dvd.mpr hd)
  exact ⟨(hpow k n hn).mp (heq ▸ hrn), by omega⟩

private lemma even_companion (h : 2 ∣ lucasU L n) : 2 ∣ lucasV L n := by
  apply Int.prime_two.dvd_of_dvd_pow (n := 2)
  rw [lucasV_sq_eq]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h (by decide : (2 : ℕ) ≠ 0)) _)
    (dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 4) _)

private lemma two_chain (hu : ∀ j : ℕ, 0 < j → lucasU L j ≠ 0)
    (hcop : Int.gcd L.p L.q = 1) (hq : ¬ 2 ∣ L.q) (k : ℕ) :
    (lucasU L (12 * 2 ^ k)).natAbs.factorization 2 =
      (lucasU L 12).natAbs.factorization 2 + k := by
  have h6 : 2 ∣ lucasU L 6 := by
    have h := lucasU_mod_two L (by rw [hcop]; decide)
    have hodd := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hq)
    rcases Int.even_or_odd L.p with he | ho
    · exact ((h.2.2.1 he hodd).1 6).mpr (by decide)
    · exact (h.2.2.2 ho hodd 6).mpr (by decide)
  have h4 (j : ℕ) : 4 ∣ lucasU L (12 * 2 ^ j) := by
    induction j with
    | zero =>
      rw [pow_zero, mul_one, show 12 = 2 * 6 by decide, lucasU_two_mul_eq_lucasU_mul_lucasV]
      exact mul_dvd_mul h6 (even_companion h6)
    | succ j ih =>
      rw [show 12 * 2 ^ (j + 1) = 2 * (12 * 2 ^ j) by ring, lucasU_two_mul_eq_lucasU_mul_lucasV]
      exact dvd_mul_of_dvd_left ih _
  induction k with
  | zero => simp
  | succ k ih =>
    let m := 12 * 2 ^ k
    have hm : 0 < m := by unfold m; positivity
    have he : 2 ∣ lucasV L m := even_companion ((by decide : (2 : ℤ) ∣ 4).trans (h4 k))
    have hne : ¬ 4 ∣ lucasV L m := by
      rintro ⟨v, hv⟩
      obtain ⟨u, hU⟩ := h4 k
      change lucasU L m = 4 * u at hU
      have hsq := lucasV_sq_eq L m
      rw [hv, hU] at hsq
      apply hq
      apply Int.prime_two.dvd_of_dvd_pow (n := m)
      refine ⟨2 * (v ^ 2 - (L.p ^ 2 - 4 * L.q) * u ^ 2), ?_⟩
      linarith
    have hv : (lucasV L m).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun e ↦ hne (e ▸ dvd_zero _)
    have hv1 : (lucasV L m).natAbs.factorization 2 = 1 := by
      have hge := (Nat.prime_two.dvd_iff_one_le_factorization hv).mp
        (Int.natCast_dvd.mp (by simpa using he))
      have hlt : ¬ 2 ≤ (lucasV L m).natAbs.factorization 2 := by
        intro hle
        have hh := Int.natCast_dvd.mpr ((Nat.prime_two.pow_dvd_iff_le_factorization hv).mpr hle)
        exact hne (by norm_num at hh; exact hh)
      omega
    rw [show 12 * 2 ^ (k + 1) = 2 * m by unfold m; ring,
      lucasU_two_mul_eq_lucasU_mul_lucasV, Int.natAbs_mul,
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr (hu m hm)) hv, Finsupp.add_apply, hv1]
    exact congrArg (· + 1) ih

private lemma gcd_chain_dvd (hn : 0 < n) (k : ℕ) :
    Nat.gcd n (12 * 2 ^ k) ∣ 12 * 2 ^ n.factorization 2 := by
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hn.ne') (by positivity)).mp
  intro p
  rw [Nat.factorization_gcd hn.ne' (by positivity), Finsupp.inf_apply,
    Nat.factorization_mul (by decide) (by positivity), Nat.factorization_mul (by decide)
      (by positivity), Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Nat.prime_two.factorization_pow]
  by_cases h : 2 = p
  · subst p; simp
  · simp [h]

/-- Suppose `P,Q` are coprime Lucas parameters with `Q ≠ 0` and `U j ≠ 0` for every
positive `j`. For any prime `p` and `n > 0`, its exponent in `U n` is at most the sum
of its exponents in `U 12`, in the term at its rank of appearance, and in `n`. -/
public theorem exponent_bound (hu : ∀ j : ℕ, 0 < j → lucasU L j ≠ 0)
    (hcop : Int.gcd L.p L.q = 1) (hp : p.Prime) (hn : 0 < n) :
    (lucasU L n).natAbs.factorization p ≤ (lucasU L 12).natAbs.factorization p +
      (lucasU L (lucasRankOfAppearance L p)).natAbs.factorization p + n.factorization p := by
  by_cases hd : p ∣ (lucasU L n).natAbs
  · have hq : ¬ (p : ℤ) ∣ L.q := fun h ↦
      (lucasRankOfAppearance_properties L).2.2.2.2.2.2.2.2.1 hcop p hp h n hn
        (Int.natCast_dvd.mpr hd)
    by_cases h2 : p = 2
    · subst p
      have he := two_chain hu hcop (by simpa using hq)
      let k := (lucasU L n).natAbs.factorization 2
      have hiff (i : ℕ) (hi : 0 < i) :=
        rank_pow_dvd_iff_le_exponent hp hq hi (hu i hi) k
      have hd₁ := (hiff n hn).mpr le_rfl
      have hd₂ := (hiff (12 * 2 ^ k) (by positivity)).mpr (by rw [he]; omega)
      have hle := (hiff _ (by positivity)).mp ((Nat.dvd_gcd hd₁ hd₂).trans (gcd_chain_dvd hn k))
      rw [he] at hle
      exact hle.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    · exact (odd_rank_bound hu hp h2 hq hn hd).2.trans (by omega)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _

end MetaMathlibExt.Somer
