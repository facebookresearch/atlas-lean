/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqBasicMembers
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqNormBetaGammaPrimeFactor
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqOddMemIntegerGroupDeterminantsC4Sq
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqParity
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductTwoPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Even integer group determinants of `C₄ × C₄`

Every even determinant is divisible by `2^15`. If the quotient is odd, it has a positive
prime factor congruent to `5` modulo `8`.
-/

namespace MetaMathlibExt

open Matrix

private theorem even_pair_sums (a : Fin 4 × Fin 4 → ℤ)
    (h₀ : c4SqB a 0 + c4SqB a 2 ≡ 0 [ZMOD 2]) (h₁ : c4SqB a 1 + c4SqB a 3 ≡ 0 [ZMOD 2]) :
    let b := c4SqB a
    let c := c4SqC a
    let D := circulantDetFour b * circulantDetFour c
    let N := (c4SqBeta a).norm * (c4SqGamma a).norm
    2 ^ 16 ∣ D * N ∨ ∃ p ∈ primesFiveModEight, ∃ m : ℤ, D * N = 2 ^ 15 * p * (2 * m + 1) := by
  intro b c D N
  have hD := c4Sq_circulantDetFour_product_two_power a
  have hN := (c4Sq_norm_beta_gamma_two_power a).1 h₀ h₁
  have hQ := c4Sq_cross_sum_mod_four_of_two_power a
  have h₀₂ : b 0 ≡ b 2 [ZMOD 2] := by simp only [b, Int.ModEq] at h₀ ⊢; omega
  have h₁₃ : b 1 ≡ b 3 [ZMOD 2] := by simp only [b, Int.ModEq] at h₁ ⊢; omega
  -- At the lower powers of D, the two row totals agree modulo four, forcing 2^8 ∣ N.
  have bounds : (2 ^ 8 ∣ D ∧ b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4]) ∨
      (2 ^ 11 ∣ D ∧ ((∃ t, D = 2 ^ 11 * (2 * t + 1)) → (∃ t, N = 2 ^ 4 * (2 * t + 1)) →
        b 0 * b 2 + b 1 * b 3 + c 0 * c 2 + c 1 * c 3 ≡ 2 [ZMOD 4])) := by
    by_cases h : b 0 ≡ b 1 [ZMOD 2]
    · have same (i : Fin 4) : b i ≡ b 0 [ZMOD 2] := by
        fin_cases i
        exacts [Int.ModEq.rfl, h.symm, h₀₂.symm, (h.trans h₁₃).symm]
      by_cases hs : b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧ c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4]
      · refine Or.inl ⟨?_, hs.1.trans hs.2.symm⟩
        obtain ⟨t, ht⟩ : ∃ t, D = 2 ^ 8 * (2 * t + 1) := by
          rcases Int.emod_two_eq_zero_or_one (b 0) with he | ho
          · exact (hD.1 fun i => (same i).trans he).1 hs
          · exact (hD.2.1 fun i => (same i).trans ho).1 hs
        exact ⟨_, ht⟩
      · rcases Int.emod_two_eq_zero_or_one (b 0) with he | ho
        · have hd : 2 ^ 12 ∣ D := (hD.1 fun i => (same i).trans he).2 hs
          refine Or.inr ⟨(pow_dvd_pow 2 (by decide : 11 ≤ 12)).trans hd, ?_⟩
          rintro ⟨t, ht⟩
          norm_num at hd ht
          omega
        · have hall : ∀ i, b i ≡ 1 [ZMOD 2] := fun i => (same i).trans ho
          exact Or.inr ⟨(hD.2.1 hall).2 hs, fun hd _ => hQ.1 hall hd⟩
    · have hd := hD.2.2.1 h₀₂ h₁₃ h
      by_cases hs : b 0 - b 2 ≡ 2 [ZMOD 4] ∧ b 1 - b 3 ≡ 2 [ZMOD 4] ∧
          c 0 - c 2 ≡ 2 [ZMOD 4] ∧ c 1 - c 3 ≡ 2 [ZMOD 4]
      · obtain ⟨t, ht⟩ := hd.1 hs
        refine Or.inl ⟨(pow_dvd_pow 2 (by decide : 8 ≤ 10)).trans ⟨_, ht⟩, ?_⟩
        have hbc : b 2 + b 3 ≡ c 2 + c 3 [ZMOD 2] := by
          simp only [b, c, c4SqB, c4SqC, Int.ModEq]
          omega
        simp only [Int.ModEq] at hs hbc ⊢
        omega
      · exact Or.inr ⟨hd.2 hs, hQ.2 h₀₂ h₁₃ h⟩
  rcases bounds with ⟨hd, hs⟩ | ⟨hd, hcross⟩
  · exact Or.inl (mul_dvd_mul hd (hN.2 hs))
  by_cases hs : b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4]
  · exact Or.inl (mul_dvd_mul ((pow_dvd_pow 2 (by decide : 8 ≤ 11)).trans hd) (hN.2 hs))
  have hn := hN.1 hs
  obtain ⟨k, hk⟩ := hd
  obtain ⟨t, ht | ht⟩ := Int.even_or_odd' k
  · obtain ⟨s, hs⟩ := hn
    have hd' : 2 ^ 12 ∣ D := ⟨t, by rw [hk, ht]; ring⟩
    exact Or.inl (mul_dvd_mul hd' (show 2 ^ 4 ∣ N from ⟨_, hs⟩))
  · rw [ht] at hk
    obtain ⟨p, hp, m, hm⟩ := c4Sq_norm_beta_gamma_prime_factor a h₀ h₁ hn (hcross ⟨t, hk⟩ hn)
    exact Or.inr ⟨p, hp, 2 * t * m + t + m, by dsimp only [N]; rw [hk, hm]; ring⟩

private theorem odd_pair_sums (a : Fin 4 × Fin 4 → ℤ)
    (h₀ : c4SqB a 0 + c4SqB a 2 ≡ 1 [ZMOD 2]) (h₁ : c4SqB a 1 + c4SqB a 3 ≡ 1 [ZMOD 2]) :
    let D := circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a)
    let N := (c4SqBeta a).norm * (c4SqGamma a).norm
    2 ^ 16 ∣ D * N ∨ ∃ p ∈ primesFiveModEight, ∃ m : ℤ, D * N = 2 ^ 15 * p * (2 * m + 1) := by
  intro D N
  let e := c4SqD a
  let x := (e 0 + e 2) * (e 5 + e 7) + (e 4 + e 6) * (e 1 + e 3)
  let y := (e 0 - e 2) * (e 1 - e 3) + (e 4 - e 6) * (e 5 - e 7)
  have hxy : x + y ≡ 1 [ZMOD 2] := by
    have hu : e 0 + e 2 + (e 4 + e 6) ≡ 1 [ZMOD 2] := by
      simp [e, c4SqD, c4SqB, Int.ModEq] at h₀ ⊢
      omega
    have hv : e 1 + e 3 + (e 5 + e 7) ≡ 1 [ZMOD 2] := by
      simp [e, c4SqD, c4SqB, Int.ModEq] at h₁ ⊢
      omega
    refine Int.ModEq.trans ?_ (hu.mul hv)
    exact Int.modEq_iff_dvd.mpr ⟨e 0 * e 3 + e 2 * e 1 + e 4 * e 7 + e 6 * e 5,
      by dsimp only [x, y]; ring⟩
  have he : Even (x * y) := by
    rw [Int.even_mul]
    exact (Int.even_or_odd x).imp_right (Int.odd_add.mp (Int.odd_iff.mpr hxy)).mp
  have hN := (c4Sq_norm_beta_gamma_two_power a).2 h₀ h₁
  have hD := (c4Sq_circulantDetFour_product_two_power a).2.2.2 h₀ h₁
  have hd : (∃ t, D = 2 ^ 8 * (2 * t + 1)) ∨ 2 ^ 9 ∣ D := by
    exact or_iff_not_imp_left.mpr fun h => hD.2 (mt hD.1 h)
  by_cases h : x * y ≡ 2 [ZMOD 4]
  · have hn := hN.1 h
    rcases hd with hd | hd
    · exact Or.inr (c4Sq_groupDet_factors_prime_factor a h₀ h₁ hd hn)
    · obtain ⟨s, hs⟩ := hn
      exact Or.inl (mul_dvd_mul hd (show 2 ^ 7 ∣ N from ⟨_, hs⟩))
  · have hzero : x * y ≡ 0 [ZMOD 4] := by
      rw [Int.even_iff] at he
      simp only [Int.ModEq] at h ⊢
      omega
    have hd' : 2 ^ 8 ∣ D := by
      rcases hd with ⟨t, ht⟩ | hd
      · exact ⟨_, ht⟩
      · exact (pow_dvd_pow 2 (by decide : 8 ≤ 9)).trans hd
    exact Or.inl (mul_dvd_mul hd' (hN.2 hzero))

/-- **Even integer group determinants of $C_4 \times C_4$.** Let $C_4$ be the cyclic group of
order $4$, $S(C_4^2)$ the set of integer group determinants of $C_4 \times C_4$ and $P$ the set
of positive primes $p \equiv -3 \pmod 8$, and let $z \in S(C_4^2)$. If $z$ is even, then
$2^{15} \mid z$. If $z = 2^{15}(2t + 1)$ for some integer $t$, then $z = 2^{15} p (2m + 1)$ for
some $p \in P$ and some integer $m$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 14 (`integers-2024-A30-lem-14`). -/
public theorem even_mem_integerGroupDeterminants_c4Sq {z : ℤ}
    (hz : z ∈ integerGroupDeterminants (Fin 4 × Fin 4)) :
    (2 ∣ z → 2 ^ 15 ∣ z) ∧
      ((∃ t : ℤ, z = 2 ^ 15 * (2 * t + 1)) →
        ∃ p ∈ primesFiveModEight, ∃ m : ℤ, z = 2 ^ 15 * p * (2 * m + 1)) := by
  have classify (he : 2 ∣ z) : 2 ^ 16 ∣ z ∨ ∃ p ∈ primesFiveModEight, ∃ m : ℤ,
      z = 2 ^ 15 * p * (2 * m + 1) := by
    obtain ⟨a, rfl⟩ := hz
    have hb := (c4Sq_groupDet_congr_mod_two a).1.symm.trans (Int.modEq_zero_iff_dvd.mpr he)
    have hpair : c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2] := by
      by_contra hn
      have h := c4Sq_circulantDetFour_product_mod_sixteen a hn
      have hd := dvd_mul_of_dvd_left (Int.modEq_zero_iff_dvd.mp hb) (circulantDetFour (c4SqC a))
      simp only [Int.ModEq] at h
      omega
    simp only [c4Sq_groupDet_factorization, mul_assoc _ (c4SqBeta a).norm]
    rcases Int.emod_two_eq_zero_or_one (c4SqB a 0 + c4SqB a 2) with h | h
    · exact even_pair_sums a h (hpair.symm.trans h)
    · exact odd_pair_sums a h (hpair.symm.trans h)
  constructor
  · intro he
    rcases classify he with hd | ⟨p, _, m, rfl⟩
    · exact (pow_dvd_pow 2 (by decide : 15 ≤ 16)).trans hd
    · exact ⟨p * (2 * m + 1), mul_assoc _ _ _⟩
  · rintro ⟨t, ht⟩
    norm_num at ht
    exact (classify (by omega)).resolve_left (by norm_num; omega)

end MetaMathlibExt
