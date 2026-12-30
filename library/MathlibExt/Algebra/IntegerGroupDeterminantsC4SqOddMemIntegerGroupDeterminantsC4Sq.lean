/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqBasicMembers
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen
import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour


/-!
# Odd integer group determinants of `C₄ × C₄`

Odd determinants belong to the ordinary family or the exceptional set.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 8.
-/

namespace MetaMathlibExt

open Matrix

public theorem c4Sq_groupDet_factorization (a : Fin 4 × Fin 4 → ℤ) :
    (circulant a).det = circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) *
      Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a) := by
  let f (k r : Fin 4) : ℂ := ∑ s : Fin 4, Complex.I ^ (k.val * s.val) * (a (r, s) : ℂ)
  have hf (k : Fin 4) : f k = ![f k 0, f k 1, f k 2, f k 3] := by
    funext i
    fin_cases i <;> rfl
  have h0 : f 0 = fun r => (c4SqB a r : ℂ) := by
    funext r
    simp [f, Fin.sum_univ_four, c4SqB]
    ring
  have h2 : f 2 = fun r => (c4SqC a r : ℂ) := by
    funext r
    norm_num [f, Fin.sum_univ_four, c4SqC]
    ring
  have h1 : f 1 = fun r => (c4SqAlpha a r : ℂ) := by
    funext r
    fin_cases r <;> norm_num [f, Fin.sum_univ_four, c4SqAlpha, c4SqD,
      GaussianInt.toComplex_def] <;> ring
  have h3 : f 3 = fun r => star (c4SqAlpha a r : ℂ) := by
    funext r
    fin_cases r <;> norm_num [f, Fin.sum_univ_four, c4SqAlpha, c4SqD,
      GaussianInt.toComplex_def] <;> ring
  have h13 : circulantDetFour (f 1) * circulantDetFour (f 3) =
      (Zsqrtd.norm (c4SqBeta a) : ℂ) * (Zsqrtd.norm (c4SqGamma a) : ℂ) := by
    rw [hf 1, hf 3, circulantDetFour_eq, circulantDetFour_eq]
    simp only [h1, h3, c4SqBeta, c4SqGamma, GaussianInt.intCast_complex_norm,
      map_sub, map_add, map_pow]
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [map_sub, map_add, map_pow, starRingEnd_apply]
    ring
  apply Int.cast_injective (α := ℂ)
  change Int.castRingHom ℂ (circulant a).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant,
    c4Sq_groupDet_eq_prod_circulantDetFour]
  change (∏ k : Fin 4, circulantDetFour (f k)) = _
  rw [Fin.prod_univ_four]
  calc
    _ = circulantDetFour (f 0) * circulantDetFour (f 2) *
        (circulantDetFour (f 1) * circulantDetFour (f 3)) := by ring
    _ = _ := by
      rw [h13, h0, h2]
      simp only [Int.cast_mul, circulantDetFour, Int.cast_det, Matrix.map_circulant]
      ring

private theorem odd_difference_of_squares_mod_eight (s t : ℤ)
    (h : Odd (s ^ 2 - 4 * t ^ 2)) :
    s ^ 2 - 4 * t ^ 2 ≡ 1 [ZMOD 8] ∨ s ^ 2 - 4 * t ^ 2 ≡ -3 [ZMOD 8] := by
  have hs : Odd s := by
    rw [Int.odd_iff, Int.sub_emod, Int.mul_emod, Int.sq_emod_two] at h
    apply Int.odd_iff.mpr
    norm_num at h
    omega
  have hsq : s ^ 2 ≡ 1 [ZMOD 8] := by
    apply Int.modEq_iff_dvd.mpr
    simpa only [neg_sub] using dvd_neg.mpr (Int.eight_dvd_sq_sub_one_of_odd hs)
  have ht : t ^ 2 ≡ t % 2 [ZMOD 2] := by
    change t ^ 2 % 2 = (t % 2) % 2
    rw [Int.sq_emod_two, Int.emod_emod]
  have hst := hsq.sub (ht.mul_left' (c := 4))
  rcases Int.emod_two_eq_zero_or_one t with ht | ht
  · exact Or.inl (by simpa only [ht, mul_zero, sub_zero] using hst)
  · exact Or.inr (by simpa [ht] using hst)

@[expose] public section

/-- **The exceptional set $A$ for $C_4^2$.** Let $P$ be the set of positive primes
$p \equiv 5 \pmod 8$. The set $A \subseteq \mathbb{Z}$ consists of all products
$(8k - 3)(8l - 3)(8m - 3)(8n - 3)$ with $k, l, m, n \in \mathbb{Z}$ such that $8l - 3$,
$8m - 3$ and $8n - 3$ lie in $P$ and $k + l \not\equiv m + n \pmod 2$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Theorem 1 (definition of `A`). -/
public def c4SqExceptionalSet : Set ℤ :=
  {z | ∃ k l m n : ℤ, 8 * l - 3 ∈ primesFiveModEight ∧ 8 * m - 3 ∈ primesFiveModEight ∧
    8 * n - 3 ∈ primesFiveModEight ∧ ¬ k + l ≡ m + n [ZMOD 2] ∧
    z = (8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3)}

/-- **The exceptional set $A$ contains $1625$.** Let $P$ be the set of positive primes
$p \equiv -3 \pmod 8$ and $A$ the set of products $(8k-3)(8l-3)(8m-3)(8n-3)$ with
$k, l, m, n \in \mathbb{Z}$, $8l-3, 8m-3, 8n-3 \in P$ and $k + l \not\equiv m + n \pmod 2$.
Then $1625 \in A$: take $k = l = m = 1$ and $n = 2$, so that $1625 = 5 \cdot 5 \cdot 5 \cdot 13$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Theorem 1 (definition of `A`). -/
public theorem mem_c4SqExceptionalSet_1625 : (1625 : ℤ) ∈ c4SqExceptionalSet :=
  ⟨1, 1, 1, 2, five_thirteen_mem_primesFiveModEight.1, five_thirteen_mem_primesFiveModEight.1,
    five_thirteen_mem_primesFiveModEight.2, by decide, by norm_num⟩

/-- **Odd integer group determinants of $C_4 \times C_4$.** Let $C_4$ be the cyclic group of
order $4$, $S(C_4^2)$ the set of integer group determinants of $C_4 \times C_4$ and $P$ the set
of positive primes $p \equiv -3 \pmod 8$, and let $A$ be the set of products
$(8k-3)(8l-3)(8m-3)(8n-3)$ with $k, l, m, n \in \mathbb{Z}$, $8l-3, 8m-3, 8n-3 \in P$ and
$k + l \not\equiv m + n \pmod 2$. Every odd $z \in S(C_4^2)$ is of the form $16m + 1$ for some
integer $m$ or lies in $A$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 8 (`integers-2024-A30-lem-8`). -/
public theorem odd_mem_integerGroupDeterminants_c4Sq {z : ℤ}
    (hz : z ∈ integerGroupDeterminants (Fin 4 × Fin 4)) (hodd : Odd z) :
    (∃ m : ℤ, z = 16 * m + 1) ∨ z ∈ c4SqExceptionalSet := by
  obtain ⟨a, rfl⟩ := hz
  change Odd (circulant a).det at hodd
  have hfactor := c4Sq_groupDet_factorization a
  have hparts : Odd (circulantDetFour (c4SqB a)) ∧ Odd (circulantDetFour (c4SqC a)) ∧
      Odd (Zsqrtd.norm (c4SqBeta a)) ∧ Odd (Zsqrtd.norm (c4SqGamma a)) := by
    rw [hfactor] at hodd
    simpa only [Int.odd_mul, and_assoc] using hodd
  have hpair : ¬ c4SqB a 0 + c4SqB a 2 ≡ c4SqB a 1 + c4SqB a 3 [ZMOD 2] := by
    have hv : c4SqB a = ![c4SqB a 0, c4SqB a 1, c4SqB a 2, c4SqB a 3] := by
      funext i
      fin_cases i <;> rfl
    have hb := hparts.1
    rw [hv, circulantDetFour_eq] at hb
    have hp := Int.odd_iff.mp (Int.Odd.of_mul_left hb)
    rw [Int.sub_emod, Int.sq_emod_two, Int.sq_emod_two] at hp
    change _ % 2 ≠ _ % 2
    omega
  let Q := c4SqB a 0 * c4SqB a 2 + c4SqB a 1 * c4SqB a 3 +
    c4SqC a 0 * c4SqC a 2 + c4SqC a 1 * c4SqC a 3
  have hQ : Q ≡ 0 [ZMOD 4] ∨ Q ≡ 2 [ZMOD 4] := by
    have hcross := ((c4SqD_cross_terms_mod_four a).1).of_dvd (by decide : (2 : ℤ) ∣ 4)
    have heven : Q ≡ 0 [ZMOD 2] := hcross.symm.trans (by simp [Int.ModEq])
    change Q % 4 = 0 % 4 ∨ Q % 4 = 2 % 4
    change Q % 2 = 0 % 2 at heven
    omega
  have hβodd := hparts.2.2.1
  have hβeq := (c4Sq_norm_beta_gamma_eq_sq_sub a).1
  rw [hβeq] at hβodd
  have hβcases : Zsqrtd.norm (c4SqBeta a) ≡ 1 [ZMOD 8] ∨
      Zsqrtd.norm (c4SqBeta a) ≡ -3 [ZMOD 8] := by
    rw [hβeq]
    exact odd_difference_of_squares_mod_eight _ _ hβodd
  rcases hβcases with hβ | hβ
  · left
    change ∃ m : ℤ, (circulant a).det = 16 * m + 1
    have hd := c4Sq_circulantDetFour_product_mod_sixteen a hpair
    have hdiff := c4Sq_norm_beta_sub_norm_gamma_mod_sixteen a hpair
    have hcalc (q r : ℤ) (hq : Q ≡ q [ZMOD 4])
        (hr : Zsqrtd.norm (c4SqBeta a) ≡ r [ZMOD 16]) :
        (circulant a).det ≡ (1 - 4 * q) * r * (r - 4 * q) [ZMOD 16] := by
      have h4 := hq.mul_left' (c := 4)
      have hD := hd.trans (Int.ModEq.rfl.sub h4)
      have hC := hr.sub (hdiff.trans h4)
      simp only [sub_sub_cancel] at hC
      rw [hfactor]
      exact (hD.mul hr).mul hC
    have hb16 : Zsqrtd.norm (c4SqBeta a) ≡ 1 [ZMOD 16] ∨
        Zsqrtd.norm (c4SqBeta a) ≡ 9 [ZMOD 16] := by
      simp only [Int.ModEq] at hβ ⊢
      omega
    have hz16 : (circulant a).det ≡ 1 [ZMOD 16] := by
      rcases hQ with hQ | hQ <;> rcases hb16 with hb | hb
      · exact (hcalc 0 1 hQ hb).trans (by decide)
      · exact (hcalc 0 9 hQ hb).trans (by decide)
      · exact (hcalc 2 1 hQ hb).trans (by decide)
      · exact (hcalc 2 9 hQ hb).trans (by decide)
    obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp hz16.symm
    exact ⟨m, by omega⟩
  · right
    have hd := c4Sq_circulantDetFour_product_prime_factor a hpair hβ
    have hn := c4Sq_norm_beta_gamma_prime_factors a hpair hβ
    have assemble (k l j m n : ℤ) (hl : 8 * l - 3 ∈ primesFiveModEight)
        (hm : 8 * m - 3 ∈ primesFiveModEight) (hn : 8 * n - 3 ∈ primesFiveModEight)
        (hp : ¬ k + l + j ≡ m + n [ZMOD 2])
        (hD : circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) =
          (8 * k - 3) * (8 * l - 3))
        (hN : Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a) =
          (8 * j + 1) * (8 * m - 3) * (8 * n - 3)) :
        (circulant a).det ∈ c4SqExceptionalSet := by
      refine ⟨8 * k * j + k - 3 * j, l, m, n, hl, hm, hn, ?_, ?_⟩
      · have heq : 8 * k * j + k - 3 * j + l ≡ k + l + j [ZMOD 2] := by
          change (8 * k * j + k - 3 * j + l) % 2 = (k + l + j) % 2
          rw [show 8 * k * j = 2 * (4 * k * j) by ring]
          omega
        exact fun h => hp (heq.symm.trans h)
      · calc
          (circulant a).det =
              (circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a)) *
                (Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)) := by
            rw [hfactor]
            ring
          _ = _ := by rw [hD, hN]; ring
    rcases hQ with hQ | hQ
    · obtain ⟨k, l, hl, hkl, hD⟩ := hd.1 hQ
      obtain ⟨j, m, n, hm, hn, hj, hN⟩ := hn.1 hQ
      apply assemble k l j m n hl hm hn _ hD hN
      simp only [Int.ModEq] at hkl hj ⊢
      omega
    · obtain ⟨k, l, hl, hkl, hD⟩ := hd.2 hQ
      obtain ⟨j, m, n, hm, hn, hj, hN⟩ := hn.2 hQ
      apply assemble k l j m n hl hm hn _ hD hN
      simp only [Int.ModEq] at hkl hj ⊢
      omega

end

end MetaMathlibExt
