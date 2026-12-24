/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import MathlibExt.Algebra.CirculantDetFourParityValuations
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFour
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFourCongruences
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductTwoPower
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqParity
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqBasicMembers
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqOddMemIntegerGroupDeterminantsC4Sq
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqNormBetaGammaPrimeFactor
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsTwoPowFifteen
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqIntegerGroupDeterminantsFourFactorMembers

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Integer group determinants of `C₄ × C₄`

This file proves `MetaMathlibExt.integerGroupDeterminants_c4Sq`.
-/

namespace MetaMathlibExt

open Matrix

section Helpers

private theorem detFour_apply {R : Type*} [CommRing R] (v : Fin 4 → R) :
    circulantDetFour v =
      ((v 0 + v 2) ^ 2 - (v 1 + v 3) ^ 2) * ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2) := by
  have hv : ![v 0, v 1, v 2, v 3] = v := by
    funext i
    fin_cases i <;> rfl
  exact hv ▸ circulantDetFour_eq (v 0) (v 1) (v 2) (v 3)

private theorem detFour_alpha (a : Fin 4 × Fin 4 → ℤ) :
    circulantDetFour (fun i => (c4SqAlpha a i : ℂ)) =
      (c4SqBeta a : ℂ) * (c4SqGamma a : ℂ) := by
  simp only [detFour_apply, c4SqBeta, c4SqGamma, map_add, map_sub, map_pow]

private theorem det_factorization (a : Fin 4 × Fin 4 → ℤ) :
    (circulant a).det = (circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a)) *
      (Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)) := by
  let F (j r : Fin 4) := ∑ s : Fin 4, Complex.I ^ (j.val * s.val) * (a (r, s) : ℂ)
  have hb (r : Fin 4) : F 0 r = (c4SqB a r : ℂ) := by
    simp [F, Fin.sum_univ_four, c4SqB_apply]
  have hc (r : Fin 4) : F 2 r = (c4SqC a r : ℂ) := by
    norm_num [F, Fin.sum_univ_four, c4SqC_apply]
    ring
  have ha (r : Fin 4) : F 1 r = (c4SqAlpha a r : ℂ) := by
    fin_cases r <;> norm_num [F, Fin.sum_univ_four, c4SqAlpha, c4SqD_eq,
      GaussianInt.toComplex_def] <;> ring
  have hs (r : Fin 4) : F 3 r = star (F 1 r) := by
    norm_num [F, Fin.sum_univ_four]
  have hconj : circulantDetFour (F 3) = star (circulantDetFour (F 1)) := by
    simp only [detFour_apply, hs, star_mul, star_add, star_sub, star_pow]
    exact mul_comm _ _
  apply Int.cast_injective (α := ℂ)
  change Int.castRingHom ℂ (circulant a).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant,
    c4Sq_groupDet_eq_prod_circulantDetFour]
  change (∏ j : Fin 4, circulantDetFour (F j)) = _
  rw [Fin.prod_univ_four, hconj, funext hb, funext hc, funext ha, detFour_alpha]
  simp only [Int.cast_mul, GaussianInt.intCast_complex_norm,
    ← Complex.mul_conj, star_mul, starRingEnd_apply]
  simp only [circulantDetFour, Int.cast_det, Matrix.map_circulant]
  ring

private theorem detFour_mod_two (v : Fin 4 → ℤ) :
    circulantDetFour v ≡ (v 0 + v 2) + (v 1 + v 3) [ZMOD 2] := by
  have h : ∀ x y s t : ZMod 2, ((x + s) ^ 2 - (y + t) ^ 2) *
      ((x - s) ^ 2 + (y - t) ^ 2) = (x + s) + (y + t) := by decide
  rw [detFour_apply]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  push_cast
  exact h _ _ _ _

private theorem mul_dvd_pow_sixteen {x y : ℤ} (i j : ℕ)
    (hx : (2 : ℤ) ^ i ∣ x) (hy : (2 : ℤ) ^ j ∣ y) (hij : 16 ≤ i + j) :
    (2 : ℤ) ^ 16 ∣ x * y := by
  exact (pow_dvd_pow 2 hij).trans (by rw [pow_add]; exact mul_dvd_mul hx hy)

private theorem dvd_or_exact {x : ℤ} (i : ℕ) (hx : (2 : ℤ) ^ i ∣ x) :
    (2 : ℤ) ^ (i + 1) ∣ x ∨ ∃ t : ℤ, x = 2 ^ i * (2 * t + 1) := by
  obtain ⟨q, rfl⟩ := hx
  by_cases h : q % 2 = 0
  · left
    rw [pow_succ]
    exact mul_dvd_mul_left _ (Int.dvd_iff_emod_eq_zero.mpr h)
  · right
    exact ⟨q / 2, congrArg _ (by omega)⟩

private theorem even_det_cases (a : Fin 4 × Fin 4 → ℤ) (h : ¬ Odd (circulant a).det) :
    (∃ p ∈ primesFiveModEight, ∃ m : ℤ, (circulant a).det = 2 ^ 15 * p * (2 * m + 1)) ∨
      (2 : ℤ) ^ 16 ∣ (circulant a).det := by
  let b := c4SqB a
  let c := c4SqC a
  let e := c4SqD a
  let D := circulantDetFour b * circulantDetFour c
  let N := Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)
  have hpar := (c4Sq_groupDet_congr_mod_two a).1.trans (detFour_mod_two b)
  have hp : b 0 + b 2 ≡ b 1 + b 3 [ZMOD 2] := by
    rw [Int.odd_iff] at h
    simp only [Int.ModEq] at hpar ⊢
    omega
  have hbc (i : Fin 4) : b i ≡ c i [ZMOD 2] := by
    simp only [b, c, c4SqB_apply, c4SqC_apply, Int.ModEq]
    omega
  rw [show (circulant a).det = D * N from det_factorization a]
  obtain ⟨hDe, hDo, hDa, hDp⟩ := c4Sq_circulantDetFour_product_two_power a
  obtain ⟨hNe, hNo⟩ := c4Sq_norm_beta_gamma_two_power a
  by_cases h₀ : b 0 + b 2 ≡ 0 [ZMOD 2]
  · have h₁ := hp.symm.trans h₀
    have he₀ : b 0 ≡ b 2 [ZMOD 2] := by
      simp only [Int.ModEq] at h₀ ⊢
      omega
    have he₁ : b 1 ≡ b 3 [ZMOD 2] := by
      simp only [Int.ModEq] at h₁ ⊢
      omega
    have uniform {r : ℤ} (h01 : b 0 ≡ b 1 [ZMOD 2]) (hr : b 0 ≡ r [ZMOD 2])
        (i : Fin 4) : b i ≡ r [ZMOD 2] := by
      fin_cases i
      · exact hr
      · exact h01.symm.trans hr
      · exact he₀.symm.trans hr
      · exact he₁.symm.trans (h01.symm.trans hr)
    have hprime (hd : ∃ t : ℤ, D = 2 ^ 11 * (2 * t + 1))
        (hn : ∃ t : ℤ, N = 2 ^ 4 * (2 * t + 1))
        (hq : b 0 * b 2 + b 1 * b 3 + c 0 * c 2 + c 1 * c 3 ≡ 2 [ZMOD 4]) :
        ∃ p ∈ primesFiveModEight, ∃ m : ℤ, D * N = 2 ^ 15 * p * (2 * m + 1) := by
      obtain ⟨s, hs⟩ := hd
      obtain ⟨p, hp', t, ht⟩ := c4Sq_norm_beta_gamma_prime_factor a h₀ h₁ hn hq
      exact ⟨p, hp', 2 * s * t + s + t, by rw [hs, show N = _ from ht]; ring⟩
    -- The row sums modulo four determine whether the norm product has exact valuation four.
    by_cases hsum : b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4]
    · have hn : (2 : ℤ) ^ 8 ∣ N := (hNe h₀ h₁).2 hsum
      have hd : (2 : ℤ) ^ 8 ∣ D := by
        by_cases h01 : b 0 ≡ b 1 [ZMOD 2]
        · by_cases h0e : b 0 ≡ 0 [ZMOD 2]
          · have hall := uniform h01 h0e
            by_cases hs : b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4]
            · obtain ⟨t, ht⟩ := (hDe hall).1 ⟨hs, hsum.symm.trans hs⟩
              exact ⟨2 * t + 1, ht⟩
            · exact (pow_dvd_pow 2 (by decide : 8 ≤ 12)).trans ((hDe hall).2 (fun hh => hs hh.1))
          · have h0o : b 0 ≡ 1 [ZMOD 2] := by
              simp only [Int.ModEq] at h0e ⊢
              omega
            have hall := uniform h01 h0o
            by_cases hs : b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4]
            · obtain ⟨t, ht⟩ := (hDo hall).1 ⟨hs, hsum.symm.trans hs⟩
              exact ⟨2 * t + 1, ht⟩
            · exact (pow_dvd_pow 2 (by decide : 8 ≤ 11)).trans ((hDo hall).2 (fun hh => hs hh.1))
        · by_cases hs : b 0 - b 2 ≡ 2 [ZMOD 4] ∧ b 1 - b 3 ≡ 2 [ZMOD 4] ∧
              c 0 - c 2 ≡ 2 [ZMOD 4] ∧ c 1 - c 3 ≡ 2 [ZMOD 4]
          · obtain ⟨t, ht⟩ := (hDa he₀ he₁ h01).1 hs
            exact (pow_dvd_pow 2 (by decide : 8 ≤ 10)).trans ⟨2 * t + 1, ht⟩
          · exact (pow_dvd_pow 2 (by decide : 8 ≤ 11)).trans ((hDa he₀ he₁ h01).2 hs)
      exact Or.inr (mul_dvd_pow_sixteen 8 8 hd hn (by decide))
    · have hn := (hNe h₀ h₁).1 hsum
      have hn4 : (2 : ℤ) ^ 4 ∣ N := by
        obtain ⟨t, ht⟩ := hn
        exact ⟨2 * t + 1, ht⟩
      have hs : ¬ (b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧
          c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4]) := fun hh => hsum (hh.1.trans hh.2.symm)
      by_cases h01 : b 0 ≡ b 1 [ZMOD 2]
      · by_cases h0e : b 0 ≡ 0 [ZMOD 2]
        · have hall := uniform h01 h0e
          exact Or.inr (mul_dvd_pow_sixteen 12 4 ((hDe hall).2 hs) hn4 (by decide))
        · have h0o : b 0 ≡ 1 [ZMOD 2] := by
            simp only [Int.ModEq] at h0e ⊢
            omega
          have hall := uniform h01 h0o
          rcases dvd_or_exact 11 ((hDo hall).2 hs) with hd | hd
          · exact Or.inr (mul_dvd_pow_sixteen 12 4 hd hn4 (by decide))
          · exact Or.inl (hprime hd hn ((c4Sq_cross_sum_mod_four_of_two_power a).1 hall hd))
      · have hdiff : ¬ (b 0 - b 2 ≡ 2 [ZMOD 4] ∧ b 1 - b 3 ≡ 2 [ZMOD 4] ∧
            c 0 - c 2 ≡ 2 [ZMOD 4] ∧ c 1 - c 3 ≡ 2 [ZMOD 4]) := by
          intro ⟨h02, h13, hc02, hc13⟩
          have hb0 := hbc 0
          have hb1 := hbc 1
          simp only [Int.ModEq] at h02 h13 hc02 hc13 hb0 hb1 hsum
          omega
        rcases dvd_or_exact 11 ((hDa he₀ he₁ h01).2 hdiff) with hd | hd
        · exact Or.inr (mul_dvd_pow_sixteen 12 4 hd hn4 (by decide))
        · exact Or.inl (hprime hd hn
            ((c4Sq_cross_sum_mod_four_of_two_power a).2 he₀ he₁ h01 hd hn))
  · have h₀' : b 0 + b 2 ≡ 1 [ZMOD 2] := by
      simp only [Int.ModEq] at h₀ ⊢
      omega
    have h₁ := hp.symm.trans h₀'
    let u := e 0 + e 2
    let v := e 4 + e 6
    let s := e 1 + e 3
    let t := e 5 + e 7
    let d := (u * t + v * s) *
      ((e 0 - e 2) * (e 1 - e 3) + (e 4 - e 6) * (e 5 - e 7))
    have hd : d ≡ 2 [ZMOD 4] ∨ d ≡ 0 [ZMOD 4] := by
      have h₂ : u + v ≡ 1 [ZMOD 2] := by
        simp only [b, c4SqB_apply, Int.ModEq] at h₀'
        simp [u, v, e, c4SqD_eq, Int.ModEq]
        omega
      have h₃ : s + t ≡ 1 [ZMOD 2] := by
        simp only [b, c4SqB_apply, Int.ModEq] at h₁
        simp [s, t, e, c4SqD_eq, Int.ModEq]
        omega
      have hz : ∀ w x y z : ZMod 2, w + x = 1 → y + z = 1 →
          (w * z + x * y) * (w * y + x * z) = 0 := by decide
      have hzero : d ≡ 0 [ZMOD 2] := by
        apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
        simp only [d, u, v, s, t, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_zero,
          ZModModule.sub_eq_add]
        exact hz _ _ _ _ (by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 2).mpr h₂)
          (by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 2).mpr h₃)
      simp only [Int.ModEq] at hzero ⊢
      omega
    let P := (b 0 + b 2) * (b 1 + b 3)
    let Q := (c 0 + c 2) * (c 1 + c 3)
    by_cases hD : (P ≡ 3 [ZMOD 8] ∨ P ≡ -3 [ZMOD 8]) ∧
        (Q ≡ 3 [ZMOD 8] ∨ Q ≡ -3 [ZMOD 8])
    · have hd8 := (hDp h₀' h₁).1 hD
      rcases hd with hd | hd
      · exact Or.inl (c4Sq_groupDet_factors_prime_factor a h₀' h₁ hd8 ((hNo h₀' h₁).1 hd))
      · obtain ⟨k, hk⟩ := hd8
        exact Or.inr (mul_dvd_pow_sixteen 8 8 ⟨2 * k + 1, hk⟩ ((hNo h₀' h₁).2 hd) (by decide))
    · have hd9 := (hDp h₀' h₁).2 hD
      rcases hd with hd | hd
      · obtain ⟨k, hk⟩ := (hNo h₀' h₁).1 hd
        exact Or.inr (mul_dvd_pow_sixteen 9 7 hd9 ⟨2 * k + 1, hk⟩ (by decide))
      · exact Or.inr (mul_dvd_pow_sixteen 9 8 hd9 ((hNo h₀' h₁).2 hd) (by decide))

private theorem square_with_residue (x r : ℤ)
    (hx : x % 8 = r % 8 ∨ x % 8 = (-r) % 8) :
    ∃ u : ℤ, (8 * u + r) ^ 2 = x ^ 2 := by
  rcases hx with hx | hx
  · exact ⟨(x - r) / 8, by rw [show 8 * ((x - r) / 8) + r = x by omega]⟩
  · exact ⟨(-x - r) / 8, by rw [show 8 * ((-x - r) / 8) + r = -x by omega, neg_sq]⟩

private theorem prime_coordinates (p r s : ℤ) (hp : p ∈ primesFiveModEight)
    (hr : r = 1 ∨ r = -1 ∨ r = 3 ∨ r = -3) (hs : s = 2 ∨ s = -2)
    (hmod : p % 16 = (r ^ 2 + s ^ 2) % 16) :
    ∃ u v : ℤ, (8 * u + r) ^ 2 + (8 * v + s) ^ 2 = p := by
  have hpabs : (p.natAbs : ℤ) = p := by rw [Int.natCast_natAbs, abs_of_pos hp.1]
  have : Fact p.natAbs.Prime := ⟨Int.prime_iff_natAbs_prime.mp hp.2.1⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p.natAbs) (by have := hp.2.2; omega)
  have hsum : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by
    rw [← hpabs]
    exact_mod_cast hab
  have hcases : ∀ x y : ZMod 16, x ^ 2 + y ^ 2 = (r : ZMod 16) ^ 2 + (s : ZMod 16) ^ 2 →
      let hasResidue (x : ZMod 16) (d : ℤ) :=
        (x.val : ℤ) % 8 = d % 8 ∨ (x.val : ℤ) % 8 = (-d) % 8
      (hasResidue x r ∧ hasResidue y s) ∨ (hasResidue y r ∧ hasResidue x s) := by
    rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> decide
  have heq : ((a : ℤ) : ZMod 16) ^ 2 + ((b : ℤ) : ZMod 16) ^ 2 =
      (r : ZMod 16) ^ 2 + (s : ZMod 16) ^ 2 := by
    have h : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) % 16 = (r ^ 2 + s ^ 2) % 16 := by
      rw [hsum, hmod]
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 16).mpr h
  have hval (x : ℤ) : ((x : ZMod 16).val : ℤ) % 8 = x % 8 := by
    have := ZMod.val_intCast (n := 16) x
    omega
  have hc := hcases _ _ heq
  dsimp only at hc
  rw [hval, hval] at hc
  rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · obtain ⟨u, hu⟩ := square_with_residue _ _ ha
    obtain ⟨v, hv⟩ := square_with_residue _ _ hb
    exact ⟨u, v, by rw [hu, hv, hsum]⟩
  · obtain ⟨u, hu⟩ := square_with_residue _ _ hb
    obtain ⟨v, hv⟩ := square_with_residue _ _ ha
    exact ⟨u, v, by rw [hu, hv, add_comm, hsum]⟩

-- The shifts affect the three conjugate pairs carrying the prime factors.
private def exceptionalCoefficients (t : Fin 4) (k u v w x y z : ℤ)
    (p : Fin 4 × Fin 4) : ℤ :=
  k + ![![![1, 0, 1, 1], ![1, 1, 1, 1], ![2, 1, 0, 1], ![1, 0, 0, 1]],
    ![![1, 1, 1, 0], ![1, 1, 1, 1], ![1, 1, 1, 1], ![0, 1, 1, 0]],
    ![![1, 1, 1, 0], ![1, 1, 0, 0], ![1, 0, -1, 0], ![0, 0, 0, 0]],
    ![![1, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]] t p.1 p.2 +
    ![u, -v, -u, v] p.1 + ![w, -x, -w, x] p.2 + ![y, -z, -y, z] (p.1 + p.2)

private theorem exceptional_witness (t : Fin 4) (k u v w x y z : ℤ) :
    (16 * k + ![13, 13, 5, 5] t) *
      ((8 * u + ![-1, -1, 3, 3] t) ^ 2 + (8 * v - 2) ^ 2) *
      ((8 * w + ![3, -1, 3, -1] t) ^ 2 + (8 * x + ![2, -2, -2, 2] t) ^ 2) *
      ((8 * y + ![-3, 1, -3, 1] t) ^ 2 + (8 * z + ![2, -2, -2, 2] t) ^ 2) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) := by
  let a := exceptionalCoefficients t k u v w x y z
  refine ⟨a, ?_⟩
  change (circulant a).det = _
  rw [det_factorization, (c4Sq_norm_beta_gamma_eq a).1, (c4Sq_norm_beta_gamma_eq a).2,
    detFour_apply, detFour_apply]
  fin_cases t <;> norm_num [a, exceptionalCoefficients, c4SqB_apply, c4SqC_apply, c4SqD_eq] <;>
    ring

private theorem exceptional_prime_product (t : Fin 4) (k p q r : ℤ)
    (hp : p ∈ primesFiveModEight) (hq : q ∈ primesFiveModEight) (hr : r ∈ primesFiveModEight)
    (hp16 : p % 16 = ![5, 5, 13, 13] t)
    (hq16 : q % 16 = ![13, 5, 13, 5] t)
    (hr16 : r % 16 = ![13, 5, 13, 5] t) :
    (16 * k + ![13, 13, 5, 5] t) * p * q * r ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  obtain ⟨u, v, huv⟩ := prime_coordinates p (![-1, -1, 3, 3] t) (-2) hp
    (by fin_cases t <;> decide) (Or.inr rfl) (by rw [hp16]; fin_cases t <;> decide)
  obtain ⟨w, x, hwx⟩ := prime_coordinates q (![3, -1, 3, -1] t) (![2, -2, -2, 2] t) hq
    (by fin_cases t <;> decide) (by fin_cases t <;> decide) (by rw [hq16]; fin_cases t <;> decide)
  obtain ⟨y, z, hyz⟩ := prime_coordinates r (![-3, 1, -3, 1] t) (![2, -2, -2, 2] t) hr
    (by fin_cases t <;> decide) (by fin_cases t <;> decide) (by rw [hr16]; fin_cases t <;> decide)
  have hv : 8 * v - 2 = 8 * v + -2 := sub_eq_add_neg _ _
  rw [← huv, ← hwx, ← hyz, ← hv]
  exact exceptional_witness t k u v w x y z

private theorem exceptional_paired (k l m n : ℤ)
    (hl : 8 * l - 3 ∈ primesFiveModEight) (hm : 8 * m - 3 ∈ primesFiveModEight)
    (hn : 8 * n - 3 ∈ primesFiveModEight) (hkl : (k + l) % 2 = 1) (hmn : m % 2 = n % 2) :
    (8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3) ∈
      integerGroupDeterminants (Fin 4 × Fin 4) := by
  by_cases hk : k % 2 = 0
  · rw [show 8 * k - 3 = 16 * (k / 2 - 1) + 13 by omega]
    by_cases hm' : m % 2 = 0
    · exact exceptional_prime_product 0 (k / 2 - 1) _ _ _ hl hm hn
        (by change _ = 5; omega) (by change _ = 13; omega) (by change _ = 13; omega)
    · exact exceptional_prime_product 1 (k / 2 - 1) _ _ _ hl hm hn
        (by change _ = 5; omega) (by change _ = 5; omega) (by change _ = 5; omega)
  · rw [show 8 * k - 3 = 16 * (k / 2) + 5 by omega]
    by_cases hm' : m % 2 = 0
    · exact exceptional_prime_product 2 (k / 2) _ _ _ hl hm hn
        (by change _ = 13; omega) (by change _ = 13; omega) (by change _ = 13; omega)
    · exact exceptional_prime_product 3 (k / 2) _ _ _ hl hm hn
        (by change _ = 13; omega) (by change _ = 5; omega) (by change _ = 5; omega)

private theorem exceptional_subset_determinants :
    c4SqExceptionalSet ⊆ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rintro z ⟨k, l, m, n, hl, hm, hn, hp, rfl⟩
  change (k + l) % 2 ≠ (m + n) % 2 at hp
  -- Permute the three prime factors so that the last two indices have the same parity.
  by_cases hmn : m % 2 = n % 2
  · exact exceptional_paired k l m n hl hm hn (by omega) hmn
  · by_cases hln : l % 2 = n % 2
    · rw [mul_right_comm (8 * k - 3) (8 * l - 3) (8 * m - 3)]
      exact exceptional_paired k m l n hm hl hn (by omega) hln
    · have hlm : l % 2 = m % 2 := by omega
      have h := exceptional_paired k n l m hn hl hm (by omega) hlm
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private theorem exceptional_ssubset : c4SqExceptionalSet ⊂ {z | ∃ m : ℤ, z = 16 * m - 7} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro z ⟨k, l, m, n, _, _, _, hp, rfl⟩
    have pair (a b : ℤ) : (8 * a - 3) * (8 * b - 3) ≡ 9 + 8 * (a + b) [ZMOD 16] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨2 * (a + b) - 4 * a * b, by ring⟩
    have h := (pair k l).mul (pair m n)
    have h' : (9 + 8 * (k + l)) * (9 + 8 * (m + n)) ≡
        81 + 8 * (k + l + m + n) [ZMOD 16] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-4 * ((k + l) * (m + n) + (k + l + m + n)), by ring⟩
    have hmod := h.trans h'
    simp only [Int.ModEq] at hp hmod
    exact ⟨((8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3) + 7) / 16, by
      rw [mul_assoc ((8 * k - 3) * (8 * l - 3))]
      omega⟩
  · intro heq
    have h9 : (9 : ℤ) ∈ c4SqExceptionalSet := by
      rw [heq]
      exact ⟨1, by norm_num⟩
    obtain ⟨k, l, m, n, hl, hm, hn, _, he⟩ := h9
    have lower (x : ℤ) (hx : x ∈ primesFiveModEight) : 5 ≤ x := by
      have hpos := hx.1
      have hmod := hx.2.2
      omega
    have hk : 1 ≤ |8 * k - 3| := by
      have := abs_pos.mpr (by omega : 8 * k - 3 ≠ 0)
      omega
    have ha := congrArg abs he
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by omega : 0 ≤ (9 : ℤ)),
      abs_of_pos hl.1, abs_of_pos hm.1, abs_of_pos hn.1] at ha
    have hlo : 1 * 5 * 5 * 5 ≤ |8 * k - 3| * (8 * l - 3) * (8 * m - 3) * (8 * n - 3) :=
      mul_le_mul (mul_le_mul (mul_le_mul hk (lower _ hl) (by omega) (abs_nonneg _))
        (lower _ hm) (by omega) (mul_nonneg (abs_nonneg _) hl.1.le)) (lower _ hn) (by omega)
        (mul_nonneg (mul_nonneg (abs_nonneg _) hl.1.le) hm.1.le)
    omega

end Helpers

@[expose] public section

/-- **Integer group determinants of $C_4 \times C_4$.** Let $C_4$ be the cyclic group of order
$4$, let $S(C_4^2)$ be the set of integer group determinants of $C_4 \times C_4$, let $P$ be the
set of positive primes $p \equiv -3 \pmod 8$, and let $A$ be the set of products
$(8k-3)(8l-3)(8m-3)(8n-3)$ with $k, l, m, n \in \mathbb{Z}$, $8l-3, 8m-3, 8n-3 \in P$ and
$k + l \not\equiv m + n \pmod 2$. Then $A$ is a proper subset of
$\{16m - 7 \mid m \in \mathbb{Z}\}$, and

$$S(C_4^2) = \{16m + 1 \mid m \in \mathbb{Z}\} \cup
\{2^{15} p (2m + 1) \mid p \in P, m \in \mathbb{Z}\} \cup
\{2^{16} m \mid m \in \mathbb{Z}\} \cup A.$$

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Theorem 1 (`integers-2024-A30-thm-1`). -/
public theorem integerGroupDeterminants_c4Sq :
    c4SqExceptionalSet ⊂ {z | ∃ m : ℤ, z = 16 * m - 7} ∧
      integerGroupDeterminants (Fin 4 × Fin 4) =
        {z | ∃ m : ℤ, z = 16 * m + 1} ∪
          {z | ∃ p ∈ primesFiveModEight, ∃ m : ℤ, z = 2 ^ 15 * p * (2 * m + 1)} ∪
          {z | ∃ m : ℤ, z = 2 ^ 16 * m} ∪ c4SqExceptionalSet
    := by
  refine ⟨exceptional_ssubset, Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    by_cases h : Odd z
    · rcases odd_mem_integerGroupDeterminants_c4Sq hz h with h' | h'
      · exact Or.inl (Or.inl (Or.inl h'))
      · exact Or.inr h'
    · obtain ⟨a, rfl⟩ := hz
      rcases even_det_cases a h with hp | hd
      · exact Or.inl (Or.inl (Or.inr hp))
      · exact Or.inl (Or.inr hd)
  · intro z hz
    rcases hz with ((⟨m, rfl⟩ | ⟨p, hp, m, rfl⟩) | ⟨m, rfl⟩) | he
    · exact (c4Sq_integerGroupDeterminants_basic_members m).1
    · exact c4Sq_integerGroupDeterminants_two_pow_fifteen m p hp
    · by_cases hm : m % 2 = 0
      · rw [show m = 2 * (m / 2) by omega]
        exact (c4Sq_integerGroupDeterminants_basic_members (m / 2)).2.2.2
      · by_cases hm' : m % 4 = 1
        · rw [show m = 4 * (m / 4) + 1 by omega]
          exact (c4Sq_integerGroupDeterminants_basic_members (m / 4)).2.1
        · rw [show m = 4 * (m / 4 + 1) - 1 by omega]
          exact (c4Sq_integerGroupDeterminants_basic_members (m / 4 + 1)).2.2.1
    · exact exceptional_subset_determinants he

end

end MetaMathlibExt
