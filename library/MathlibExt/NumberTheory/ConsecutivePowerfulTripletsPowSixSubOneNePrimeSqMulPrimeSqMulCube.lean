/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CoprimePrimeSquareCubeSplit
public import MathlibExt.NumberTheory.CubeFactorGCD
public import MathlibExt.NumberTheory.CubeSubCube
public import MathlibExt.NumberTheory.CubeSubMulCube
public import MathlibExt.NumberTheory.CubeSubTwoMulCube
public import MathlibExt.NumberTheory.PrimeGCDCubeSplit
public import MathlibExt.NumberTheory.SqAddAddOneEqThreeMulCube
import MathlibExt.Algebra.QuadraticAlgebra.SmallDiscriminant
import MathlibExt.NumberTheory.RationalCubesSumTwo
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sixth powers minus one and products of two prime squares and a cube

`MetaMathlibExt.pow_six_sub_one_ne_prime_sq_mul_prime_sq_mul_cube` rules out
`x ^ 6 - 1 = p ^ 2 * q ^ 2 * a ^ 3` for primes `p` and `q` and a nonzero integer `a`.

A parity split shows that each of `x ^ 3 - 1` and `x ^ 3 + 1` would be a prime square
times a cube scaled by 1, 2, or 4. Splitting each side into a linear and a quadratic
factor reduces the proof to comparisons of cubes, cube factorizations in the Eisenstein
integers, and the fact that three integer cubes in arithmetic progression with nonzero
middle term are equal.

## References

* Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square
  Factors*, INTEGERS 25 (2025), Article A103, Corollary 1.
-/

namespace MetaMathlibExt

private theorem cube_lt {a b : ℤ} : a ^ 3 < b ^ 3 ↔ a < b :=
  (by decide : Odd 3).pow_lt_pow

private theorem prime_power_dvd_factor {p r s : ℤ} (hp : Prime p) (hg : IsCoprime r s)
    (n : ℕ) (h : p ^ n ∣ r * s) : p ^ n ∣ r ∨ p ^ n ∣ s := by
  by_cases hr : p ∣ r
  · exact Or.inl (hp.pow_dvd_of_dvd_mul_right n
      (fun hs => hp.not_isUnit (hg.isUnit_of_dvd' hr hs)) h)
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left n hr h)

private theorem coprime_of_prime_bound {r s p : ℤ} (hp : Prime p)
    (h : ∀ d : ℤ, d ∣ r → d ∣ s → d ∣ p) (hr : ¬ p ∣ r) : IsCoprime r s := by
  refine IsRelPrime.isCoprime fun d hdr hds => ?_
  obtain ⟨t, ht⟩ := h d hdr hds
  exact (hp.irreducible.isUnit_or_isUnit ht).resolve_right fun hu =>
    hr ((hu.dvd_mul_right.mp (ht ▸ dvd_refl p)).trans hdr)

private theorem prime_int {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) :=
  Nat.prime_iff_prime_int.mp hp

private theorem prime_two : Prime (2 : ℤ) := by
  exact_mod_cast prime_int Nat.prime_two

private theorem prime_three : Prime (3 : ℤ) := by
  exact_mod_cast prime_int Nat.prime_three

private theorem odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h : p ≠ 2) :
    ¬ (2 : ℤ) ∣ (p : ℤ) := by
  intro hdvd
  have hn : 2 ∣ p := by exact_mod_cast hdvd
  exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hn).symm

private abbrev Eisenstein := QuadraticAlgebra ℤ (-1) (-1)

open QuadraticAlgebra in
private theorem eisenstein_norm (z : Eisenstein) :
    z.norm = z.re ^ 2 - z.re * z.im + z.im ^ 2 := by
  simp only [norm_def]
  ring

private theorem eisenstein_norm_nonneg (z : Eisenstein) : 0 ≤ z.norm := by
  rw [eisenstein_norm]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (z.re - z.im)]

private noncomputable instance instEisensteinEuclidean : EuclideanDomain Eisenstein :=
  QuadraticAlgebra.SmallDiscriminant.euclideanDomain (by decide) (by decide)

-- If neither factor is a cube, the two prime squares must go to opposite sides.
private theorem split_two_squares {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {r s a : ℤ}
    (hcop : IsCoprime r s) (heq : r * s = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3)
    (hr : ∀ u : ℤ, r ≠ u ^ 3) (hs : ∀ u : ℤ, s ≠ u ^ 3) :
    ∃ u v : ℤ, (r = (p : ℤ) ^ 2 * u ^ 3 ∧ s = (q : ℤ) ^ 2 * v ^ 3) ∨
      (r = (q : ℤ) ^ 2 * u ^ 3 ∧ s = (p : ℤ) ^ 2 * v ^ 3) := by
  have split {r s : ℤ} (hc : IsCoprime r s)
      (h : r * s = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3)
      (hd : (p : ℤ) ^ 2 ∣ r) (hs : ∀ u : ℤ, s ≠ u ^ 3) :
      ∃ u v : ℤ, r = (p : ℤ) ^ 2 * u ^ 3 ∧ s = (q : ℤ) ^ 2 * v ^ 3 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht] at hc h
    have h' : t * s = (q : ℤ) ^ 2 * a ^ 3 := by
      apply mul_left_cancel₀ (a := (p : ℤ) ^ 2) (pow_ne_zero _ (prime_int hp).ne_zero)
      linear_combination h
    rcases cube_split_of_mul_eq_prime_sq_mul_cube_of_gcd_eq_one hq h'
        (Int.isCoprime_iff_gcd_eq_one.mp hc.of_mul_left_right) with ⟨u, v, hh | hh⟩
    · exact ⟨u, v, by rw [ht, hh.1], hh.2⟩
    · exact (hs v hh.2).elim
  rcases prime_power_dvd_factor (prime_int hp) hcop 2
      ⟨(q : ℤ) ^ 2 * a ^ 3, by rw [heq, mul_assoc]⟩ with h | h
  · obtain ⟨u, v, h₁, h₂⟩ := split hcop heq h hs
    exact ⟨u, v, Or.inl ⟨h₁, h₂⟩⟩
  · obtain ⟨v, u, h₁, h₂⟩ := split hcop.symm (by rwa [mul_comm s r]) h hr
    exact ⟨u, v, Or.inr ⟨h₂, h₁⟩⟩

private theorem sub_one_ne_scaled_cube {x u e : ℤ} (hx : 3 < |x|)
    (he : e = 1 ∨ e = 2 ∨ e = 4) : x ^ 3 - 1 ≠ e * u ^ 3 := by
  intro h
  rcases he with rfl | rfl | rfl
  · have hc := (cube_sub_cube_eq_two_or_one_iff x u).2.mp (by linear_combination h)
    simp only [Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hx
  · have hc := (cube_sub_two_mul_cube_eq_one_iff x u).mp (by linear_combination h)
    simp only [Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hx
  · have hc := (cube_sub_mul_cube_eq_one_iff_of_mem (Or.inl rfl) x u).mp
      (by linear_combination h)
    have := congrArg Prod.fst hc
    change x = 1 at this
    subst x
    norm_num at hx

private theorem add_one_ne_scaled_cube {x u e : ℤ} (hx : 3 < |x|)
    (he : e = 1 ∨ e = 2 ∨ e = 4) : x ^ 3 + 1 ≠ e * u ^ 3 := by
  intro h
  exact sub_one_ne_scaled_cube (x := -x) (u := -u) (by simpa using hx) he (by
    linear_combination -h)

private abbrev ScalePair (e f : ℤ) : Prop :=
  (e = 1 ∧ f = 1) ∨ (e = 2 ∧ f = 4) ∨ (e = 4 ∧ f = 2)

private theorem scale_swap {e f : ℤ} (h : ScalePair e f) : ScalePair f e := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem scale_values {e f : ℤ} (h : ScalePair e f) : e = 1 ∨ e = 2 ∨ e = 4 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

private theorem scaled_sides_of_sixth_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x a : ℤ} (hx : 3 < |x|) (h : x ^ 6 - 1 = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3) :
    ∃ e f u v : ℤ, ScalePair e f ∧ (e = 1 → (2 : ℤ) ∣ x) ∧
      ((x ^ 3 - 1 = e * (p : ℤ) ^ 2 * u ^ 3 ∧ x ^ 3 + 1 = f * (q : ℤ) ^ 2 * v ^ 3) ∨
        (x ^ 3 - 1 = e * (q : ℤ) ^ 2 * u ^ 3 ∧ x ^ 3 + 1 = f * (p : ℤ) ^ 2 * v ^ 3)) := by
  have hc : (x ^ 3 - 1) * (x ^ 3 + 1) = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
    linear_combination h
  by_cases hx2 : (2 : ℤ) ∣ x
  · have hg : IsCoprime (x ^ 3 - 1) (x ^ 3 + 1) := by
      apply coprime_of_prime_bound prime_two
      · intro d h₁ h₂
        convert dvd_sub h₂ h₁ using 1
        ring
      · intro hd
        have := dvd_sub (dvd_pow hx2 (by decide : 3 ≠ 0)) hd
        norm_num at this
    obtain ⟨u, v, hh | hh⟩ := split_two_squares hp hq hg hc
      (fun u => by simpa using sub_one_ne_scaled_cube (u := u) hx (Or.inl rfl))
      (fun u => by simpa using add_one_ne_scaled_cube (u := u) hx (Or.inl rfl))
    · exact ⟨1, 1, u, v, by decide, fun _ => hx2, Or.inl (by simpa using hh)⟩
    · exact ⟨1, 1, u, v, by decide, fun _ => hx2, Or.inr (by simpa using hh)⟩
  have oddCase (y : ℤ) (hy : 3 < |y|) (hy4 : y % 4 = 1)
      (hyEq : y ^ 6 - 1 = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3) :
      ∃ u v : ℤ,
        (y ^ 3 - 1 = 4 * (p : ℤ) ^ 2 * u ^ 3 ∧ y ^ 3 + 1 = 2 * (q : ℤ) ^ 2 * v ^ 3) ∨
        (y ^ 3 - 1 = 4 * (q : ℤ) ^ 2 * u ^ 3 ∧ y ^ 3 + 1 = 2 * (p : ℤ) ^ 2 * v ^ 3) := by
    obtain ⟨k, hk⟩ : (4 : ℤ) ∣ y - 1 := by omega
    let r := k * (y ^ 2 + y + 1)
    let s := 2 * r + 1
    have hr : y ^ 3 - 1 = 4 * r := by
      calc
        y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) := by ring
        _ = 4 * r := by rw [hk]; dsimp [r]; ring
    have hs : y ^ 3 + 1 = 2 * s := by dsimp [s]; linarith only [hr]
    have hg : IsCoprime r s := ⟨-2, 1, by dsimp [s]; ring⟩
    have hprod : 8 * (r * s) = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
      calc
        8 * (r * s) = (y ^ 3 - 1) * (y ^ 3 + 1) := by rw [hr, hs]; ring
        _ = _ := by linear_combination hyEq
    have two_case {l : ℕ} (hl : l.Prime)
        (hh : (2 * r) * s = (l : ℤ) ^ 2 * a ^ 3) : False := by
      have hcop : IsCoprime (2 * r) s := ⟨-1, 1, by dsimp [s]; ring⟩
      rcases cube_split_of_mul_eq_prime_sq_mul_cube_of_gcd_eq_one hl hh
          (Int.isCoprime_iff_gcd_eq_one.mp hcop) with ⟨u, v, h₁ | h₁⟩
      · exact sub_one_ne_scaled_cube (u := u) hy (Or.inr (Or.inl rfl))
          (by linear_combination hr + 2 * h₁.1)
      · exact add_one_ne_scaled_cube (u := v) hy (Or.inr (Or.inl rfl)) (by rw [hs, h₁.2])
    by_cases hp2 : p = 2
    · subst p
      exact (two_case hq (by
        push_cast at hprod
        apply mul_left_cancel₀ (a := (4 : ℤ)) (by decide)
        linear_combination hprod)).elim
    by_cases hq2 : q = 2
    · subst q
      exact (two_case hp (by
        push_cast at hprod
        apply mul_left_cancel₀ (a := (4 : ℤ)) (by decide)
        linear_combination hprod)).elim
    have ha2 : (2 : ℤ) ∣ a := by
      apply prime_two.dvd_of_dvd_pow (n := 3)
      have hdvd : (2 : ℤ) ∣ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 :=
        hprod ▸ ⟨4 * (r * s), by ring⟩
      rcases prime_two.dvd_or_dvd hdvd with hd | hd
      · rcases prime_two.dvd_or_dvd hd with hd | hd
        · exact (odd_of_prime_ne_two hp hp2 (prime_two.dvd_of_dvd_pow hd)).elim
        · exact (odd_of_prime_ne_two hq hq2 (prime_two.dvd_of_dvd_pow hd)).elim
      · exact hd
    obtain ⟨b, hb⟩ := ha2
    have hprod' : r * s = (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * b ^ 3 := by
      rw [hb] at hprod
      apply mul_left_cancel₀ (a := (8 : ℤ)) (by decide)
      linear_combination hprod
    have hrc (u : ℤ) : r ≠ u ^ 3 := fun hh =>
      sub_one_ne_scaled_cube hy (Or.inr (Or.inr rfl)) (by rw [hr, hh])
    have hsc (u : ℤ) : s ≠ u ^ 3 := fun hh =>
      add_one_ne_scaled_cube hy (Or.inr (Or.inl rfl)) (by rw [hs, hh])
    obtain ⟨u, v, hh | hh⟩ := split_two_squares hp hq hg hprod' hrc hsc
    · exact ⟨u, v, Or.inl ⟨by rw [hr, hh.1]; ring, by rw [hs, hh.2]; ring⟩⟩
    · exact ⟨u, v, Or.inr ⟨by rw [hr, hh.1]; ring, by rw [hs, hh.2]; ring⟩⟩
  by_cases hx4 : x % 4 = 1
  · obtain ⟨u, v, hh⟩ := oddCase x hx hx4 h
    exact ⟨4, 2, u, v, by decide, by simp, hh⟩
  · obtain ⟨u, v, hh | hh⟩ := oddCase (-x) (by simpa using hx) (by omega)
      (by linear_combination h)
    · exact ⟨2, 4, -v, -u, by decide, by simp, Or.inr
        ⟨by linear_combination -hh.2, by linear_combination -hh.1⟩⟩
    · exact ⟨2, 4, -v, -u, by decide, by simp, Or.inl
        ⟨by linear_combination -hh.2, by linear_combination -hh.1⟩⟩

section EisensteinCubes

open QuadraticAlgebra

private def ramifier : Eisenstein := ⟨1, 2⟩

private theorem ramifier_norm : ramifier.norm = 3 := by
  norm_num [eisenstein_norm, ramifier]

private theorem ramifier_prime : Prime ramifier := by
  apply irreducible_iff_prime.mp
  refine ⟨?_, ?_⟩
  · intro hu
    have h := (isUnit_iff_norm_isUnit.mp hu)
    rw [ramifier_norm] at h
    exact prime_three.not_isUnit h
  · intro u v h
    have hn : (3 : ℤ) = u.norm * v.norm := by rw [← map_mul, ← h, ramifier_norm]
    exact (prime_three.irreducible.isUnit_or_isUnit hn).imp
      isUnit_iff_norm_isUnit.mpr isUnit_iff_norm_isUnit.mpr

private theorem ramifier_dvd_iff (z : Eisenstein) : ramifier ∣ z ↔ (3 : ℤ) ∣ z.re + z.im := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.re - v.im, by simp [ramifier]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im - k, k - z.re⟩, ?_⟩
    apply QuadraticAlgebra.ext
    · simp [ramifier]
      linarith only [hk]
    · simp [ramifier]
      linarith only [hk]

private theorem eisenstein_common_dvd {z d : Eisenstein} (hcop : IsCoprime z.re z.im)
    (hz : d ∣ z) (hs : d ∣ star z) : d ∣ ramifier := by
  have hd₁ : d ∣ (z.im : Eisenstein) * ramifier := by
    convert dvd_sub hz hs using 1
    ext <;> simp [ramifier, re_star, im_star, mul_two]
  have hd₂ : d ∣ (z.re : Eisenstein) * ramifier := by
    have hd₃ : d ∣ (((z.im : Eisenstein) * ramifier) * (⟨0, 1⟩ : Eisenstein)) :=
      dvd_mul_of_dvd_left hd₁ _
    convert dvd_sub (dvd_mul_of_dvd_left hz ramifier) hd₃ using 1
    ext <;> simp [ramifier, re_mul, im_mul]
  obtain ⟨u, v, huv⟩ := hcop
  have h := dvd_add (dvd_mul_of_dvd_left hd₂ (u : Eisenstein))
    (dvd_mul_of_dvd_left hd₁ (v : Eisenstein))
  convert h using 1
  ext <;> simp [ramifier, re_mul, im_mul] <;> linarith only [huv]

private theorem eisenstein_coprime_of_dvd {z w : Eisenstein}
    (hcop : IsCoprime z.re z.im) (hw : w ∣ z) (hs : star w ∣ star z)
    (hn : ¬ ramifier ∣ w) : IsCoprime w (star w) := by
  refine IsRelPrime.isCoprime fun d hd₁ hd₂ => ?_
  obtain ⟨t, ht⟩ := eisenstein_common_dvd hcop (hd₁.trans hw) (hd₂.trans hs)
  exact (ramifier_prime.irreducible.isUnit_or_isUnit ht).resolve_right fun hu =>
    hn ((hu.dvd_mul_right.mp (ht ▸ dvd_refl ramifier)).trans hd₁)

private theorem eisenstein_units {z : Eisenstein} (h : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩ ∨ z = ⟨-1, -1⟩ := by
  have hn := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp h)
  have hn' : z.norm = 1 := by have := eisenstein_norm_nonneg z; omega
  rcases z with ⟨a, b⟩
  rw [eisenstein_norm] at hn'
  change a ^ 2 - a * b + b ^ 2 = 1 at hn'
  have ha : a ^ 2 ≤ 2 := by nlinarith [sq_nonneg b, sq_nonneg (a - b)]
  have hb : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg (a - b)]
  have ha₁ : -1 ≤ a := by nlinarith [sq_nonneg (a + 1)]
  have ha₂ : a ≤ 1 := by nlinarith [sq_nonneg (a - 1)]
  have hb₁ : -1 ≤ b := by nlinarith [sq_nonneg (b + 1)]
  have hb₂ : b ≤ 1 := by nlinarith [sq_nonneg (b - 1)]
  interval_cases a <;> interval_cases b <;> norm_num at hn' <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem eisenstein_cube_coords (w : Eisenstein) :
    (w ^ 3).re = w.re ^ 3 - 3 * w.re * w.im ^ 2 + w.im ^ 3 ∧
      (w ^ 3).im = 3 * w.re * w.im * (w.re - w.im) := by
  simp only [pow_succ, pow_zero, one_mul, re_mul, im_mul]
  constructor <;> ring

private theorem eisenstein_cube_up_to_unit {z : Eisenstein} {c : ℤ}
    (hcop : IsCoprime z (star z)) (hn : z.norm = c ^ 3) :
    ∃ w u : Eisenstein, IsUnit u ∧ z = w ^ 3 * u := by
  have h : z * star z = (c : Eisenstein) ^ 3 := by
    simpa [hn, map_pow] using (algebraMap_norm_eq_mul_star z).symm
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  exact ⟨w, u, u.isUnit, hu.symm⟩

private theorem eisenstein_cube_of_im {z : Eisenstein} {c : ℤ}
    (hcop : IsCoprime z.re z.im) (hn : z.norm = c ^ 3)
    (hd : (3 : ℤ) ∣ z.im) (hr : ¬ ramifier ∣ z) :
    ∃ w : Eisenstein, z = w ^ 3 := by
  obtain ⟨w, u, hu, he⟩ :=
    eisenstein_cube_up_to_unit (eisenstein_coprime_of_dvd hcop (dvd_refl _) (dvd_refl _) hr) hn
  have hIm : (3 : ℤ) ∣ (w ^ 3).im :=
    ⟨w.re * w.im * (w.re - w.im), by rw [(eisenstein_cube_coords w).2]; ring⟩
  have hRe : ¬ (3 : ℤ) ∣ (w ^ 3).re := by
    intro hh
    have hd' : ramifier ∣ w ^ 3 := (ramifier_dvd_iff _).mpr (dvd_add hh hIm)
    exact hr (he ▸ dvd_mul_of_dvd_left hd' _)
  rcases eisenstein_units hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨w, by simpa using he⟩
  · exact ⟨-w, by simpa [(by decide : Odd 3).neg_pow] using he⟩
  all_goals
    rw [he] at hd
    simp only [im_mul] at hd
    norm_num at hd
    exact (hRe (by omega)).elim

end EisensteinCubes

private theorem coprime_sub_mul {r s : ℤ} (h : IsCoprime r s) (k : ℤ) :
    IsCoprime r (s - k * r) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v * k, v, by linear_combination huv⟩

private theorem coprime_linear {a b r s d : ℤ} (h : IsCoprime a b)
    (ha : ∃ u v : ℤ, u * r + v * s = d * a)
    (hb : ∃ u v : ℤ, u * r + v * s = d * b)
    (hd : IsCoprime d r) : IsCoprime r s := by
  obtain ⟨m, n, hmn⟩ := h
  obtain ⟨u, v, huv⟩ := ha
  obtain ⟨w, z, hwz⟩ := hb
  obtain ⟨i, j, hij⟩ := hd
  refine ⟨i * (m * u + n * w) + j, i * (m * v + n * z), ?_⟩
  linear_combination hij + i * m * huv + i * n * hwz + i * d * hmn

private theorem trace_coprime {a b : ℤ} (h : IsCoprime a b) (h3 : ¬ (3 : ℤ) ∣ a + b) :
    IsCoprime (a + b) (2 * a - b) ∧ IsCoprime (a + b) (a - 2 * b) ∧
      IsCoprime (2 * a - b) (a - 2 * b) := by
  have h₁ := prime_three.coprime_iff_not_dvd.mpr h3
  have h₂ : IsCoprime 3 (2 * a - b) := prime_three.coprime_iff_not_dvd.mpr (by omega)
  exact ⟨coprime_linear h ⟨1, 1, by ring⟩ ⟨2, -1, by ring⟩ h₁,
    coprime_linear h ⟨2, 1, by ring⟩ ⟨1, -1, by ring⟩ h₁,
    coprime_linear h ⟨2, -1, by ring⟩ ⟨1, -2, by ring⟩ h₂⟩

private theorem cube_factor {r s d c : ℤ} (hcop : IsCoprime r s)
    (hd : IsCoprime r d) (hd0 : d ≠ 0) (h : r * s = d * c ^ 3) :
    ∃ u : ℤ, r = u ^ 3 := by
  obtain ⟨t, ht⟩ : d ∣ s := hd.symm.dvd_of_dvd_mul_left ⟨c ^ 3, h⟩
  rw [ht] at hcop h
  have hc : r * t = c ^ 3 := by
    apply mul_left_cancel₀ hd0
    linear_combination h
  exact Int.eq_pow_of_mul_eq_pow_odd_left hcop.of_mul_right_right (by decide : Odd 3) hc

private theorem cube_mod_nine (x : ℤ) : x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
  have table : ∀ y : ZMod 9, y ^ 3 = 0 ∨ y ^ 3 = 1 ∨ y ^ 3 = 8 := by decide
  rcases table x with h | h | h
  · exact Or.inl ((ZMod.intCast_eq_intCast_iff' (x ^ 3) 0 9).mp (by simpa using h))
  · exact Or.inr (Or.inl ((ZMod.intCast_eq_intCast_iff' (x ^ 3) 1 9).mp (by simpa using h)))
  · exact Or.inr (Or.inr ((ZMod.intCast_eq_intCast_iff' (x ^ 3) 8 9).mp (by simpa using h)))

private theorem cube_mod_three (x : ℤ) : x ^ 3 % 3 = x % 3 := by
  have table : ∀ y : ZMod 3, y ^ 3 = y := by decide
  exact (ZMod.intCast_eq_intCast_iff' (x ^ 3) x 3).mp (by simpa using table x)

open QuadraticAlgebra in
private theorem primitive_eisenstein_cube_root {z w k : Eisenstein}
    (h : IsCoprime z.re z.im) (he : z = k * w ^ 3) : IsCoprime w.re w.im := by
  refine IsRelPrime.isCoprime fun d ha hb => ?_
  have hd : algebraMap ℤ Eisenstein d ∣ z :=
    he ▸ dvd_mul_of_dvd_right (dvd_pow (algebraMap_dvd_iff.mpr ⟨ha, hb⟩) (by decide)) k
  exact h.isUnit_of_dvd' (algebraMap_dvd_iff.mp hd).1 (algebraMap_dvd_iff.mp hd).2

/-- If integers `a`, `b` and `c` satisfy `a ^ 3 + b ^ 3 = 2 * c ^ 3` and `c ≠ 0`, then `a = b`. -/
private theorem eq_of_cube_add_cube_eq_two_mul_cube {a b c : ℤ} (hc : c ≠ 0)
    (he : a ^ 3 + b ^ 3 = 2 * c ^ 3) : a = b := by
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have he' : (a : ℚ) ^ 3 + (b : ℚ) ^ 3 = 2 * (c : ℚ) ^ 3 := by exact_mod_cast he
  obtain ⟨ha, hb⟩ := (rat_cube_add_cube_eq_two_iff (a / c) (b / c)).mp (by
    rw [div_pow, div_pow, ← add_div, he', mul_div_cancel_right₀ _ (pow_ne_zero 3 hc')])
  exact_mod_cast ((div_eq_one_iff_eq hc').mp ha).trans ((div_eq_one_iff_eq hc').mp hb).symm

private theorem scale_coprime {e n : ℤ} (he : e = 1 ∨ e = 2 ∨ e = 4)
    (hn : ¬ (2 : ℤ) ∣ n) : IsCoprime e n := by
  have hc := prime_two.coprime_iff_not_dvd.mpr hn
  rcases he with rfl | rfl | rfl
  · exact isCoprime_one_left
  · exact hc
  · simpa using hc.pow_left (m := 2)

private theorem quadratic_odd (x : ℤ) : ¬ (2 : ℤ) ∣ x ^ 2 + x + 1 := by
  intro hd
  have table : ∀ y : ZMod 2, y ^ 2 + y + 1 ≠ 0 := by decide
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
  push_cast at hh
  exact table x hh

private theorem scaled_cubic_side {p : ℕ} (hp : p.Prime) {x e a : ℤ}
    (he : e = 1 ∨ e = 2 ∨ e = 4) (h3 : ¬ (3 : ℤ) ∣ x - 1)
    (h : x ^ 3 - 1 = e * (p : ℤ) ^ 2 * a ^ 3) :
    (∃ u : ℤ, x - 1 = e * u ^ 3) ∨
      (∃ u v : ℤ, x ^ 2 + x + 1 = u ^ 3 ∧ x - 1 = e * (p : ℤ) ^ 2 * v ^ 3) := by
  let Q := x ^ 2 + x + 1
  have hcop : IsCoprime (x - 1) Q := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [(gcd_sub_one_sq_add_add_one x).1]
    exact Int.isCoprime_iff_gcd_eq_one.mp (prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hprod : (x - 1) * Q = e * ((p : ℤ) ^ 2 * a ^ 3) := by dsimp [Q]; linear_combination h
  have he0 : e ≠ 0 := by rcases he with rfl | rfl | rfl <;> decide
  obtain ⟨u, hu⟩ : e ∣ x - 1 :=
    (scale_coprime he (quadratic_odd x)).dvd_of_dvd_mul_right ⟨_, hprod⟩
  rw [hu] at hcop hprod
  have hprod' : u * Q = (p : ℤ) ^ 2 * a ^ 3 := by
    apply mul_left_cancel₀ he0
    linear_combination hprod
  rcases cube_split_of_mul_eq_prime_sq_mul_cube_of_gcd_eq_one hp hprod'
    (Int.isCoprime_iff_gcd_eq_one.mp hcop.of_mul_left_right) with ⟨v, w, hh | hh⟩
  · exact Or.inl ⟨v, by rw [hu, hh.1]⟩
  · exact Or.inr ⟨w, v, hh.2, by rw [hu, hh.1]; ring⟩

private theorem ramified_cubic_side {p : ℕ} (hp : p.Prime) {x e a : ℤ}
    (he : e = 1 ∨ e = 2 ∨ e = 4) (h3 : (3 : ℤ) ∣ x - 1) (hx : 3 < |x|)
    (h : x ^ 3 - 1 = e * (p : ℤ) ^ 2 * a ^ 3) :
    ∃ u : ℤ, x - 1 = 9 * e * u ^ 3 := by
  obtain ⟨k, hk⟩ := h3
  let Q := k * (x + 2) + 1
  have hQ : x ^ 2 + x + 1 = 3 * Q := by dsimp [Q]; linear_combination (x + 2) * hk
  have hQ2 : ¬ (2 : ℤ) ∣ Q := fun hd => quadratic_odd x (hQ ▸ dvd_mul_of_dvd_right hd 3)
  have hQ3 : ¬ (3 : ℤ) ∣ Q := by
    dsimp [Q]
    rw [show x + 2 = 3 * (k + 1) by omega]
    have hh : (3 : ℤ) ∣ k * (3 * (k + 1)) := ⟨k * (k + 1), by ring⟩
    omega
  have hQc : ∀ v : ℤ, Q ≠ v ^ 3 := by
    intro v hv
    rw [hv] at hQ
    have hc := (sq_add_add_one_eq_three_mul_cube_iff x v).1.mp hQ
    simp only [Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hx
  have hcop : IsCoprime k Q := ⟨-(x + 2), 1, by dsimp [Q]; ring⟩
  have hprod : 9 * (k * Q) = e * ((p : ℤ) ^ 2 * a ^ 3) := by
    calc
      9 * (k * Q) = (x - 1) * (x ^ 2 + x + 1) := by rw [hk, hQ]; ring
      _ = _ := by linear_combination h
  have he0 : e ≠ 0 := by rcases he with rfl | rfl | rfl <;> decide
  have he9 : IsCoprime e (9 * Q) := by
    apply scale_coprime he
    exact fun hd => (prime_two.dvd_or_dvd hd).elim (by decide) hQ2
  obtain ⟨l, hl⟩ : e ∣ k := he9.dvd_of_dvd_mul_right
    ⟨(p : ℤ) ^ 2 * a ^ 3, by linear_combination hprod⟩
  have hcop' : IsCoprime l Q := by rw [hl] at hcop; exact hcop.of_mul_left_right
  have hprod' : 9 * (l * Q) = (p : ℤ) ^ 2 * a ^ 3 := by
    apply mul_left_cancel₀ he0
    rw [hl] at hprod
    linear_combination hprod
  by_cases hp3 : p = 3
  · subst p
    have hh : l * Q = a ^ 3 := by
      push_cast at hprod'
      apply mul_left_cancel₀ (a := (9 : ℤ)) (by decide)
      linear_combination hprod'
    obtain ⟨v, hv⟩ := Int.eq_pow_of_mul_eq_pow_odd_right hcop' (by decide : Odd 3) hh
    exact (hQc v hv).elim
  have hpa : ¬ (3 : ℤ) ∣ (p : ℤ) := by
    intro hd
    have hh : 3 ∣ p := by exact_mod_cast hd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hh).symm
  have ha3 : (3 : ℤ) ∣ a := by
    apply prime_three.dvd_of_dvd_pow (n := 3)
    have hh : (3 : ℤ) ∣ (p : ℤ) ^ 2 * a ^ 3 := hprod' ▸ ⟨3 * (l * Q), by ring⟩
    exact (prime_three.dvd_or_dvd hh).resolve_left (fun hd =>
      hpa (prime_three.dvd_of_dvd_pow hd))
  obtain ⟨b, hb⟩ := ha3
  have hprod'' : l * Q = 3 * ((p : ℤ) ^ 2 * b ^ 3) := by
    rw [hb] at hprod'
    apply mul_left_cancel₀ (a := (9 : ℤ)) (by decide)
    linear_combination hprod'
  obtain ⟨m, hm⟩ : (3 : ℤ) ∣ l :=
    (prime_three.coprime_iff_not_dvd.mpr hQ3).dvd_of_dvd_mul_right ⟨_, hprod''⟩
  rw [hm] at hcop' hprod''
  have h' : m * Q = (p : ℤ) ^ 2 * b ^ 3 := by
    apply mul_left_cancel₀ (a := (3 : ℤ)) (by decide)
    linear_combination hprod''
  rcases cube_split_of_mul_eq_prime_sq_mul_cube_of_gcd_eq_one hp h'
      (Int.isCoprime_iff_gcd_eq_one.mp hcop'.of_mul_left_right) with ⟨u, v, hh | hh⟩
  · exact ⟨u, by rw [hk, hl, hm, hh.1]; ring⟩
  · exact (hQc v hh.2).elim

private theorem not_two_quadratic_cubes {x u v : ℤ} (hx : 3 < |x|)
    (hu : x ^ 2 + x + 1 = u ^ 3) (hv : x ^ 2 - x + 1 = v ^ 3) : False := by
  have positive (x u v : ℤ) (hx : 3 < x)
      (hu : x ^ 2 + x + 1 = u ^ 3) (hv : x ^ 2 - x + 1 = v ^ 3) : False := by
    have huv : v < u := cube_lt.mp (by rw [← hu, ← hv]; omega)
    have hv₂ : 1 < v := (cube_lt (a := 1)).mp (by
      rw [← hv]; norm_num; nlinarith [sq_nonneg (x - 2)])
    have hGap : (v + 1) ^ 3 ≤ u ^ 3 := le_of_not_gt (fun hh =>
      (by omega : ¬ u < v + 1) (cube_lt.mp hh))
    have hX : v ^ 2 + 1 ≤ x := by
      nlinarith [sq_nonneg v]
    have hV : v ≤ x - 1 := by nlinarith [sq_nonneg (v - 1)]
    have hMul := mul_le_mul (by omega : v ^ 2 ≤ x) hV (by omega : 0 ≤ v) (by omega : 0 ≤ x)
    nlinarith
  rw [lt_abs] at hx
  rcases hx with h | h
  · exact positive x u v h hu hv
  · exact positive (-x) v u (by omega) (by linear_combination hv) (by linear_combination hu)

private theorem not_scaled_linear_pair {x e f u v : ℤ} (hx : 3 < |x|)
    (hs : ScalePair e f) (hu : x - 1 = e * u ^ 3) (hv : x + 1 = f * v ^ 3) : False := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h := (cube_sub_cube_eq_two_or_one_iff v u).1.mp (by linear_combination hu - hv)
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    norm_num at hu
    subst x
    norm_num at hx
  · have h := (cube_sub_two_mul_cube_eq_one_iff (-u) (-v)).mp
      (by
        apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
        linear_combination hu - hv)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have : v = 0 := by omega
      rw [this] at hv
      norm_num at hv
      have : x = -1 := by omega
      simp [this] at hx
    · have : u = 1 := by omega
      rw [this] at hu
      norm_num at hu
      have : x = 3 := by omega
      simp [this] at hx
  · have h := (cube_sub_two_mul_cube_eq_one_iff v u).mp (by
        apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
        linear_combination hu - hv)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num at hv
    · have : x = 1 := by omega
      simp [this] at hx
    · have : x = -3 := by omega
      simp [this] at hx

private theorem not_linear_cube_and_opposite_quadratic_cube {n x y : ℤ} (hx : 1 < |x|)
    (hl : n - 1 = x ^ 3) (hq : n ^ 2 - n + 1 = y ^ 3) : False := by
  have he : (x ^ 3) ^ 2 + x ^ 3 + 1 = y ^ 3 := by
    linear_combination hq - (n + x ^ 3) * hl
  have between {r : ℤ} (h₁ : r ^ 3 < y ^ 3) (h₂ : y ^ 3 < (r + 1) ^ 3) : False := by
    have := cube_lt.mp h₁
    have := cube_lt.mp h₂
    omega
  rw [lt_abs] at hx
  rcases hx with hp | hn
  · have hxx : 0 ≤ x ^ 2 * (x ^ 2 - x) :=
      mul_nonneg (sq_nonneg x) (by nlinarith [sq_nonneg (x - 1)])
    apply between (r := x ^ 2)
    · rw [← he]; nlinarith [pow_nonneg (by omega : 0 ≤ x) 3]
    · rw [← he]; nlinarith [sq_nonneg x]
  · have hxx : 0 ≤ x ^ 2 * (x ^ 2 + x) :=
      mul_nonneg (sq_nonneg x) (by nlinarith [sq_nonneg (x + 1)])
    have hxx' : 0 ≤ x ^ 2 * (x ^ 2 - 2) :=
      mul_nonneg (sq_nonneg x) (by nlinarith [sq_nonneg (x + 1)])
    apply between (r := x ^ 2 - 1)
    · rw [← he]; nlinarith [sq_nonneg x]
    · rw [← he]
      have h := cube_lt.mpr (show x < -1 by omega)
      norm_num at h
      nlinarith

private theorem not_scaled_linear_and_quadratic {x e u v : ℤ} (hx : 3 < |x|)
    (h3 : (3 : ℤ) ∣ x) (he : e = 1 ∨ e = 2 ∨ e = 4)
    (hl : x - 1 = e * u ^ 3) (hq : x ^ 2 - x + 1 = v ^ 3) : False := by
  rcases he with rfl | rfl | rfl
  · have hu : 1 < |u| := by
      by_contra! h
      have ⟨h₁, h₂⟩ := abs_le.mp h
      rw [lt_abs] at hx
      interval_cases u <;> norm_num at hl <;> omega
    exact not_linear_cube_and_opposite_quadratic_cube hu (by simpa using hl) hq
  all_goals
    have h9 : (9 : ℤ) ∣ x ^ 2 := by
      obtain ⟨k, hk⟩ := h3
      exact ⟨k ^ 2, by rw [hk]; ring⟩
    have hv := cube_mod_nine v
    have hu := cube_mod_nine u
    omega

private theorem not_ramified_linear_pair {x e f u v : ℤ} (hx : 3 < |x|)
    (hs : ScalePair e f) (hu : x - 1 = 9 * e * u ^ 3) (hv : x + 1 = f * v ^ 3) : False := by
  have hm := cube_mod_nine v
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · omega
  · have h := (cube_sub_mul_cube_eq_one_iff_of_mem (Or.inr (Or.inl rfl)) v u).mp
      (by
        apply mul_left_cancel₀ (a := (2 : ℤ)) (by decide)
        linear_combination hu - hv)
    have hv' : v = 1 := congrArg Prod.fst h
    rw [hv'] at hv
    norm_num at hv
    have : x = 1 := by omega
    simp [this] at hx

open QuadraticAlgebra in
private theorem eisenstein_cube_with_im_dvd_three {z : Eisenstein} {c : ℤ}
    (hcop : IsCoprime z.re z.im) (hn : z.norm = c ^ 3)
    (hd : (9 : ℤ) ∣ z.im) (hr : ¬ ramifier ∣ z) :
    ∃ w : Eisenstein, z = w ^ 3 ∧ (3 : ℤ) ∣ w.im := by
  obtain ⟨w, hw⟩ := eisenstein_cube_of_im hcop hn (dvd_trans (by decide : (3 : ℤ) ∣ 9) hd) hr
  let A := w.re
  let B := w.im
  have hB : z.im = 3 * (A * B * (A - B)) := by
    rw [hw, (eisenstein_cube_coords w).2]
    dsimp [A, B]
    ring
  have hh : (3 : ℤ) ∣ A * B * (A - B) := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by
      apply mul_left_cancel₀ (a := (3 : ℤ)) (by decide)
      linear_combination hk - hB⟩
  rcases prime_three.dvd_or_dvd hh with hAB | hD
  · rcases prime_three.dvd_or_dvd hAB with hA | hB'
    · let w' : Eisenstein := ⟨B - A, -A⟩
      have hh : w' ^ 3 = w ^ 3 := by
        ext <;> simp only [(eisenstein_cube_coords _).1, (eisenstein_cube_coords _).2] <;>
          dsimp [w', A, B] <;> ring
      exact ⟨w', hw.trans hh.symm, dvd_neg.mpr hA⟩
    · exact ⟨w, hw, hB'⟩
  · let w' : Eisenstein := ⟨-B, A - B⟩
    have hh : w' ^ 3 = w ^ 3 := by
      ext <;> simp only [(eisenstein_cube_coords _).1, (eisenstein_cube_coords _).2] <;>
        dsimp [w', A, B] <;> ring
    exact ⟨w', hw.trans hh.symm, hD⟩

private theorem scale_ne_zero {e : ℤ} (he : e = 1 ∨ e = 2 ∨ e = 4) : e ≠ 0 := by
  rcases he with rfl | rfl | rfl <;> decide

private theorem not_three_dvd_of_coprime {a b : ℤ} (hab : IsCoprime a b)
    (hb : (3 : ℤ) ∣ b) : ¬ (3 : ℤ) ∣ a := fun ha =>
  prime_three.not_isUnit (hab.isUnit_of_dvd' ha hb)

set_option maxHeartbeats 800000 in
-- The parity cases elaborate several coprime factor splits and modular constraints.
open QuadraticAlgebra in
private theorem not_ramified_quadratic_cube {p : ℕ} (hp : p.Prime) {x e f u v c : ℤ}
    (hx : 3 < |x|) (hs : ScalePair e f) (hEven : e = 1 → (2 : ℤ) ∣ x)
    (ht : x - 1 = 9 * e * u ^ 3) (hc : x ^ 2 - x + 1 = c ^ 3)
    (hl : x + 1 = f * (p : ℤ) ^ 2 * v ^ 3) : False := by
  let α : Eisenstein := ⟨x, x - 1⟩
  have hα : IsCoprime α.re α.im := ⟨1, -1, by dsimp [α]; ring⟩
  have hn : α.norm = c ^ 3 := by rw [eisenstein_norm]; dsimp [α]; linear_combination hc
  have h9 : (9 : ℤ) ∣ α.im := ⟨e * u ^ 3, by dsimp [α]; linear_combination ht⟩
  have hRam : ¬ ramifier ∣ α := by
    rw [ramifier_dvd_iff]
    dsimp [α]
    change (9 : ℤ) ∣ x - 1 at h9
    omega
  obtain ⟨w, hw, hB3⟩ := eisenstein_cube_with_im_dvd_three hα hn h9 hRam
  let A := w.re
  let B := w.im
  let D := A - B
  let L := A + B
  let M := 2 * A - B
  let N := A - 2 * B
  have hAB : IsCoprime A B :=
    primitive_eisenstein_cube_root hα (by simpa using hw : α = 1 * w ^ 3)
  have hAD : IsCoprime A D := by
    obtain ⟨i, j, hij⟩ := hAB
    exact ⟨i + j, -j, by dsimp [D]; linear_combination hij⟩
  have hDB : IsCoprime D B := by simpa [D] using (coprime_sub_mul hAB.symm 1).symm
  have hA3 := not_three_dvd_of_coprime hAB hB3
  have hD3 := not_three_dvd_of_coprime hDB hB3
  have hT : x - 1 = 3 * A * B * D := by
    have hh := congrArg QuadraticAlgebra.im hw
    rw [(eisenstein_cube_coords w).2] at hh
    exact hh
  have hABD : A * B * D = 3 * e * u ^ 3 := by
    apply mul_left_cancel₀ (a := (3 : ℤ)) (by decide)
    linear_combination ht - hT
  have hx1 : x - 1 ≠ 0 := by
    intro h
    have hx' : x = 1 := by omega
    simp [hx'] at hx
  have hA0 : A ≠ 0 := fun h => hx1 (by rw [hT, h]; ring)
  have hB0 : B ≠ 0 := fun h => hx1 (by rw [hT, h]; ring)
  have hD0 : D ≠ 0 := fun h => hx1 (by rw [hT, h]; ring)
  have hA1 : A % 3 = 1 := by
    have hh := congrArg QuadraticAlgebra.re hw
    rw [(eisenstein_cube_coords w).1] at hh
    change x = A ^ 3 - 3 * A * B ^ 2 + B ^ 3 at hh
    have hh₁ := cube_mod_three A
    have hh₂ := cube_mod_three B
    change (3 : ℤ) ∣ B at hB3
    change (9 : ℤ) ∣ x - 1 at h9
    have h₃ : (3 : ℤ) ∣ (3 * A * B ^ 2) := ⟨A * B ^ 2, by ring⟩
    omega
  have hL1 : L % 3 = 1 := by dsimp [L]; change (3 : ℤ) ∣ B at hB3; omega
  have hN1 : N % 3 = 1 := by dsimp [N]; change (3 : ℤ) ∣ B at hB3; omega
  have hmod : L % 9 = N % 9 ∧ M % 9 = (2 * L) % 9 := by
    dsimp [L, M, N]
    change (3 : ℤ) ∣ B at hB3
    omega
  obtain ⟨hLM, hLN, hMN⟩ := trace_coprime hAB (by change ¬ (3 : ℤ) ∣ L; omega)
  have htr : L * M * N = f * (p : ℤ) ^ 2 * v ^ 3 := by
    have hr := congrArg QuadraticAlgebra.re hw
    rw [(eisenstein_cube_coords w).1] at hr
    change x = A ^ 3 - 3 * A * B ^ 2 + B ^ 3 at hr
    dsimp [L, M, N, D] at hT ⊢
    linear_combination hl - 2 * hr + hT
  have hEvenT : (2 : ℤ) ∣ x - 1 := by
    have hh : (2 : ℤ) ∣ A ∨ (2 : ℤ) ∣ B ∨ (2 : ℤ) ∣ D := by dsimp [D]; omega
    rw [hT]
    rcases hh with h | h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 3) B) D
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h (3 * A)) D
    · exact dvd_mul_of_dvd_right h _
  have hEF : (e = 2 ∧ f = 4) ∨ (e = 4 ∧ f = 2) := by
    rcases hs with h | h | h
    · have := hEven h.1
      omega
    · exact Or.inl h
    · exact Or.inr h
  have hef : e = 1 ∨ e = 2 ∨ e = 4 := scale_values hs
  have hff : f = 1 ∨ f = 2 ∨ f = 4 := scale_values (scale_swap hs)
  have hP := prime_int hp
  have no_both {r s : ℤ} (hg : IsCoprime r s) (hr : (p : ℤ) ∣ r) : ¬ (p : ℤ) ∣ s :=
    fun h => hP.not_isUnit (hg.isUnit_of_dvd' hr h)
  have traceCube {r s : ℤ} (hg : IsCoprime r s) (hr : ¬ (2 : ℤ) ∣ r)
      (hpr : ¬ (p : ℤ) ∣ r) (hh : r * s = f * (p : ℤ) ^ 2 * v ^ 3) :
      ∃ z : ℤ, r = z ^ 3 := by
    have hp' : IsCoprime ((p : ℤ) ^ 2) r := (hP.coprime_iff_not_dvd.mpr hpr).pow_left
    exact cube_factor (c := v) hg ((scale_coprime hff hr).mul_left hp').symm
      (mul_ne_zero (scale_ne_zero hff) (pow_ne_zero _ hP.ne_zero)) (by linear_combination hh)
  have traceScaled {r s : ℤ} (hg : IsCoprime r s) (hs' : ¬ (2 : ℤ) ∣ s)
      (hpr : ¬ (p : ℤ) ∣ r) (hh : r * s = f * (p : ℤ) ^ 2 * v ^ 3) :
      ∃ z : ℤ, r = f * z ^ 3 := by
    obtain ⟨t, ht⟩ : f ∣ r :=
      (scale_coprime hff hs').dvd_of_dvd_mul_right ⟨_, by rw [hh, mul_assoc]⟩
    rw [ht] at hg hh
    have hh' : t * s = (p : ℤ) ^ 2 * v ^ 3 := by
      apply mul_left_cancel₀ (scale_ne_zero hff)
      linear_combination hh
    have hg' := hP.coprime_iff_not_dvd.mpr (fun hd : (p : ℤ) ∣ t =>
      hpr (ht ▸ dvd_mul_of_dvd_right hd f))
    obtain ⟨z, hz⟩ := cube_factor hg.of_mul_left_right hg'.pow_left.symm
      (pow_ne_zero _ hP.ne_zero) hh'
    exact ⟨z, by rw [ht, hz]⟩
  have coeffCube {r s : ℤ} (hg : IsCoprime r s) (hr : ¬ (2 : ℤ) ∣ r)
      (hr3 : ¬ (3 : ℤ) ∣ r) (hh : r * s = 3 * e * u ^ 3) :
      ∃ z : ℤ, r = z ^ 3 :=
    cube_factor hg ((prime_three.coprime_iff_not_dvd.mpr hr3).mul_left
      (scale_coprime hef hr)).symm (mul_ne_zero (by decide) (scale_ne_zero hef)) hh
  -- When the coefficient of ω is even, two consecutive linear forms are already cubes.
  by_cases hB2 : (2 : ℤ) ∣ B
  · have hA2 : ¬ (2 : ℤ) ∣ A := fun ha =>
      prime_two.not_isUnit (hAB.isUnit_of_dvd' ha hB2)
    have hD2 : ¬ (2 : ℤ) ∣ D := by dsimp [D]; omega
    have hL2 : ¬ (2 : ℤ) ∣ L := by dsimp [L]; omega
    have hN2 : ¬ (2 : ℤ) ∣ N := by dsimp [N]; omega
    obtain ⟨a, ha⟩ := coeffCube (hAB.mul_right hAD) hA2 hA3 (by linear_combination hABD)
    obtain ⟨d, hd⟩ := coeffCube (hAD.symm.mul_right hDB) hD2 hD3 (by linear_combination hABD)
    by_cases hpL : (p : ℤ) ∣ L
    · obtain ⟨n, hn⟩ := traceCube (hLN.symm.mul_right hMN.symm) hN2
        (no_both hLN hpL) (by linear_combination htr)
      change N = n ^ 3 at hn
      have hdn : d ≠ 0 := fun he => hD0 (by simp [hd, he])
      have eq := eq_of_cube_add_cube_eq_two_mul_cube (a := a) (b := n) hdn
        (by dsimp [D, N] at hd hn; linear_combination hd * 2 - ha - hn)
      exact hB0 (by rw [eq] at ha; dsimp [N] at hn; omega)
    · obtain ⟨l, hl'⟩ := traceCube (hLM.mul_right hLN) hL2 hpL (by linear_combination htr)
      change L = l ^ 3 at hl'
      change D = d ^ 3 at hd
      have han : a ≠ 0 := fun he => hA0 (by simp [ha, he])
      have eq := eq_of_cube_add_cube_eq_two_mul_cube (a := l) (b := d) han
        (by dsimp [D, L] at hd hl'; linear_combination ha * 2 - hd - hl')
      exact hB0 (by rw [eq] at hl'; dsimp [L, D] at hl' hd; omega)
  -- Otherwise exactly one of the outer trace factors is even. The congruences modulo
  -- nine force the middle trace factor to be a cube and the odd outer factor to carry p².
  have hM2 : ¬ (2 : ℤ) ∣ M := by dsimp [M]; omega
  have process {R S E O : ℤ}
      (hR : R ≠ 0) (hS2 : ¬ (2 : ℤ) ∣ S) (hO2 : ¬ (2 : ℤ) ∣ O)
      (hO1 : O % 3 = 1) (hEm : E % 9 = O % 9) (hMm : M % 9 = (2 * O) % 9)
      (hSR : IsCoprime S R)
      (hME : IsCoprime M E) (hMO : IsCoprime M O) (hEO : IsCoprime E O)
      (hSum : M = R + S) (hO : M = -S → O = -5 * S)
      (hPR : R * (S * B) = 3 * e * u ^ 3) (hS3 : ¬ (3 : ℤ) ∣ S)
      (hR3 : ¬ (3 : ℤ) ∣ R) (hSB : IsCoprime S B) (hRB : IsCoprime R B)
      (hProd : E * (M * O) = f * (p : ℤ) ^ 2 * v ^ 3) : False := by
    have hMO2 : ¬ (2 : ℤ) ∣ M * O := fun hh => (prime_two.dvd_or_dvd hh).elim hM2 hO2
    by_cases hpM : (p : ℤ) ∣ M
    · obtain ⟨o, ho⟩ := traceCube (hEO.symm.mul_right hMO.symm) hO2
        (no_both hMO hpM) (by linear_combination hProd)
      obtain ⟨k, hk⟩ := traceScaled (hME.symm.mul_right hEO) hMO2 (no_both hME hpM) hProd
      have hmo := cube_mod_nine o
      have hmk := cube_mod_nine k
      rcases hEF with ⟨_, hF⟩ | ⟨_, hF⟩ <;> rw [hF] at hk <;> omega
    obtain ⟨m, hm⟩ := traceCube (hME.mul_right hMO) hM2 hpM (by linear_combination hProd)
    have hmodm := cube_mod_nine m
    have hO4 : O % 9 = 4 := by omega
    have hpO : (p : ℤ) ∣ O := by
      by_contra ho
      obtain ⟨o, ho'⟩ := traceCube (hEO.symm.mul_right hMO.symm) hO2 ho
        (by linear_combination hProd)
      have hh := cube_mod_nine o
      omega
    obtain ⟨k, hk⟩ := traceScaled (hME.symm.mul_right hEO) hMO2 (no_both hEO.symm hpO) hProd
    have he2 : e = 2 := by
      have hmk := cube_mod_nine k
      rcases hEF with h | ⟨_, hF⟩
      · exact h.1
      · rw [hF] at hk
        omega
    have hSB2 : ¬ (2 : ℤ) ∣ S * B := fun hh => (prime_two.dvd_or_dvd hh).elim hS2 hB2
    obtain ⟨r', hr'⟩ : e ∣ R := (scale_coprime hef hSB2).dvd_of_dvd_mul_right
      ⟨3 * u ^ 3, by rw [hPR]; ring⟩
    have hRcube : ∃ r : ℤ, R = 2 * r ^ 3 := by
      have hg := hSR.symm.mul_right hRB
      rw [hr'] at hg hPR
      have hprod : r' * (S * B) = 3 * u ^ 3 := by
        apply mul_left_cancel₀ (scale_ne_zero hef)
        linear_combination hPR
      have h3 : ¬ (3 : ℤ) ∣ r' := fun hh => hR3 (hr' ▸ dvd_mul_of_dvd_right hh e)
      obtain ⟨r, hr⟩ := cube_factor hg.of_mul_left_right
        (prime_three.coprime_iff_not_dvd.mpr h3).symm (by decide) hprod
      exact ⟨r, by rw [hr', hr, he2]⟩
    obtain ⟨s, hsc⟩ := coeffCube (hSR.mul_right hSB) hS2 hS3 (by linear_combination hPR)
    obtain ⟨r, hrc⟩ := hRcube
    have hr0 : r ≠ 0 := fun he => hR (by simp [hrc, he])
    have heq := eq_of_cube_add_cube_eq_two_mul_cube (a := m) (b := -s) hr0
      (by linear_combination hSum - hm + hsc + hrc)
    have hEq : M = -S := by rw [hm, hsc, heq]; ring
    have hU := Int.isUnit_iff.mp (hSR.isUnit_of_dvd' (dvd_refl S)
      ⟨-2, by omega⟩)
    have hd : (p : ℤ) ^ 2 ∣ O := by
      apply hP.pow_dvd_of_dvd_mul_right 2 (b := E * M)
        (fun hh => (hP.dvd_or_dvd hh).elim (no_both hEO.symm hpO) (no_both hMO.symm hpO))
      exact ⟨f * v ^ 3, by linear_combination hProd⟩
    have h5 : (p : ℤ) ^ 2 ∣ 5 := by
      rw [hO hEq] at hd
      rcases hU with h | h <;> rw [h] at hd <;> simpa using hd
    have hpd : (p : ℤ) ∣ 5 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h5
    have hp5 : p ∣ 5 := by exact_mod_cast hpd
    have hpEq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hp5
    subst p
    norm_num at h5
  by_cases hA2 : (2 : ℤ) ∣ A
  · apply process (R := A) (S := D) (E := N) (O := L)
      hA0 (by dsimp [D]; omega) (by dsimp [L]; omega) hL1 hmod.1.symm hmod.2
      hAD.symm hMN hLM.symm hLN.symm (by dsimp [D, M]; ring)
      (by dsimp [D, M, L]; omega) (by linear_combination hABD) hD3 hA3 hDB hAB
      (by linear_combination htr)
  · apply process (R := D) (S := A) (E := L) (O := N)
      hD0 hA2 (by dsimp [N]; omega) hN1 hmod.1
      (hmod.2.trans (Int.ModEq.mul_left 2 hmod.1))
      hAD hLM.symm hMN hLN (by dsimp [D, M]; ring)
      (by dsimp [D, M, N]; omega) (by linear_combination hABD) hA3 hD3 hAB hDB
      (by linear_combination htr)

private theorem scaled_cubic_side_add {p : ℕ} (hp : p.Prime) {x e a : ℤ}
    (he : e = 1 ∨ e = 2 ∨ e = 4) (h3 : ¬ (3 : ℤ) ∣ x + 1)
    (h : x ^ 3 + 1 = e * (p : ℤ) ^ 2 * a ^ 3) :
    (∃ u : ℤ, x + 1 = e * u ^ 3) ∨
      (∃ u v : ℤ, x ^ 2 - x + 1 = u ^ 3 ∧ x + 1 = e * (p : ℤ) ^ 2 * v ^ 3) := by
  rcases scaled_cubic_side hp (x := -x) (a := -a) he (by omega)
      (by linear_combination -h) with ⟨u, hu⟩ | ⟨u, v, hu, hv⟩
  · exact Or.inl ⟨-u, by linear_combination -hu⟩
  · exact Or.inr ⟨u, -v, by linear_combination hu, by linear_combination -hv⟩

private theorem not_scaled_cubic_sides {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x e f u v : ℤ} (hx : 3 < |x|) (hs : ScalePair e f) (he : e = 1 → (2 : ℤ) ∣ x)
    (hu : x ^ 3 - 1 = e * (p : ℤ) ^ 2 * u ^ 3) (hv : x ^ 3 + 1 = f * (q : ℤ) ^ 2 * v ^ 3) :
    False := by
  by_cases h3 : (3 : ℤ) ∣ x
  · rcases scaled_cubic_side hp (scale_values hs) (by omega) hu with ⟨a, ha⟩ | ⟨a, _, ha, _⟩ <;>
      rcases scaled_cubic_side_add hq (scale_values (scale_swap hs)) (by omega) hv with
        ⟨b, hb⟩ | ⟨b, _, hb, _⟩
    · exact not_scaled_linear_pair hx hs ha hb
    · exact not_scaled_linear_and_quadratic hx h3 (scale_values hs) ha hb
    · exact not_scaled_linear_and_quadratic (x := -x) (u := -b) (v := a)
        (by simpa using hx) (dvd_neg.mpr h3) (scale_values (scale_swap hs))
        (by linear_combination -hb) (by linear_combination ha)
    · exact not_two_quadratic_cubes hx ha hb
  have aligned {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {x e f u v : ℤ}
      (hx : 3 < |x|) (hs : ScalePair e f) (he : e = 1 → (2 : ℤ) ∣ x)
      (h3 : (3 : ℤ) ∣ x - 1)
      (hu : x ^ 3 - 1 = e * (p : ℤ) ^ 2 * u ^ 3) (hv : x ^ 3 + 1 = f * (q : ℤ) ^ 2 * v ^ 3) :
      False := by
    obtain ⟨a, ha⟩ := ramified_cubic_side hp (scale_values hs) h3 hx hu
    rcases scaled_cubic_side_add hq (scale_values (scale_swap hs)) (by omega) hv with
      ⟨b, hb⟩ | ⟨b, w, hb, hw⟩
    · exact not_ramified_linear_pair hx hs ha hb
    · exact not_ramified_quadratic_cube hq hx hs he ha hb hw
  by_cases hx3 : (3 : ℤ) ∣ x - 1
  · exact aligned hp hq hx hs he hx3 hu hv
  · refine aligned hq hp (x := -x) (u := -v) (v := -u) (by simpa using hx)
      (scale_swap hs) ?_ ?_ ?_ ?_
    · intro hf
      have h : e = 1 := by rcases hs with h | h | h <;> omega
      exact dvd_neg.mpr (he h)
    · omega
    · linear_combination -hv
    · linear_combination -hu

private theorem prime_square_dvd_of_dvd {p q : ℕ} {r a : ℤ} (hr : Prime r)
    (hd : r ∣ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3) :
    r ^ 2 ∣ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
  rcases hr.dvd_or_dvd hd with h | h
  · rcases hr.dvd_or_dvd h with h | h
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow h) 2) _) _
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow h) 2) _) _
  · apply dvd_mul_of_dvd_right _ _
    calc
      r ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow h) 2
      _ ∣ a ^ 3 := pow_dvd_pow _ (by decide)

/-- **$x^6 - 1$ is not $p^2 q^2$ times a nonzero cube.** For all primes $p$, $q$ and all integers
$x$ and $a$ with $a \ne 0$, $x^6 - 1 \ne p^2 q^2 a^3$.

Source: Jialai She, *Nonexistence of Consecutive Powerful Triplets Around Cubes
with Prime-Square Factors*, INTEGERS 25 (2025), Article A103, Corollary 1
(`integers-2025-A103-cor-1`). -/
public theorem pow_six_sub_one_ne_prime_sq_mul_prime_sq_mul_cube
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (x a : ℤ) (ha : a ≠ 0) :
    x ^ 6 - 1 ≠ (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 := by
  intro h
  by_cases hx : 3 < |x|
  · obtain ⟨e, f, u, v, hs, he, h' | h'⟩ := scaled_sides_of_sixth_power hp hq hx h
    · exact not_scaled_cubic_sides hp hq hx hs he h'.1 h'.2
    · exact not_scaled_cubic_sides hq hp hx hs he h'.1 h'.2
  have hr7 : Prime (7 : ℤ) := by exact_mod_cast prime_int (by decide : Nat.Prime 7)
  have h7 (hh : (7 : ℤ) ∣ x ^ 6 - 1) : (49 : ℤ) ∣ x ^ 6 - 1 := by
    rw [h] at hh ⊢
    exact prime_square_dvd_of_dvd hr7 hh
  have hp0 := (prime_int hp).ne_zero
  have hq0 := (prime_int hq).ne_zero
  have hne : (p : ℤ) ^ 2 * (q : ℤ) ^ 2 * a ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hq0)) (pow_ne_zero _ ha)
  have hpD : (p : ℤ) ∣ x ^ 6 - 1 := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
  have ⟨hx₁, hx₂⟩ := abs_le.mp (le_of_not_gt hx)
  interval_cases x
  · exact (by decide : ¬ (49 : ℤ) ∣ (-3 : ℤ) ^ 6 - 1) (h7 (by decide))
  · exact (by decide : ¬ (49 : ℤ) ∣ (-2 : ℤ) ^ 6 - 1) (h7 (by decide))
  · exact hne (by linear_combination -h)
  · have hh : (p : ℤ) ∣ -1 := by simpa using hpD
    exact (prime_int hp).not_isUnit (isUnit_of_dvd_unit hh (by simp))
  · exact hne (by linear_combination -h)
  · exact (by decide : ¬ (49 : ℤ) ∣ (2 : ℤ) ^ 6 - 1) (h7 (by decide))
  · exact (by decide : ¬ (49 : ℤ) ∣ (3 : ℤ) ^ 6 - 1) (h7 (by decide))

end MetaMathlibExt
