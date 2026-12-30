/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_fermatLastTheoremFive.lean`
and
`P2M/Sol/S_fermatLastTheoremFive.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.QuadraticForms.GoldenOrderEquiv

/-!
# Fermat's Last Theorem for exponent 5

This file proves `fermatLastTheoremFive : FermatLastTheoremFor 5`.

The proof works in `QuadraticAlgebra ℤ 1 1`, the ring `ℤ[φ]` with `φ ^ 2 = φ + 1`, where
`φ = (1 + √5) / 2`. A norm-Euclidean division makes this ring a Euclidean domain, hence a
unique factorization domain. Its units are `± φ ^ n`, and a unit congruent to an integer
modulo `5` is a fifth power. With these facts:

* the first case (`5` divides none of `x`, `y`, `z`) follows from a computation in
  `ZMod 25`;
* the second case, with `5` dividing the even variable or an odd variable, is refuted by
  two infinite descents. Each descent step factors `a ^ 2 - 5 * b ^ 2 = w ^ 5` (or `4 * w ^ 5`)
  over `ℤ[φ]` as a fifth power and produces a smaller solution of the same shape.

All auxiliary definitions and lemmas are private.
-/

@[expose] public section

namespace FermatLastTheoremFive

private theorem prime_five : Prime (5 : ℤ) := by norm_num

/-- The ring `ℤ[φ]`, `φ = (1 + √5) / 2`, as Mathlib's quadratic algebra. -/
private abbrev Zphi := QuadraticAlgebra ℤ 1 1

namespace Zphi

open QuadraticAlgebra

private scoped instance : IsDomain Zphi := goldenEquiv.toMulEquiv.isDomain _

private theorem norm_ne_zero {z : Zphi} (hz : z ≠ 0) : norm z ≠ 0 := fun h => by
  have h' := algebraMap_norm_eq_mul_star z
  rw [h, map_zero, eq_comm, mul_eq_zero, star_eq_zero, or_self] at h'
  exact hz h'

private theorem exists_two_mul_abs_sub_mul_le (v : ℤ) {d : ℤ} (hd : d ≠ 0) :
    ∃ q : ℤ, 2 * |v - d * q| ≤ |d| := by
  have h1 := Int.emod_add_mul_ediv (2 * v + |d|) (2 * d)
  have h2 := Int.emod_nonneg (2 * v + |d|) (by omega : 2 * d ≠ 0)
  have h3 := Int.emod_lt_abs (2 * v + |d|) (by omega : 2 * d ≠ 0)
  rw [abs_mul, abs_two] at h3
  refine ⟨(2 * v + |d|) / (2 * d), ?_⟩
  rcases abs_cases (v - d * ((2 * v + |d|) / (2 * d))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rw [h] <;> linarith

private theorem abs_lt_of_mul_eq_norm {N R e₁ e₂ : ℤ} (hN : N ≠ 0) (h₁ : 2 * |e₁| ≤ |N|)
    (h₂ : 2 * |e₂| ≤ |N|) (h : R * N = e₁ ^ 2 + e₁ * e₂ - e₂ ^ 2) : |R| < |N| := by
  have hs₁ : 4 * e₁ ^ 2 ≤ N ^ 2 := by nlinarith [abs_nonneg e₁, sq_abs e₁, sq_abs N]
  have hs₂ : 4 * e₂ ^ 2 ≤ N ^ 2 := by nlinarith [abs_nonneg e₂, sq_abs e₂, sq_abs N]
  have hN2 : 0 < N ^ 2 := by positivity
  have hlt : |R| * |N| < |N| * |N| := by
    rw [← abs_mul, abs_mul_abs_self, h, abs_lt]
    constructor <;> nlinarith [sq_nonneg (e₁ - 2 * e₂), sq_nonneg (2 * e₁ + e₂)]
  exact lt_of_mul_lt_mul_right hlt (abs_nonneg N)

private theorem exists_abs_norm_sub_mul_lt (a : Zphi) {b : Zphi} (hb : b ≠ 0) :
    ∃ q : Zphi, |norm (a - b * q)| < |norm b| := by
  have hn := norm_ne_zero hb
  obtain ⟨q₁, h₁⟩ := exists_two_mul_abs_sub_mul_le (a * star b).re hn
  obtain ⟨q₂, h₂⟩ := exists_two_mul_abs_sub_mul_le (a * star b).im hn
  refine ⟨⟨q₁, q₂⟩, abs_lt_of_mul_eq_norm hn h₁ h₂ ?_⟩
  simp [norm_def]
  ring

/-- The Euclidean structure of `ℤ[φ]`, built like
`QuadraticAlgebra.SmallDiscriminant.euclideanDomain`, which treats negative discriminants. -/
private noncomputable scoped instance : EuclideanDomain Zphi := by
  classical
  let div (x y : Zphi) := if hy : y = 0 then 0 else (exists_abs_norm_sub_mul_lt x hy).choose
  exact { (inferInstance : CommRing Zphi), (inferInstance : Nontrivial Zphi) with
    quotient := div
    remainder := fun x y => x - y * div x y
    quotient_zero := by simp [div]
    quotient_mul_add_remainder_eq := fun x y => by ring
    r := fun x y => (norm x).natAbs < (norm y).natAbs
    r_wellFounded := (measure fun x : Zphi => (norm x).natAbs).wf
    remainder_lt := fun x {y} hy => by
      dsimp only [div]
      rw [dite_eq_right hy, ← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
      exact (exists_abs_norm_sub_mul_lt x hy).choose_spec
    mul_left_not_lt := fun x {y} hy => by
      rw [map_mul, Int.natAbs_mul, not_lt]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_ne_zero hy)) }

private theorem omega_mul_omega_sub_one : (omega : Zphi) * (omega - 1) = 1 := by
  ext <;> simp

private theorem omega_pow_succ (n : ℕ) :
    (omega : Zphi) ^ (n + 1) = ⟨(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [Nat.fib_add_two]

private theorem im_omega_pow (n : ℕ) : ((omega : Zphi) ^ n).im = (Nat.fib n : ℤ) := by
  cases n with
  | zero => simp
  | succ k => rw [omega_pow_succ]

private theorem five_dvd_of_five_dvd_fib {n : ℕ} (h5 : 5 ∣ Nat.fib n) : 5 ∣ n := by
  by_contra h
  have h1 := Nat.fib_gcd 5 n
  rw [(Nat.prime_five.coprime_iff_not_dvd).mpr h, show Nat.fib 5 = 5 from rfl,
    Nat.gcd_eq_left h5] at h1
  simp at h1

private theorem eq_pow_five_of_isUnit_of_congruent (u : Zphi) (hu : IsUnit u)
    (h5 : (5 : ℤ) ∣ u.im) : ∃ v : Zphi, u = v ^ 5 := by
  obtain ⟨n, hn⟩ := exists_omega_pow_of_isUnit u hu
  have hfib : (5 : ℤ) ∣ Nat.fib n := by
    rw [← im_omega_pow]
    obtain hn | hn | hn | hn := hn
    · rwa [← hn]
    · simpa [hn] using h5
    all_goals
      obtain ⟨s, hs⟩ := h5
      have hre := congrArg QuadraticAlgebra.re hn
      have him := congrArg QuadraticAlgebra.im hn
      simp only [re_mul, im_mul, re_one, im_one, re_neg, im_neg, one_mul, neg_zero] at hre him
      generalize (omega ^ n : Zphi).re = A at hre him
      generalize (omega ^ n : Zphi).im = B at hre him ⊢
    · exact ⟨s * (B ^ 2 - A ^ 2 - A * B), by
        linear_combination -B * hre + A * him + (B ^ 2 - A ^ 2 - A * B) * hs⟩
    · exact ⟨s * (A ^ 2 + A * B - B ^ 2), by
        linear_combination B * hre - A * him + (A ^ 2 + A * B - B ^ 2) * hs⟩
  obtain ⟨k, rfl⟩ := five_dvd_of_five_dvd_fib (by exact_mod_cast hfib)
  have hinv : (omega : Zphi) ^ (5 * k) * (omega - 1) ^ (5 * k) = 1 := by
    rw [← mul_pow, omega_mul_omega_sub_one, one_pow]
  obtain hn | hn | hn | hn := hn
  · exact ⟨omega ^ k, by rw [hn]; ring⟩
  · exact ⟨-omega ^ k, by rw [hn]; ring⟩
  · exact ⟨(omega - 1) ^ k, by linear_combination (omega - 1) ^ (5 * k) * hn - u * hinv⟩
  · exact ⟨-(omega - 1) ^ k, by linear_combination (omega - 1) ^ (5 * k) * hn - u * hinv⟩

private theorem pow_five_congr_int (z : Zphi) :
    ∃ m : ℤ, (5 : Zphi) ∣ (z ^ 5 - (m : Zphi)) := by
  refine ⟨z.re ^ 5 + 3 * z.im ^ 5,
    ⟨⟨2 * z.re ^ 3 * z.im ^ 2 + 2 * z.re ^ 2 * z.im ^ 3 + 2 * z.re * z.im ^ 4,
      z.re ^ 4 * z.im + 2 * z.re ^ 3 * z.im ^ 2 + 4 * z.re ^ 2 * z.im ^ 3 +
        3 * z.re * z.im ^ 4 + z.im ^ 5⟩, ?_⟩⟩
  ext <;> simp [pow_succ] <;> ring

/-- A Bézout combination of `z` and its conjugate, with conjugate coefficients `u ± v * √5`. -/
private theorem mul_add_mul_star (z : Zphi) (u v : ℤ) :
    (⟨u - v, 2 * v⟩ : Zphi) * z + ⟨u + v, -(2 * v)⟩ * star z =
      ((u * (2 * z.re + z.im) + v * (5 * z.im) : ℤ) : Zphi) := by
  ext <;> simp <;> ring

private theorem eq_pow_five_of_conj_mul (z : Zphi) (w : ℤ)
    (hcop : IsCoprime z (star z)) (hw : norm z = w ^ 5) (h5 : ¬(5 : ℤ) ∣ norm z)
    (h5im : (5 : ℤ) ∣ z.im) :
    ∃ β : Zphi, z = β ^ 5 := by
  have h : z * star z = (w : Zphi) ^ 5 := by
    rw [← algebraMap_norm_eq_mul_star, hw]
    simp
  obtain ⟨β, ε, hz⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  obtain ⟨n, t, ht⟩ := pow_five_congr_int β
  have hn : ¬(5 : ℤ) ∣ n := by
    rintro ⟨s, rfl⟩
    refine h5 ⟨5 * norm ((t + (s : Zphi)) * (ε : Zphi)), ?_⟩
    have hz' : z = 5 * ((t + (s : Zphi)) * (ε : Zphi)) := by
      rw [← hz]; push_cast at ht; linear_combination (ε : Zphi) * ht
    rw [hz', map_mul, show norm (5 : Zphi) = 5 * 5 from rfl]
    ring
  have hε : (5 : ℤ) ∣ (ε : Zphi).im := by
    obtain ⟨s, hs⟩ := h5im
    refine (prime_five.dvd_mul.mp ⟨s - (t * (ε : Zphi)).im, ?_⟩).resolve_left hn
    have hz' : z = (n : Zphi) * (ε : Zphi) + 5 * (t * (ε : Zphi)) := by
      rw [← hz]; linear_combination (ε : Zphi) * ht
    have him := congrArg QuadraticAlgebra.im hz'
    simp at him ⊢
    linarith
  obtain ⟨v, hv⟩ := eq_pow_five_of_isUnit_of_congruent ε ε.isUnit hε
  exact ⟨β * v, by rw [← hz, hv]; ring⟩

end Zphi

/-- If `5` divides `A`, `B` and `c ^ 4 + A * c ^ 2 * d ^ 2 + B * d ^ 4`, then `5 ∣ c`. This is used
for the quartic forms `c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4` and
`q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4`. -/
private theorem five_dvd_quartic {A B c d : ℤ} (hA : (5 : ℤ) ∣ A) (hB : (5 : ℤ) ∣ B)
    (h : (5 : ℤ) ∣ c ^ 4 + A * c ^ 2 * d ^ 2 + B * d ^ 4) : (5 : ℤ) ∣ c := by
  rw [Int.dvd_add_left (hB.mul_right _), mul_assoc, Int.dvd_add_left (hA.mul_right _)] at h
  exact prime_five.dvd_of_dvd_pow h

private theorem isCoprime_five_pow_mul_quartic {A B c d : ℤ} (n : ℕ) (hcop : IsCoprime c d)
    (h5c : ¬(5 : ℤ) ∣ c) (hA : (5 : ℤ) ∣ A) (hB : (5 : ℤ) ∣ B) :
    IsCoprime (5 ^ n * d) (c ^ 4 + A * c ^ 2 * d ^ 2 + B * d ^ 4) := by
  refine IsCoprime.mul_left
    (prime_five.coprime_iff_not_dvd.mpr fun h => h5c (five_dvd_quartic hA hB h)).pow_left ?_
  convert (hcop.symm.pow_right (n := 4)).add_mul_left_right (A * c ^ 2 * d + B * d ^ 3) using 1
  ring

private theorem isCoprime_two_mul_five_pow_mul_quartic {A B c d : ℤ} (n : ℕ)
    (hcop : IsCoprime c d) (hodd : Odd (c + d)) (h5c : ¬(5 : ℤ) ∣ c) (hA : (5 : ℤ) ∣ A)
    (hB : (5 : ℤ) ∣ B) (hA2 : Even A) (hB2 : Odd B) :
    IsCoprime (2 * 5 ^ n * d) (c ^ 4 + A * c ^ 2 * d ^ 2 + B * d ^ 4) := by
  rw [mul_assoc]
  refine IsCoprime.mul_left ?_ (isCoprime_five_pow_mul_quartic n hcop h5c hA hB)
  have h : Odd (c ^ 4 + A * c ^ 2 * d ^ 2 + B * d ^ 4) := by
    simp only [← Int.not_even_iff_odd, parity_simps] at *
    tauto
  obtain ⟨t, ht⟩ := h
  exact ⟨-t, 1, by rw [ht]; ring⟩

private theorem quartic_eq_of_odd {c d : ℤ} (hc : Odd c) (hd : Odd d) :
    ∃ t : ℤ, c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 = 16 * (2 * t + 1) := by
  obtain ⟨a, ha⟩ := Int.eight_dvd_sq_sub_one_of_odd hc
  obtain ⟨b, hb⟩ := Int.eight_dvd_sq_sub_one_of_odd hd
  refine ⟨2 * a ^ 2 + 3 * a + 20 * a * b + 5 * b + 10 * b ^ 2, ?_⟩
  rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, show d ^ 4 = (d ^ 2) ^ 2 by ring,
    eq_add_of_sub_eq ha, eq_add_of_sub_eq hb]
  ring

open QuadraticAlgebra Zphi in
/-- The fifth-power step in `ℤ[φ]`: if `z` is prime to its conjugate, has fifth-power norm,
`5 ∤ 2 * z.re + z.im`, `25 ∣ z.im` and `0 < z.im`, then `z = β ^ 5`. The conclusion is stated in
the coordinates `c = 2 * β.re + β.im` and `d = β.im`, which satisfy the two coordinate identities,
have equal parity, and obey `5 ∤ c`, `5 ∣ d` and `0 < d`. -/
private theorem exists_pow_five_coords (z : Zphi) (w : ℤ) (hcop : IsCoprime z (star z))
    (hw : norm z = w ^ 5) (h5 : ¬(5 : ℤ) ∣ 2 * z.re + z.im) (h25 : (25 : ℤ) ∣ z.im)
    (hpos : 0 < z.im) :
    ∃ c d : ℤ, 16 * (2 * z.re + z.im) = c * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4) ∧
      16 * z.im = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) ∧
      (Even c ↔ Even d) ∧ ¬(5 : ℤ) ∣ c ∧ (5 : ℤ) ∣ d ∧ 0 < d := by
  obtain ⟨s, hs⟩ := h25
  have h5N : ¬(5 : ℤ) ∣ norm z := fun ⟨t, ht⟩ => h5 <| prime_five.dvd_of_dvd_pow (n := 2)
    ⟨4 * t + z.im ^ 2, by rw [norm_def] at ht; linear_combination 4 * ht⟩
  obtain ⟨β, hβ⟩ := eq_pow_five_of_conj_mul z w hcop hw h5N ⟨5 * s, by rw [hs]; ring⟩
  have hc : 16 * (2 * z.re + z.im) = (2 * β.re + β.im) *
      ((2 * β.re + β.im) ^ 4 + 50 * (2 * β.re + β.im) ^ 2 * β.im ^ 2 + 125 * β.im ^ 4) := by
    rw [hβ]; simp [pow_succ]; ring
  have hd : 16 * z.im = 5 * β.im *
      ((2 * β.re + β.im) ^ 4 + 10 * (2 * β.re + β.im) ^ 2 * β.im ^ 2 + 5 * β.im ^ 4) := by
    rw [hβ]; simp [pow_succ]; ring
  generalize hcdef : 2 * β.re + β.im = c at hc hd
  generalize β.im = d at hc hd hcdef
  have h5c : ¬(5 : ℤ) ∣ c := fun h => h5 <| by
    have := hc ▸ h.mul_right (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4)
    omega
  refine ⟨c, d, hc, hd, by rw [← hcdef]; simp [parity_simps], h5c, ?_, ?_⟩
  · refine (prime_five.dvd_mul.mp (?_ : 5 ∣ d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)))
      |>.resolve_right fun h => h5c (five_dvd_quartic (by norm_num) dvd_rfl h)
    exact ⟨16 * s, by linarith⟩
  · by_contra! hle
    nlinarith [mul_nonneg (neg_nonneg.mpr hle)
      (by positivity : 0 ≤ c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)]

open QuadraticAlgebra Zphi in
private theorem key_lemma_int {a b w : ℤ} (hab : IsCoprime a b) (ha : Odd a)
    (hb : Even b) (h5a : ¬(5 : ℤ) ∣ a) (h25b : (25 : ℤ) ∣ b) (hbpos : 0 < b)
    (hw : a ^ 2 - 5 * b ^ 2 = w ^ 5) :
    ∃ c d : ℤ, b = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) ∧
      IsCoprime c d ∧ Odd c ∧ Even d ∧ ¬(5 : ℤ) ∣ c ∧ (5 : ℤ) ∣ d ∧ 0 < d := by
  let z : Zphi := ⟨a - b, 2 * b⟩
  have hnorm : norm z = a ^ 2 - 5 * b ^ 2 := by simp only [z, norm_def]; ring
  have hcop : IsCoprime z (star z) := by
    obtain ⟨u, v, huv⟩ :=
      (prime_five.coprime_iff_not_dvd.mpr h5a).symm.mul_right hab
    obtain ⟨k, hk⟩ : Odd (norm z) := by
      rw [hnorm]
      exact ha.pow.sub_even ((hb.pow_of_ne_zero two_ne_zero).mul_left 5)
    have h2 := mul_add_mul_star z u v
    rw [show u * (2 * z.re + z.im) + v * (5 * z.im) = 2 by
      simp only [z]; linear_combination 2 * huv] at h2
    have hN := algebraMap_norm_eq_mul_star z
    rw [hk] at hN
    refine ⟨-k * ⟨u - v, 2 * v⟩, z - k * ⟨u + v, -(2 * v)⟩, ?_⟩
    simp only [map_add, map_mul, eq_intCast, Int.cast_ofNat, map_one, map_ofNat] at hN h2
    linear_combination -(k : Zphi) * h2 - hN
  have hre : 2 * z.re + z.im = 2 * a := by simp only [z]; ring
  obtain ⟨c, d, hc, hd, hpar, h5c, h5d, hdpos⟩ := exists_pow_five_coords z w hcop
    (hnorm.trans hw) (by omega) (h25b.mul_left 2) (by simp only [z]; omega)
  rw [hre] at hc
  change 16 * (2 * b) = _ at hd
  have hdeven : Even d := by
    by_contra h
    obtain ⟨t, ht⟩ := quartic_eq_of_odd (Int.not_even_iff_odd.mp (hpar.not.mpr h))
      (Int.not_even_iff_odd.mp h)
    rw [ht] at hd
    have h1 : 2 * b = 5 * d * (2 * t + 1) := by linarith
    have h2 : Even (5 * d * (2 * t + 1)) := h1 ▸ even_two_mul b
    exact absurd h2 <| Int.not_even_iff_odd.mpr
      ((Odd.mul (by decide) (Int.not_even_iff_odd.mp h)).mul (odd_two_mul_add_one t))
  obtain ⟨c, rfl⟩ := even_iff_two_dvd.mp (hpar.mpr hdeven)
  obtain ⟨d, rfl⟩ := even_iff_two_dvd.mp hdeven
  replace hc : a = c * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4) := by linarith
  replace hd : b = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) := by linarith
  have hcodd : Odd c := (Int.odd_mul.mp (hc ▸ ha)).1
  refine ⟨c, d, hd, ?_, hcodd, ?_, fun h => h5c (h.mul_left 2), by omega, by omega⟩
  · exact (hab.of_isCoprime_of_dvd_left (Dvd.intro _ hc.symm)).of_isCoprime_of_dvd_right
      ⟨5 * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4), by rw [hd]; ring⟩
  · by_contra h
    refine absurd ha (Int.not_odd_iff_even.mpr (hc ▸ Even.mul_left ?_ c))
    simp only [← Int.not_even_iff_odd, parity_simps] at *
    tauto

open QuadraticAlgebra Zphi in
private theorem key_lemma_half {a b w : ℤ} (hab : IsCoprime a b) (ha : Odd a)
    (hb : Odd b) (h5a : ¬(5 : ℤ) ∣ a) (h25b : (25 : ℤ) ∣ b) (hbpos : 0 < b)
    (hw : a ^ 2 - 5 * b ^ 2 = 4 * w ^ 5) :
    ∃ c d : ℤ, 16 * b = 5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4) ∧
      IsCoprime c d ∧ Odd c ∧ Odd d ∧ ¬(5 : ℤ) ∣ c ∧ (5 : ℤ) ∣ d ∧ 0 < d := by
  obtain ⟨k, hk⟩ := ha.sub_odd hb
  let z : Zphi := ⟨k, b⟩
  have hre : 2 * z.re + z.im = a := by simp only [z]; omega
  have hnorm : norm z = w ^ 5 := by
    have h : 4 * norm z = 4 * w ^ 5 := by
      rw [← hw, ← hre, norm_def]; ring
    linarith
  have hcop : IsCoprime z (star z) := by
    obtain ⟨u, v, huv⟩ :=
      (prime_five.coprime_iff_not_dvd.mpr h5a).symm.mul_right hab
    refine ⟨_, _, (mul_add_mul_star z u v).trans ?_⟩
    rw [hre, huv, Int.cast_one]
  obtain ⟨c, d, hc, hd, hpar, h5c, h5d, hdpos⟩ :=
    exists_pow_five_coords z w hcop hnorm (by rwa [hre]) h25b hbpos
  rw [hre] at hc
  change 16 * b = _ at hd
  have hdodd : Odd d := by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    obtain ⟨d, rfl⟩ := even_iff_two_dvd.mp h
    obtain ⟨c, rfl⟩ := even_iff_two_dvd.mp (hpar.mpr h)
    obtain ⟨m, hm⟩ := hb
    have : b = 2 * (5 * d * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)) := by linarith
    omega
  have hcodd : Odd c := by rwa [← Int.not_even_iff_odd, hpar, Int.not_even_iff_odd]
  refine ⟨c, d, hd, ?_, hcodd, hdodd, h5c, h5d, hdpos⟩
  obtain ⟨m, hm⟩ := hcodd
  obtain ⟨x, y, hxy⟩ : IsCoprime c 16 := by
    simpa using IsCoprime.pow_right (n := 4) (⟨1, -m, by rw [hm]; ring⟩ : IsCoprime c 2)
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨x + y * (u * (c ^ 4 + 50 * c ^ 2 * d ^ 2 + 125 * d ^ 4)),
    y * (v * 5 * (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)), ?_⟩
  linear_combination hxy + (16 * y) * huv - (y * u) * hc - (y * v) * hd

private theorem case_one {x y z : ℤ} (hx : ¬(5 : ℤ) ∣ x) (hy : ¬(5 : ℤ) ∣ y)
    (hz : ¬(5 : ℤ) ∣ z) : x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  have key : ∀ x y z : ZMod 25, 5 * x ≠ 0 → 5 * y ≠ 0 → 5 * z ≠ 0 → x ^ 5 + y ^ 5 ≠ z ^ 5 := by
    decide
  have hunit : ∀ a : ℤ, ¬(5 : ℤ) ∣ a → 5 * (a : ZMod 25) ≠ 0 := by
    intro a ha h
    have h25 := (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * a) 25).mp (by exact_mod_cast h)
    omega
  intro h
  exact key x y z (hunit x hx) (hunit y hy) (hunit z hz) (by exact_mod_cast congrArg Int.cast h)

private def IsFifthPower (n : ℤ) : Prop := ∃ m : ℤ, n = m ^ 5

/-- The common start of both descents: for coprime `p` and `q`, if
`2 * p * (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4)` is the fifth power of a multiple of `5`, then
`p = 5 * r` with `5 ∣ r`. -/
private theorem exists_eq_five_mul {p q n : ℤ} (hpq : IsCoprime p q) (h5n : (5 : ℤ) ∣ n)
    (h : 2 * p * (p ^ 4 + 10 * p ^ 2 * q ^ 2 + 5 * q ^ 4) = n ^ 5) :
    ∃ r : ℤ, p = 5 * r ∧ IsCoprime q r ∧ ¬(5 : ℤ) ∣ q ∧ (5 : ℤ) ∣ r ∧
      2 * 5 ^ 2 * r * (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4) = n ^ 5 := by
  have cancel_two : ∀ {s t : ℤ}, (5 : ℤ) ∣ 2 * s * t → (5 : ℤ) ∣ s ∨ (5 : ℤ) ∣ t := by
    intro s t hst
    rw [mul_assoc] at hst
    exact prime_five.dvd_mul.mp (by omega)
  obtain ⟨r, rfl⟩ : (5 : ℤ) ∣ p :=
    (cancel_two (h ▸ dvd_pow h5n (by norm_num))).elim id (five_dvd_quartic (by norm_num) dvd_rfl)
  have h5q : ¬(5 : ℤ) ∣ q := fun hq =>
    prime_five.not_isUnit (hpq.isUnit_of_dvd' (dvd_mul_right 5 r) hq)
  obtain ⟨t, rfl⟩ := h5n
  refine ⟨r, rfl, hpq.of_mul_left_right.symm, h5q, ?_, by rw [← h]; ring⟩
  refine (cancel_two (⟨5 ^ 2 * t ^ 5, by linarith⟩ :
    (5 : ℤ) ∣ 2 * r * (q ^ 4 + 50 * q ^ 2 * r ^ 2 + 125 * r ^ 4))).resolve_right
    fun h => h5q (five_dvd_quartic (by norm_num) (by norm_num) h)

/-- The size estimate of both descents: if `j ≤ 16`, `0 < d`, `0 < d'` and
`j * d ^ 2 = 5 * d' * (c ^ 4 + 10 * c ^ 2 * d' ^ 2 + 5 * d' ^ 4)`, then `d' < d`. -/
private theorem descent_lt {j c d d' : ℤ} (hj : j ≤ 16) (hd : 0 < d) (hd' : 0 < d')
    (h : j * d ^ 2 = 5 * d' * (c ^ 4 + 10 * c ^ 2 * d' ^ 2 + 5 * d' ^ 4)) : d' < d := by
  by_contra! hle
  have h1 : 25 * d' ^ 5 ≤ j * d ^ 2 := by
    have : 0 ≤ 5 * d' * (c ^ 4 + 10 * c ^ 2 * d' ^ 2) := by positivity
    linarith
  have h2 : d ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ hd.le hle 2
  have h3 : d' ^ 2 ≤ d' ^ 5 := pow_le_pow_right₀ hd' (by norm_num)
  nlinarith [pow_pos hd 2, pow_pos hd' 2]

private theorem exists_five_pow_mul {k : ℤ} (hk : k = 1 ∨ k = 5) (e : ℕ) :
    ∃ m : ℕ, 5 ^ m * k = 5 * (5 ^ e) ^ 2 := by
  rcases hk with rfl | rfl
  · exact ⟨2 * e + 1, by ring⟩
  · exact ⟨2 * e, by ring⟩

/-- A solution of the even descent (`5` divides the even variable). -/
private structure Desc1 where
  c : ℤ
  d : ℤ
  e : ℕ
  hcop : IsCoprime c d
  hodd : Odd c
  heven : Even d
  h5c : ¬(5 : ℤ) ∣ c
  h5d : (5 : ℤ) ∣ d
  hd0 : 0 < d
  hside : IsFifthPower (2 * 5 ^ e * d)
  hquartic : IsFifthPower (c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4)

/-- The even descent. Let `k = 1` or `k = 5`, let `e` be a natural number, and let `c` and `d` be
coprime with `c + d` odd, `5 ∤ c`, `5 ∣ d` and `d ≠ 0`. If `2 * 5 ^ e * d` and
`c ^ 4 + 10 * k * c ^ 2 * d ^ 2 + 5 * k ^ 2 * d ^ 4` are both fifth powers, then there is a solution
`D` of the even descent with
`2 * k * d ^ 2 = 5 * D.d * (D.c ^ 4 + 10 * D.c ^ 2 * D.d ^ 2 + 5 * D.d ^ 4)`.
It starts from the solution of the equation with `k = 5` and continues with `k = 1`. -/
private theorem exists_desc1 {k c d : ℤ} (hk : k = 1 ∨ k = 5) (e : ℕ) (hcop : IsCoprime c d)
    (hodd : Odd (c + d)) (h5c : ¬(5 : ℤ) ∣ c) (h5d : (5 : ℤ) ∣ d) (hd0 : d ≠ 0)
    (hside : IsFifthPower (2 * 5 ^ e * d))
    (hquart : IsFifthPower (c ^ 4 + 10 * k * c ^ 2 * d ^ 2 + 5 * k ^ 2 * d ^ 4)) :
    ∃ D : Desc1, 2 * k * d ^ 2 = 5 * D.d * (D.c ^ 4 + 10 * D.c ^ 2 * D.d ^ 2 + 5 * D.d ^ 4) := by
  have hk0 : 0 < k := by omega
  have ha : Odd (c ^ 2 + 5 * k * d ^ 2) := by
    have hk2 : Odd (5 * k) := by rcases hk with rfl | rfl <;> decide
    simp only [← Int.not_even_iff_odd, Int.even_add, Int.even_mul, Int.even_pow] at *
    tauto
  have h5a : ¬(5 : ℤ) ∣ c ^ 2 + 5 * k * d ^ 2 := by
    rw [mul_assoc, Int.dvd_add_left (dvd_mul_right _ _)]
    exact fun h => h5c (prime_five.dvd_of_dvd_pow h)
  have hab : IsCoprime (c ^ 2 + 5 * k * d ^ 2) (2 * k * d ^ 2) := by
    refine (IsCoprime.mul_right ?_ ?_).mul_right (hcop.pow.add_mul_right_left (5 * k))
    · obtain ⟨t, ht⟩ := ha
      exact ⟨1, -t, by rw [ht]; ring⟩
    · rcases hk with rfl | rfl
      · exact isCoprime_one_right
      · exact (prime_five.coprime_iff_not_dvd.mpr h5a).symm
  have h25 : (25 : ℤ) ∣ 2 * k * d ^ 2 := by
    obtain ⟨s, rfl⟩ := h5d
    exact ⟨2 * k * s ^ 2, by ring⟩
  obtain ⟨w, hw⟩ := hquart
  obtain ⟨c', d', hb, hcd, hc', hd', h5c', h5d', hpos⟩ := key_lemma_int hab ha
    ⟨k * d ^ 2, by ring⟩ h5a h25 (by positivity) (w := w) (by rw [← hw]; ring)
  obtain ⟨s, hs⟩ := hside
  obtain ⟨m, hm⟩ := exists_five_pow_mul hk e
  have key : (2 * 5 ^ m * d') * (c' ^ 4 + 10 * c' ^ 2 * d' ^ 2 + 5 * d' ^ 4) = (s ^ 2) ^ 5 := by
    refine mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) ?_
    linear_combination -2 * 5 ^ m * hb + 4 * d ^ 2 * hm + 5 * (2 * 5 ^ e * d + s ^ 5) * hs
  obtain ⟨h1, h2⟩ := Int.eq_pow_of_mul_eq_pow_odd (isCoprime_two_mul_five_pow_mul_quartic m hcd
    (hc'.add_even hd') h5c' (by norm_num) dvd_rfl (by decide) (by decide)) (by decide) key
  exact ⟨⟨c', d', m, hcd, hc', hd', h5c', h5d', hpos, h1, h2⟩, hb⟩

private theorem desc1_false (D : Desc1) : False := by
  refine (measure fun D : Desc1 => D.d.toNat).wf.induction (C := fun _ => False) D fun D ih => ?_
  obtain ⟨D', h⟩ := exists_desc1 (.inl rfl) D.e D.hcop (D.hodd.add_even D.heven) D.h5c D.h5d
    D.hd0.ne' D.hside (by simpa using D.hquartic)
  have hlt := descent_lt (by norm_num) D.hd0 D'.hd0 h
  exact ih D' ((Int.toNat_lt_toNat D.hd0).mpr hlt)

private theorem case_two_even {x y z : ℤ} (hz0 : z ≠ 0) (hx : Odd x) (hy : Odd y)
    (hcop : IsCoprime x y) (h5 : (5 : ℤ) ∣ z) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  intro heq
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨r, hr, hqr, h5q, h5r, hprod⟩ := exists_eq_five_mul (p := a + b + 1) (q := a - b)
    ⟨u + v, u - v, by linear_combination huv⟩ h5 (by rw [← heq]; ring)
  have hodd : Odd (a - b + r) := ⟨a - 2 * r, by omega⟩
  obtain ⟨h1, h2⟩ := Int.eq_pow_of_mul_eq_pow_odd (isCoprime_two_mul_five_pow_mul_quartic 2 hqr
    hodd h5q (by norm_num) (by norm_num) (by decide) (by decide)) (by decide) hprod
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 5 hz0 (by rw [← hprod]; ring)
  obtain ⟨D, -⟩ := exists_desc1 (.inr rfl) 2 hqr hodd h5q h5r hr0 h1 h2
  exact desc1_false D

/-- A solution of the odd descent (`5` divides an odd variable). -/
private structure Desc2 where
  c : ℤ
  d : ℤ
  e : ℕ
  hcop : IsCoprime c d
  hcodd : Odd c
  hdodd : Odd d
  h5c : ¬(5 : ℤ) ∣ c
  h5d : (5 : ℤ) ∣ d
  hd0 : 0 < d
  hside : IsFifthPower (5 ^ e * d)
  hquartic : ∃ w : ℤ, c ^ 4 + 10 * c ^ 2 * d ^ 2 + 5 * d ^ 4 = 16 * w ^ 5

/-- The odd descent. Let `k = 1` or `k = 5`, let `e` be a natural number, and let `c` and `d` be
coprime and both odd, with `5 ∤ c` and `5 ∣ d`. If `5 ^ e * d` is a fifth power and
`c ^ 4 + 10 * k * c ^ 2 * d ^ 2 + 5 * k ^ 2 * d ^ 4` is `16` times a fifth power, then there is a
solution `D` of the odd descent with
`16 * k * d ^ 2 = 5 * D.d * (D.c ^ 4 + 10 * D.c ^ 2 * D.d ^ 2 + 5 * D.d ^ 4)`.
It starts from the solution of the equation with `k = 5` and continues with `k = 1`. -/
private theorem exists_desc2 {k c d : ℤ} (hk : k = 1 ∨ k = 5) (e : ℕ) (hcop : IsCoprime c d)
    (hc : Odd c) (hd : Odd d) (h5c : ¬(5 : ℤ) ∣ c) (h5d : (5 : ℤ) ∣ d)
    (hside : IsFifthPower (5 ^ e * d))
    (hquart : ∃ w : ℤ, c ^ 4 + 10 * k * c ^ 2 * d ^ 2 + 5 * k ^ 2 * d ^ 4 = 16 * w ^ 5) :
    ∃ D : Desc2, 16 * k * d ^ 2 = 5 * D.d * (D.c ^ 4 + 10 * D.c ^ 2 * D.d ^ 2 + 5 * D.d ^ 4) := by
  have hk0 : 0 < k := by omega
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨a, ha, haodd⟩ : ∃ a : ℤ, 2 * a = c ^ 2 + 5 * k * d ^ 2 ∧ Odd a := by
    obtain ⟨m, rfl⟩ := hc
    obtain ⟨n, rfl⟩ := hd
    rcases hk with rfl | rfl
    · exact ⟨2 * (m ^ 2 + m + 5 * n ^ 2 + 5 * n + 1) + 1, by ring, _, rfl⟩
    · exact ⟨2 * (m ^ 2 + m + 25 * n ^ 2 + 25 * n + 6) + 1, by ring, _, rfl⟩
  have h5a : ¬(5 : ℤ) ∣ a := fun ⟨t, ht⟩ => h5c <| prime_five.dvd_of_dvd_pow (n := 2)
    ⟨2 * t - k * d ^ 2, by linear_combination 2 * ht - ha⟩
  have hab : IsCoprime a (k * d ^ 2) := by
    refine IsCoprime.mul_right ?_ (IsCoprime.pow_right ?_)
    · rcases hk with rfl | rfl
      · exact isCoprime_one_right
      · exact (prime_five.coprime_iff_not_dvd.mpr h5a).symm
    · obtain ⟨u, v, huv⟩ := hcop
      exact ⟨2 * u ^ 2, 2 * u * v * c + v ^ 2 * d - 5 * k * u ^ 2 * d, by
        linear_combination u ^ 2 * ha + (u * c + v * d + 1) * huv⟩
  have h25 : (25 : ℤ) ∣ k * d ^ 2 := by
    obtain ⟨s, rfl⟩ := h5d
    exact ⟨k * s ^ 2, by ring⟩
  have hbodd : Odd (k * d ^ 2) := by
    refine Odd.mul ?_ hd.pow
    rcases hk with rfl | rfl <;> decide
  obtain ⟨w, hw⟩ := hquart
  obtain ⟨c', d', hb, hcd, hc', hd', h5c', h5d', hpos⟩ := key_lemma_half hab haodd hbodd h5a h25
    (by positivity) (w := w) (by
      refine mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_
      linear_combination (2 * a + c ^ 2 + 5 * k * d ^ 2) * ha + hw)
  obtain ⟨t, ht⟩ := quartic_eq_of_odd hc' hd'
  obtain ⟨s, hs⟩ := hside
  obtain ⟨m, hm⟩ := exists_five_pow_mul hk e
  have key : (5 ^ m * d') * (2 * t + 1) = (s ^ 2) ^ 5 := by
    refine mul_left_cancel₀ (by norm_num : (80 : ℤ) ≠ 0) ?_
    linear_combination -5 ^ m * hb - 5 ^ (m + 1) * d' * ht + 16 * d ^ 2 * hm +
      80 * (5 ^ e * d + s ^ 5) * hs
  obtain ⟨h1, w', hw'⟩ := Int.eq_pow_of_mul_eq_pow_odd
    ((isCoprime_five_pow_mul_quartic (A := 10) m hcd h5c' (by norm_num)
      dvd_rfl).of_isCoprime_of_dvd_right ⟨16, by rw [ht]; ring⟩) (by decide) key
  exact ⟨⟨c', d', m, hcd, hc', hd', h5c', h5d', hpos, h1, w', by rw [ht, hw']⟩,
    by linarith⟩

private theorem desc2_false (D : Desc2) : False := by
  refine (measure fun D : Desc2 => D.d.toNat).wf.induction (C := fun _ => False) D fun D ih => ?_
  obtain ⟨D', h⟩ := exists_desc2 (.inl rfl) D.e D.hcop D.hcodd D.hdodd D.h5c D.h5d D.hside
    (by simpa using D.hquartic)
  have hlt := descent_lt (by norm_num) D.hd0 D'.hd0 h
  exact ih D' ((Int.toNat_lt_toNat D.hd0).mpr hlt)

private theorem case_two_odd {x y z : ℤ} (hy : Odd y)
    (hz : Even z) (hcop : IsCoprime y z) (h5x : (5 : ℤ) ∣ x) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  intro heq
  have hp : Odd (z - y) := hz.sub_odd hy
  have hq : Odd (z + y) := hz.add_odd hy
  have hpq : IsCoprime (z - y) (z + y) := by
    obtain ⟨u, v, huv⟩ := hcop
    obtain ⟨k, hk⟩ := hp
    exact ⟨1 - k * (v - u), -(k * (v + u)), by linear_combination hk - 2 * k * huv⟩
  obtain ⟨r, hr, hqr, h5q, h5r, hprod⟩ := exists_eq_five_mul hpq (h5x.mul_left 2)
    (by linear_combination -32 * heq)
  obtain ⟨t, ht⟩ := quartic_eq_of_odd hp hq
  rw [hr] at ht hp
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (z + y) ^ 4 + 50 * (z + y) ^ 2 * r ^ 2 + 125 * r ^ 4 = 16 * s :=
    ⟨((z + y) ^ 4 + 50 * (z + y) ^ 2 * r ^ 2 + 125 * r ^ 4) / 16, by ring_nf at ht ⊢; omega⟩
  have key : 5 ^ 2 * r * s = x ^ 5 := by
    rw [hs] at hprod
    linarith
  obtain ⟨h1, w, rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd
    ((isCoprime_five_pow_mul_quartic (A := 50) (B := 125) 2 hqr h5q (by norm_num)
      (by norm_num)).of_isCoprime_of_dvd_right ⟨16, by rw [hs]; ring⟩) (by decide) key
  obtain ⟨D, -⟩ := exists_desc2 (.inr rfl) 2 hqr hq (Int.odd_mul.mp hp).2 h5q h5r h1 ⟨w, hs⟩
  exact desc2_false D

private theorem flt_five_coprime {a b c : ℤ} (hc : c ≠ 0) (hce : Even c)
    (hab : IsCoprime a b) (hbc : IsCoprime b c) (hac : IsCoprime a c) :
    a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  have hodd : ∀ {n : ℤ}, IsCoprime n c → Odd n := fun h => by
    rw [← Int.not_even_iff_odd]
    exact fun hn => Int.prime_two.not_isUnit (h.isUnit_of_dvd' hn.two_dvd hce.two_dvd)
  by_cases h5c : (5 : ℤ) ∣ c
  · exact case_two_even hc (hodd hac) (hodd hbc) hab h5c
  by_cases h5a : (5 : ℤ) ∣ a
  · exact case_two_odd (hodd hbc) hce hbc h5a
  by_cases h5b : (5 : ℤ) ∣ b
  · rw [add_comm]
    exact case_two_odd (hodd hac) hce hac h5b
  exact case_one h5a h5b h5c

private theorem flt_five_int : FermatLastTheoremWith ℤ 5 := by
  refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
    (fun x y z hx hy hz Hgcd ↦ ?_)
  intro heq
  have Hg : Finset.gcd {x, y, -z} id = 1 := by
    simp only [← Hgcd, Finset.gcd_insert, Finset.gcd_singleton, id_eq,
      ← Int.abs_eq_normalize, abs_neg]
  have Hg2 : Finset.gcd {y, -z, x} id = 1 := by
    rw [Finset.pair_comm (-z) x, Finset.insert_comm y x]; exact Hg
  have Hg3 : Finset.gcd {x, -z, y} id = 1 := by
    rw [Finset.pair_comm (-z) y]; exact Hg
  have hxy : IsCoprime x y :=
    isCoprime_of_gcd_eq_one_of_FLT Hg (n := 5) (by linear_combination heq)
  have hyz : IsCoprime y z := by
    have h := isCoprime_of_gcd_eq_one_of_FLT Hg2 (n := 5) (by linear_combination heq)
    simpa using h.neg_right
  have hxz : IsCoprime x z := by
    have h := isCoprime_of_gcd_eq_one_of_FLT Hg3 (n := 5) (by linear_combination heq)
    simpa using h.neg_right
  by_cases hxe : Even x
  · exact flt_five_coprime hx hxe hyz.symm.neg_right hxy.symm.neg_left hxz.symm
      (by linear_combination -heq)
  by_cases hye : Even y
  · exact flt_five_coprime hy hye hxz.symm.neg_right hxy.neg_left hyz.symm
      (by linear_combination -heq)
  have hze : Even (z ^ 5) := heq ▸
    (Int.not_even_iff_odd.mp hxe).pow.add_odd (Int.not_even_iff_odd.mp hye).pow
  exact flt_five_coprime hz (Int.even_pow.mp hze).1 hxy hyz hxz heq

end FermatLastTheoremFive

/-- **Fermat's Last Theorem for exponent 5.** -/
public theorem fermatLastTheoremFive : FermatLastTheoremFor 5 := by
  rw [fermatLastTheoremFor_iff_int]
  exact FermatLastTheoremFive.flt_five_int

end
