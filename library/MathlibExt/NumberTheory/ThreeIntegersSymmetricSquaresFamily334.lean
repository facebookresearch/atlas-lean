/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquares
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choudhry's sums-of-two-squares family (3.34)

Polynomial witnesses prove the square symmetric functions. Infinite descent at the prime 3
establishes that the three representation factors never vanish for nonzero integer parameters.
Source: Ajai Choudhry, *Three Integers Whose Sum, Product, and the Sum of the Products of the
Integers, Taken Two at a Time, Are Perfect Squares*, INTEGERS 26 (2026), Article A35,
Theorem 3, family (3.34).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted

/-- **Sums of two nonzero integer squares.** An integer $z$ is a sum of two nonzero squares
when $z = x^2 + y^2$ for some nonzero integers $x$ and $y$. -/
def IsSumTwoNonzeroSquaresℤ (z : ℤ) : Prop :=
  ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z = x ^ 2 + y ^ 2

private abbrev degreeEightFactor (r s : ℤ) : ℤ :=
  r ^ 8 + 2 * r ^ 6 * s ^ 2 - 12 * r ^ 4 * s ^ 4
    - 6 * r ^ 2 * s ^ 6 - s ^ 8

private abbrev degreeTwelveFactor (r s : ℤ) : ℤ :=
  r ^ 12 + 6 * r ^ 10 * s ^ 2 + 87 * r ^ 8 * s ^ 4
    + 108 * r ^ 6 * s ^ 6 + 55 * r ^ 4 * s ^ 8
    + 14 * r ^ 2 * s ^ 10 + s ^ 12

private abbrev degreeSixFactor (r s : ℤ) : ℤ :=
  5 * r ^ 6 + 3 * r ^ 4 * s ^ 2 + 3 * r ^ 2 * s ^ 4 + s ^ 6


private theorem nonzero_of_three_descent (f : ℤ → ℤ → ℤ) (c : ℤ) (hc : c ≠ 0)
    (hscale : ∀ r s, f (3 * r) (3 * s) = c * f r s)
    (hdiv : ∀ r s, f r s = 0 → 3 ∣ r ∧ 3 ∣ s)
    (r s : ℤ) (hr : r ≠ 0) : f r s ≠ 0 := by
  suffices h : ∀ k : ℕ, ∀ r s : ℤ, r.natAbs = k → r ≠ 0 → f r s ≠ 0 from
    h r.natAbs r s rfl hr
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r s hk hr hz
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hdiv r s hz
    have hun : u ≠ 0 := by
      rintro rfl
      exact hr (by simpa only [mul_zero] using hu)
    have hsmall : u.natAbs < k := by
      rw [hu, Int.natAbs_mul] at hk
      have hp := Int.natAbs_pos.mpr hun
      norm_num at hk
      omega
    apply ih u.natAbs hsmall u v rfl hun
    rw [hu, hv, hscale] at hz
    exact (mul_eq_zero.mp hz).resolve_left hc

private abbrev realSextic (r s : ℤ) :=
  r ^ 6 - 5 * r ^ 4 * s ^ 2 - r ^ 2 * s ^ 4 + s ^ 6

private abbrev otherSextic (r s : ℤ) :=
  r ^ 6 - 9 * r ^ 4 * s ^ 2 - 9 * r ^ 2 * s ^ 4 - 3 * s ^ 6

private theorem factors_nonzero (r s : ℤ) (hr : r ≠ 0) :
    degreeEightFactor r s ≠ 0 ∧ realSextic r s ≠ 0 ∧ otherSextic r s ≠ 0 := by
  have div8 : ∀ r s : ℤ, degreeEightFactor r s = 0 → 3 ∣ r ∧ 3 ∣ s := by
    intro r s hz
    have he : (let r : ZMod 3 := r; let s : ZMod 3 := s; r ^ 8 + 2 * r ^ 6 * s ^ 2 - 12 * r ^ 4
      * s ^ 4 - 6 * r ^ 2 * s ^ 6 - s ^ 8) = 0 := by
      dsimp only [degreeEightFactor] at hz
      dsimp only
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom]
        using
        congrArg (Int.castRingHom (ZMod 3)) hz
    dsimp only at he
    have hfinite : ∀ x y : ZMod 3, x ^ 8 + 2 * x ^ 6 * y ^ 2 - 12 * x ^ 4
      * y ^ 4 - 6 * x ^ 2 * y ^ 6 - y ^ 8 = 0 → x = 0 ∧ y = 0 := by decide
    have hm := hfinite (r : ZMod 3) (s : ZMod 3) he
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hm.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hm.2⟩
  have div6 : ∀ r s : ℤ, realSextic r s = 0 → 3 ∣ r ∧ 3 ∣ s := by
    intro r s hz
    have he : (let r : ZMod 3 := r; let s : ZMod 3 := s; r ^ 6 - 5 * r ^ 4 * s ^ 2 - r ^ 2 * s ^
      4 + s ^ 6) = 0 := by
      dsimp only [realSextic] at hz
      dsimp only
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom]
        using
        congrArg (Int.castRingHom (ZMod 3)) hz
    dsimp only at he
    have hfinite : ∀ x y : ZMod 3, x ^ 6 - 5 * x ^ 4 * y ^ 2 - x ^ 2 * y ^
      4 + y ^ 6 = 0 → x = 0 ∧ y = 0 := by decide
    have hm := hfinite (r : ZMod 3) (s : ZMod 3) he
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hm.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hm.2⟩
  have divD : ∀ r s : ℤ, otherSextic r s = 0 → 3 ∣ r ∧ 3 ∣ s := by
    intro r s hz
    have he : (let r : ZMod 9 := r; let s : ZMod 9 := s; r ^ 6 - 9 * r ^ 4 * s ^ 2 - 9 * r ^ 2 *
      s ^ 4 - 3 * s ^ 6) = 0 := by
      dsimp only [otherSextic] at hz
      dsimp only
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, Int.coe_castRingHom]
        using
        congrArg (Int.castRingHom (ZMod 9)) hz
    dsimp only at he
    have hfinite : ∀ x y : ZMod 9, x ^ 6 - 9 * x ^ 4 * y ^ 2 - 9 * x ^ 2 *
      y ^ 4 - 3 * y ^ 6 = 0 → (ZMod.cast x : ZMod 3) = 0 ∧ (ZMod.cast y : ZMod 3) = 0 := by decide
    have hm := hfinite (r : ZMod 9) (s : ZMod 9) he
    simp only [ZMod.cast_intCast (by decide : 3 ∣ 9)] at hm
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hm.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hm.2⟩
  exact ⟨nonzero_of_three_descent degreeEightFactor 6561 (by decide)
      (by intros; dsimp [degreeEightFactor]; ring) div8 r s hr,
    nonzero_of_three_descent realSextic 729 (by decide)
      (by intros; dsimp [realSextic]; ring) div6 r s hr,
    nonzero_of_three_descent otherSextic 729 (by decide)
      (by intros; dsimp [otherSextic]; ring) divD r s hr⟩

/-- **Choudhry's family (3.34) of sums of two nonzero squares.** For all nonzero integers $r$
and $s$, let $E = r^8 + 2 r^6 s^2 - 12 r^4 s^4 - 6 r^2 s^6 - s^8$,
$T = r^{12} + 6 r^{10} s^2 + 87 r^8 s^4 + 108 r^6 s^6 + 55 r^4 s^8 + 14 r^2 s^{10} + s^{12}$ and
$S = 5 r^6 + 3 r^4 s^2 + 3 r^2 s^4 + s^6$, and put $a = r^2 (r^2 + s^2) E^2 T$,
$b = s^2 (r^2 + s^2) S^2 E^2$ and $c = 4 r^4 s^4 S^2 T$. Then each of $a + b + c$, $ab + bc + ca$
and $abc$ is the square of an integer, and each of $a$, $b$, $c$ is a sum $x^2 + y^2$ of the
squares of two nonzero integers $x$ and $y$.

Theorem 3 states the family for arbitrary integer parameters. The sum-of-two-nonzero-squares
conclusion requires both parameters to be nonzero. If either parameter is zero, the factor
$r^4 s^4$ makes $c = 0$, and a sum of two nonzero integer squares is positive.

Source: Ajai Choudhry, "Three Integers Whose Sum, Product, and the Sum of the Products of the
Integers, Taken Two at a Time, Are Perfect Squares", Theorem 3, family (3.34). -/
theorem hasSquareElementarySymmetricFunctions_family334_and_entries_sum_two_nonzero_squares
    (r s : ℤ) (hr : r ≠ 0) (hs : s ≠ 0) :
    let a := r ^ 2 * (r ^ 2 + s ^ 2) * (r ^ 8 + 2 * r ^ 6 * s ^ 2 - 12 * r ^ 4 * s ^ 4 - 6 * r ^
      2 * s ^ 6 - s ^ 8) ^ 2
      * (r ^ 12 + 6 * r ^ 10 * s ^ 2 + 87 * r ^ 8 * s ^ 4 + 108 * r ^ 6 * s ^ 6 + 55 * r ^ 4 * s
        ^ 8 + 14 * r ^ 2 * s ^ 10 + s ^ 12)
    let b := s ^ 2 * (r ^ 2 + s ^ 2) * (5 * r ^ 6 + 3 * r ^ 4 * s ^ 2 + 3 * r ^ 2 * s ^ 4 + s ^
      6) ^ 2
      * (r ^ 8 + 2 * r ^ 6 * s ^ 2 - 12 * r ^ 4 * s ^ 4 - 6 * r ^ 2 * s ^ 6 - s ^ 8) ^ 2
    let c := 4 * r ^ 4 * s ^ 4 * (5 * r ^ 6 + 3 * r ^ 4 * s ^ 2 + 3 * r ^ 2 * s ^ 4 + s ^ 6) ^ 2
      * (r ^ 12 + 6 * r ^ 10 * s ^ 2 + 87 * r ^ 8 * s ^ 4 + 108 * r ^ 6 * s ^ 6 + 55 * r ^ 4 * s
        ^ 8 + 14 * r ^ 2 * s ^ 10 + s ^ 12)
    HasSquareElementarySymmetricFunctions a b c ∧
      IsSumTwoNonzeroSquaresℤ a ∧
      IsSumTwoNonzeroSquaresℤ b ∧
      IsSumTwoNonzeroSquaresℤ c
 := by
  intro a b c
  obtain ⟨hE, hA, hD⟩ := factors_nonzero r s hr
  have hS : degreeSixFactor r s ≠ 0 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    dsimp [degreeSixFactor]
    nlinarith [sq_nonneg (r ^ 2), sq_nonneg (s ^ 2),
      mul_nonneg (sq_nonneg r) (sq_nonneg s), mul_pos hr2 hs2,
      pow_pos hr2 3, pow_pos hs2 3]
  have hsum : IsSquare (a + b + c) := by
    refine ⟨r ^ 16 + 18 * r ^ 14 * s ^ 2 + 16 * r ^ 12 * s ^ 4 +
      150 * r ^ 10 * s ^ 6 + 222 * r ^ 8 * s ^ 8 + 142 * r ^ 6 * s ^ 10 +
      48 * r ^ 4 * s ^ 12 + 10 * r ^ 2 * s ^ 14 + s ^ 16, ?_⟩
    dsimp only [a, b, c, degreeEightFactor, degreeSixFactor, degreeTwelveFactor]
    ring
  have hpairs : IsSquare (a * b + b * c + c * a) := by
    refine ⟨r * s * (r ^ 2 + s ^ 2) ^ 2 * degreeSixFactor r s *
      degreeEightFactor r s * degreeTwelveFactor r s, ?_⟩
    dsimp only [a, b, c]
    ring
  have hproduct : IsSquare (a * b * c) := by
    refine ⟨2 * r ^ 3 * s ^ 3 * (r ^ 2 + s ^ 2) * (degreeSixFactor r s) ^ 2 *
      (degreeEightFactor r s) ^ 2 * degreeTwelveFactor r s, ?_⟩
    dsimp only [a, b, c]
    ring
  refine ⟨⟨hsum, hpairs, hproduct⟩, ?_, ?_, ?_⟩
  · refine ⟨r ^ 2 * degreeEightFactor r s * otherSextic r s,
      r * s * degreeEightFactor r s * degreeSixFactor r s,
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr) hE) hD,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) hE) hS, ?_⟩
    dsimp only [a, degreeEightFactor, degreeTwelveFactor, degreeSixFactor, otherSextic]
    ring
  · refine ⟨r * s * degreeSixFactor r s * degreeEightFactor r s,
      s ^ 2 * degreeSixFactor r s * degreeEightFactor r s,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) hS) hE,
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs) hS) hE, ?_⟩
    dsimp only [b]
    ring
  · refine ⟨2 * r ^ 2 * s ^ 2 * degreeSixFactor r s * realSextic r s,
      8 * r ^ 3 * s ^ 3 * degreeSixFactor r s * (r ^ 2 + s ^ 2) ^ 2,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
        (pow_ne_zero 2 hr)) (pow_ne_zero 2 hs)) hS) hA, ?_, ?_⟩
    · have hp : r ^ 2 + s ^ 2 ≠ 0 := by
        have hr2 := sq_pos_of_ne_zero hr
        have hs2 := sq_nonneg s
        omega
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
        (pow_ne_zero 3 hr)) (pow_ne_zero 3 hs)) hS) (pow_ne_zero 2 hp)
    · dsimp only [c, degreeTwelveFactor, realSextic]
      ring

end MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted
