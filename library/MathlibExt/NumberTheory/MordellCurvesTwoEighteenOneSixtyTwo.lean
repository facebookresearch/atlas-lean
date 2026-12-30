/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import MathlibExt.NumberTheory.MordellMinusTwo
import MathlibExt.NumberTheory.ZsqrtdNegTwoEuclidean
import MathlibExt.NumberTheory.ZsqrtdNegTwoPrimes
import MathlibExt.NumberTheory.ZsqrtdNormFactorization
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integer points on the Mordell curves $y^2 = x^3 - 2$, $y^2 = x^3 - 18$ and $y^2 = x^3 - 162$
-/

namespace MetaMathlibExt

namespace MordellCurvesTwoEighteenOneSixtyTwo

private abbrev R := Zsqrtd (-2 : ℤ)

/-- The element `1 + √-2`, of norm `3`. -/
private abbrev ϖ : R := ⟨1, 1⟩

private lemma ϖ_prime : Prime ϖ :=
  Zsqrtd.NegTwo.zsqrtd_neg_two_prime_of_natAbs_norm_prime (by decide)

private lemma ϖ_mul_star : ϖ * star ϖ = 3 := by decide

private lemma im_cube (a : R) : (a ^ 3).im = a.im * (3 * a.re ^ 2 - 2 * a.im ^ 2) := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

private lemma im_ϖ_mul_cube (w : R) :
    (ϖ * w ^ 3).im = w.re ^ 3 + 3 * w.re ^ 2 * w.im - 6 * w.re * w.im ^ 2 - 2 * w.im ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

private lemma im_ϖ_sq_mul_cube (w : R) :
    (ϖ ^ 2 * w ^ 3).im =
      2 * w.re ^ 3 - 3 * w.re ^ 2 * w.im - 12 * w.re * w.im ^ 2 + 2 * w.im ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

/-- An element coprime to its conjugate whose norm is a cube is a cube. -/
private lemma exists_cube {v : R} (hc : IsCoprime v (star v)) {n : ℤ} (hn : v.norm = n ^ 3) :
    ∃ w : R, v = w ^ 3 := by
  have hp : v * star v = (n : R) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn]; push_cast; rfl
  obtain ⟨g, e, he⟩ := exists_associated_pow_of_mul_eq_pow' hc hp
  rcases (Zsqrtd.NegTwo.zsqrtd_neg_two_isUnit_iff (e : R)).mp e.isUnit with h | h
  · exact ⟨g, by rw [← he, h, mul_one]⟩
  · exact ⟨-g, by rw [← he, h]; ring⟩

private lemma coprime_conjugate {d : ℤ} (z : Zsqrtd d)
    (h : IsCoprime z.norm (z - star z).norm) : IsCoprime z (star z) := by
  obtain ⟨a, b, hab⟩ := h
  have hh := congrArg (Int.cast : ℤ → Zsqrtd d) hab
  push_cast at hh
  rw [Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj] at hh
  refine ⟨(a : Zsqrtd d) * star z + b * star (z - star z), -b * star (z - star z), ?_⟩
  linear_combination hh

private lemma isCoprime_star {y c : ℤ} (h : IsCoprime (y ^ 2 + 2 * c ^ 2) (8 * c ^ 2)) :
    IsCoprime (⟨y, c⟩ : R) (star ⟨y, c⟩) := by
  apply coprime_conjugate
  convert h using 1 <;> simp [Zsqrtd.norm_def] <;> ring

private lemma sq_emod_twelve (a : ℤ) :
    a ^ 2 % 12 = 0 ∨ a ^ 2 % 12 = 1 ∨ a ^ 2 % 12 = 4 ∨ a ^ 2 % 12 = 9 := by
  have ht : ∀ v : ZMod 12, (v ^ 2).val = 0 ∨ (v ^ 2).val = 1 ∨ (v ^ 2).val = 4 ∨
      (v ^ 2).val = 9 := by decide
  have hv := ZMod.val_intCast (n := 12) (a ^ 2)
  rw [Int.cast_pow] at hv
  have := ht a
  omega

/-- If `y² = x³ - 18 - 144t` and `3 ∤ y`, then `x` is coprime to `6`. -/
private lemma isCoprime_six {x y t : ℤ} (h : y ^ 2 = x ^ 3 - 18 - 144 * t) (hy : ¬ 3 ∣ y) :
    IsCoprime x 6 := by
  have h24 := congrArg (Int.cast : ℤ → ZMod 24) h
  push_cast at h24
  rw [show (144 : ZMod 24) = 0 by decide, zero_mul, sub_zero] at h24
  have table : ∀ a b : ZMod 24, b ^ 2 = a ^ 3 - 18 → b.val % 3 ≠ 0 →
      a.val % 6 = 1 ∨ a.val % 6 = 5 := by decide
  have hv := ZMod.val_intCast (n := 24) y
  have hu := ZMod.val_intCast (n := 24) x
  have hx := table _ _ h24 (by omega)
  rcases hx with hx | hx
  · exact ⟨1, -(x / 6), by omega⟩
  · exact ⟨-1, x / 6 + 1, by omega⟩

/-- If `y² + 2c² = x³` with `x` coprime to `6` and `8c² ∣ 6⁴`, then `c = b(3a² - 2b²)`. -/
private lemma exists_of_coprime_six {x y c : ℤ} (h : y ^ 2 + 2 * c ^ 2 = x ^ 3)
    (hx : IsCoprime x 6) (hc : 8 * c ^ 2 ∣ 6 ^ 4) :
    ∃ a b : ℤ, c = b * (3 * a ^ 2 - 2 * b ^ 2) := by
  have hcop : IsCoprime (y ^ 2 + 2 * c ^ 2) (8 * c ^ 2) := by
    rw [h]
    exact (hx.pow (m := 3) (n := 4)).of_isCoprime_of_dvd_right hc
  have hN : (⟨y, c⟩ : R).norm = x ^ 3 := by simp [Zsqrtd.norm]; linarith
  obtain ⟨w, hw⟩ := exists_cube (isCoprime_star hcop) hN
  have him := congrArg Zsqrtd.im hw
  rw [im_cube] at him
  exact ⟨w.re, w.im, him⟩

private lemma no_small_imaginary_part {x y c : ℤ} (h : y ^ 2 + 2 * c ^ 2 = x ^ 3)
    (hx : IsCoprime x 6) (hc : c = 3 ∨ c = 9) : False := by
  obtain ⟨a, b, hab⟩ := exists_of_coprime_six h hx (by rcases hc with rfl | rfl <;> norm_num)
  have hb : b ∣ c := ⟨_, hab⟩
  have h1 := Int.le_of_dvd (by omega) hb
  have h2 := Int.le_of_dvd (by omega) (neg_dvd.mpr hb)
  have h3 : -9 ≤ b := by omega
  have h4 : b ≤ 9 := by omega
  have hsq := sq_emod_twelve a
  generalize a ^ 2 = s at hab hsq
  interval_cases b <;> omega

/-- If `y² + 2 = 3ᵏx³`, then `y` is odd. -/
private lemma odd_of_sq_add_two {x y : ℤ} {k : ℕ} (h : y ^ 2 + 2 = 3 ^ k * x ^ 3) :
    y % 2 = 1 := by
  by_contra hy
  obtain ⟨m, rfl⟩ : (2 : ℤ) ∣ y := by omega
  have h2 : (2 : ℤ) ∣ 3 ^ k * x ^ 3 := ⟨2 * m ^ 2 + 1, by linear_combination -h⟩
  obtain ⟨n, rfl⟩ : (2 : ℤ) ∣ x := by
    rcases Int.prime_two.dvd_or_dvd h2 with h3 | h3
    · exact absurd (Int.prime_two.dvd_of_dvd_pow h3) (by decide)
    · exact Int.prime_two.dvd_of_dvd_pow h3
  have h4 : (4 : ℤ) ∣ 2 := ⟨2 * 3 ^ k * n ^ 3 - m ^ 2, by linear_combination h⟩
  omega

private lemma ϖ_dvd_or {y c : ℤ} (h : 3 ∣ y ^ 2 + 2 * c ^ 2) :
    ϖ ∣ (⟨y, c⟩ : R) ∨ ϖ ∣ (⟨-y, c⟩ : R) := by
  obtain ⟨t, ht⟩ := h
  have hn : (⟨y, c⟩ : R).norm = 3 * t := by simp [Zsqrtd.norm_def]; linarith
  have hd : ϖ ∣ (⟨y, c⟩ : R) * star ⟨y, c⟩ := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn]; push_cast
    rw [← ϖ_mul_star, mul_assoc]; exact dvd_mul_right _ _
  rcases ϖ_prime.dvd_or_dvd hd with h₁ | h₁
  · exact Or.inl h₁
  · right
    rw [show (⟨-y, c⟩ : R) = -star ⟨y, c⟩ by ext <;> simp]
    exact dvd_neg.mpr h₁

private lemma eq_ϖ_pow_mul_cube {x y c : ℤ} {k : ℕ} (h : y ^ 2 + 2 * c ^ 2 = 3 ^ k * x ^ 3)
    (hc₀ : IsCoprime (y ^ 2 + 2 * c ^ 2) (8 * c ^ 2)) (hϖ : ϖ ∣ (⟨y, c⟩ : R)) :
    ∃ w : R, (⟨y, c⟩ : R) = ϖ ^ k * w ^ 3 ∧ w.norm = x := by
  have hc := isCoprime_star hc₀
  have hnot : ¬ ϖ ∣ star (⟨y, c⟩ : R) := fun h' => ϖ_prime.not_isUnit (hc.isUnit_of_dvd' hϖ h')
  have hN : (⟨y, c⟩ : R).norm = 3 ^ k * x ^ 3 := by simp [Zsqrtd.norm]; linarith
  have hprod : (⟨y, c⟩ : R) * star ⟨y, c⟩ = ϖ ^ k * (star ϖ ^ k * (x : R) ^ 3) := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← mul_assoc, ← mul_pow, ϖ_mul_star, hN]; push_cast; ring
  obtain ⟨v, hv⟩ := ϖ_prime.pow_dvd_of_dvd_mul_right k hnot ⟨_, hprod⟩
  have hNv : v.norm = x ^ 3 := by
    have h1 := congrArg Zsqrtd.norm hv
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_pow, hN, show ϖ.norm = 3 by decide] at h1
    exact (mul_left_cancel₀ (pow_ne_zero k three_ne_zero) h1).symm
  have hcv : IsCoprime v (star v) := by
    rw [hv, star_mul', star_pow] at hc
    exact hc.of_mul_left_right.of_mul_right_right
  obtain ⟨w, hw⟩ := exists_cube hcv hNv
  rw [hw, Zsqrtd.norm_pow] at hNv
  exact ⟨w, by rw [hv, hw], Odd.pow_injective (by decide : Odd 3) hNv⟩

/-- Primitive triples for the curve with even nonzero denominator and numerator prime to three. -/
private structure Good (x b y : ℤ) : Prop where
  eqn : x ^ 3 = y ^ 2 + 18 * b ^ 6
  prim : IsCoprime x b
  three : ¬ 3 ∣ x
  even : 2 ∣ b
  nz : b ≠ 0

/-- An ordered factorisation of `x - 3b²` according to the two signs of `3b³`. -/
private def SplitAt (x b y u v : ℤ) : Prop :=
  x - 3 * b ^ 2 = u * v ∧ u ∣ y - 3 * b ^ 3 ∧ v ∣ y + 3 * b ^ 3

/-- The coordinate identities for tripling with scaling factor `k`. -/
private def Lifted (X B Y x b c k : ℤ) : Prop :=
  let r := c * (c ^ 2 + 162 * b ^ 6)
  let s := 27 * x ^ 3 * b ^ 3
  k ^ 2 * X = r ^ 2 + 2 * s ^ 2 ∧ k * B = 3 * x * b * (x ^ 3 - 72 * b ^ 6) ∧
    k ^ 3 * Y = r ^ 3 - 6 * r * s ^ 2

private lemma singular_residue {a b m : ℤ} (hm : m ^ 2 + 2 * b ^ 6 = 3 * a ^ 3)
    (hab : IsCoprime a b) (hb3 : ¬ 3 ∣ b) : a % 3 = 1 := by
  have hbo : IsCoprime (m ^ 2 + 2 * (b ^ 3) ^ 2) b := by
    rw [show m ^ 2 + 2 * (b ^ 3) ^ 2 = 3 * a ^ 3 by linarith]
    exact (Int.prime_three.coprime_iff_not_dvd.mpr hb3).mul_left hab.pow_left
  have ha2 : IsCoprime 2 a := by
    apply Int.prime_two.coprime_iff_not_dvd.mpr
    intro he
    obtain ⟨z, rfl⟩ := he
    have h2 : 2 ∣ m := Int.prime_two.dvd_of_dvd_pow (n := 2)
      ⟨12 * z ^ 3 - b ^ 6, by linarith⟩
    obtain ⟨w, rfl⟩ := h2
    have hd : 2 ∣ b := Int.prime_two.dvd_of_dvd_pow (n := 6)
      ⟨6 * z ^ 3 - w ^ 2, by linarith⟩
    exact Int.prime_two.not_isUnit (hab.isUnit_of_dvd' (dvd_mul_right _ _) hd)
  have hc : IsCoprime (m ^ 2 + 2 * (b ^ 3) ^ 2) (8 * (b ^ 3) ^ 2) := by
    apply IsCoprime.mul_right _ hbo.pow_right.pow_right
    rw [show m ^ 2 + 2 * (b ^ 3) ^ 2 = 3 * a ^ 3 by linarith, show (8 : ℤ) = 2 ^ 3 by decide]
    exact ((show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by decide⟩).mul_left ha2.symm.pow_left).pow_right
  have aux (y : ℤ) (he : y ^ 2 = m ^ 2) (hd : ϖ ∣ (⟨y, b ^ 3⟩ : R)) : a % 3 = 1 := by
    obtain ⟨w, hv, ha⟩ := eq_ϖ_pow_mul_cube (x := a) (k := 1) (by linarith) (by rwa [he]) hd
    rw [pow_one] at hv
    have hi := congrArg Zsqrtd.im hv
    rw [im_ϖ_mul_cube] at hi
    change b ^ 3 = _ at hi
    have ht : ∀ i j k : ZMod 9, k ^ 3 = i ^ 3 + 3 * i ^ 2 * j - 6 * i * j ^ 2 - 2 * j ^ 3 →
        k.val % 3 ≠ 0 → (i * i - -2 * j * j).val % 3 = 1 := by decide
    have hi' := congrArg (Int.cast : ℤ → ZMod 9) hi
    push_cast at hi'
    rw [← ha, Zsqrtd.norm_def]
    have hval := ZMod.val_intCast (n := 9) b
    have hs := ht _ _ _ hi' (by omega)
    have hu := ZMod.val_intCast (n := 9) (w.re * w.re - -2 * w.im * w.im)
    push_cast at hu
    omega
  rcases ϖ_dvd_or (y := m) (c := b ^ 3) ⟨a ^ 3, by linarith⟩ with hd | hd
  · exact aux m rfl hd
  · exact aux (-m) (by ring) hd

private abbrev S := Zsqrtd (6 : ℤ)

/-- Bounds for the absolute norm of the three candidate remainders in `ℤ[√6]`. -/
private lemma choose_error {u v D : ℤ} (hD : 0 < D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 2 * u ≤ D) (hv' : 2 * v ≤ D) :
    |u ^ 2 - 6 * v ^ 2| < D ^ 2 ∨ |(u + D) ^ 2 - 6 * v ^ 2| < D ^ 2 ∨
      |(u + D) ^ 2 - 6 * (v - D) ^ 2| < D ^ 2 := by
  have hu2 : 4 * u ^ 2 ≤ D ^ 2 := by nlinarith
  have hv2 : 4 * v ^ 2 ≤ D ^ 2 := by nlinarith
  rw [abs_lt, abs_lt, abs_lt]
  by_cases ht : 6 * v ^ 2 - u ^ 2 < D ^ 2
  · left; constructor <;> nlinarith [sq_nonneg v]
  right
  by_cases he : (u + D) ^ 2 - 6 * v ^ 2 < D ^ 2
  · left; exact ⟨by nlinarith [mul_nonneg hu hD.le], he⟩
  right
  have huu : 2 * u = D := by
    apply mul_right_cancel₀ hD.ne'
    nlinarith
  have hvv : 2 * D < 5 * v := by
    subst D
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 4 * u - 5 * v by omega) (show 0 ≤ 4 * u + 5 * v by omega)]
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hvv hD]

private lemma errors (a d : ℤ) (hd : d ≠ 0) :
    ∃ u : ℤ, 0 ≤ u ∧ 2 * u ≤ |d| ∧ ∀ j : ℤ, ∃ q : ℤ, (a - d * q) ^ 2 = (u + j * |d|) ^ 2 := by
  obtain ⟨q, hq⟩ : ∃ q : ℤ, |2 * (a - q * |d|)| ≤ |d| :=
    ⟨_, Zsqrtd.NegTwo.round_error a |d| (abs_pos.mpr hd)⟩
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at hq
  refine ⟨|(a - q * |d|)|, abs_nonneg _, hq, ?_⟩
  intro j
  have hj : ∃ p : ℤ, (a - |d| * p) ^ 2 = (|(a - q * |d|)| + j * |d|) ^ 2 := by
    rcases le_total 0 (a - q * |d|) with h | h
    · rw [abs_of_nonneg h]; exact ⟨q - j, by ring⟩
    · rw [abs_of_nonpos h]; exact ⟨q + j, by ring⟩
  obtain ⟨p, hp⟩ := hj
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h] at hp ⊢; exact ⟨p, hp⟩
  · rw [abs_of_nonpos h] at hp ⊢; exact ⟨-p, by rw [← hp]; ring⟩

private lemma rem_six (x y : S) (hy : y ≠ 0) :
    ∃ q : S, (x - y * q).norm.natAbs < y.norm.natAbs := by
  have hd : y.norm ≠ 0 := by
    rw [Ne, Zsqrtd.norm_eq_zero (by
      intro n hn
      by_cases h : -2 ≤ n ∧ n ≤ 2
      · obtain ⟨_, _⟩ := h; interval_cases n <;> norm_num at hn
      · rcases not_and_or.mp h with h | h <;> nlinarith)]
    exact hy
  obtain ⟨u, hu, hu', hq⟩ := errors (x * star y).re y.norm hd
  obtain ⟨v, hv, hv', hr⟩ := errors (x * star y).im y.norm hd
  obtain ⟨i, j, hij⟩ : ∃ i j : ℤ,
      |(u + i * |y.norm|) ^ 2 - 6 * (v + j * |y.norm|) ^ 2| < |y.norm| ^ 2 := by
    rcases choose_error (abs_pos.mpr hd) hu hv hu' hv' with h | h | h
    · exact ⟨0, 0, by simpa using h⟩
    · exact ⟨1, 0, by simpa using h⟩
    · exact ⟨1, -1, by simpa [sub_eq_add_neg] using h⟩
  obtain ⟨q, he⟩ := hq i
  obtain ⟨r, hf⟩ := hr j
  rw [← he, ← hf] at hij
  refine ⟨⟨q, r⟩, ?_⟩
  have hk : y.norm * (x - y * ⟨q, r⟩).norm =
      ((x * star y).re - y.norm * q) ^ 2 - 6 * ((x * star y).im - y.norm * r) ^ 2 := by
    simp only [Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_sub, Zsqrtd.im_sub,
      Zsqrtd.re_star, Zsqrtd.im_star]
    ring
  rw [← hk, abs_mul, pow_two] at hij
  have h := lt_of_mul_lt_mul_left hij (abs_nonneg _)
  simpa only [← Int.natCast_natAbs, Int.ofNat_lt] using h

private noncomputable abbrev sixEuclidean : EuclideanDomain S := by
  classical
  let Q : S → S → S := fun x y => if h : y = 0 then 0 else (rem_six x y h).choose
  refine { Zsqrtd.commRing, Zsqrtd.nontrivial with
    quotient := Q
    remainder := fun x y => x - y * Q x y
    quotient_zero := by simp [Q]
    quotient_mul_add_remainder_eq := by intros; ring
    r := _
    r_wellFounded := (measure (Int.natAbs ∘ Zsqrtd.norm)).wf
    remainder_lt := ?_
    mul_left_not_lt := ?_ }
  · intro x y hy
    change (x - y * Q x y).norm.natAbs < y.norm.natAbs
    simpa [Q, hy] using (rem_six x y hy).choose_spec
  · intro x y hy
    change ¬ (x * y).norm.natAbs < x.norm.natAbs
    rw [not_lt, Zsqrtd.norm_mul, Int.natAbs_mul]
    obtain ⟨q, hq⟩ := rem_six x y hy
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)

private abbrev η : S := ⟨5, 2⟩

/-- The norm-one units of `ℤ[√6]` lie in three cosets modulo cubes. -/
private lemma units_six (z : S) (hz : z.norm = 1) :
    ∃ w : S, z = w ^ 3 ∨ z = η * w ^ 3 ∨ z = star η * w ^ 3 := by
  have he : η * star η = 1 := by decide
  have he' : star η * η = 1 := (mul_comm _ _).trans he
  induction h : z.im.natAbs using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    have h1 : z.re ^ 2 - 6 * z.im ^ 2 = 1 := by rw [Zsqrtd.norm_def] at hz; linarith
    by_cases hy : z.im = 0
    · have h2 : z.re = 1 ∨ z.re = -1 := by
        rw [hy] at h1
        have hm : (z.re - 1) * (z.re + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hm with e | e <;> omega
      refine ⟨z, Or.inl ?_⟩
      ext <;> rcases h2 with h2 | h2 <;>
        simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, h2, hy]
    have hlt : 2 * |z.im| < |z.re| := by
      nlinarith [sq_abs z.im, sq_abs z.re, abs_nonneg z.im, abs_nonneg z.re, sq_pos_of_ne_zero hy]
    have hgt : |z.re| < 3 * |z.im| := by
      nlinarith [sq_abs z.im, sq_abs z.re, abs_nonneg z.im, abs_nonneg z.re, sq_pos_of_ne_zero hy]
    have hstep : (star η * z).im.natAbs < n ∨ (η * z).im.natAbs < n := by
      simp [η, Zsqrtd.im_mul]
      simp only [abs_eq_max_neg] at hlt hgt
      omega
    rcases hstep with lt | lt
    · obtain ⟨w, h₁ | h₁ | h₁⟩ := ih _ lt (z := star η * z) (by
        rw [Zsqrtd.norm_mul, hz]; decide) rfl
      · exact ⟨w, Or.inr (.inl (by rw [← h₁, ← mul_assoc, he, one_mul]))⟩
      · refine ⟨η * w, Or.inr (.inr ?_)⟩
        calc z = η * (star η * z) := by rw [← mul_assoc, he, one_mul]
             _ = _ := by rw [h₁]; linear_combination -(η ^ 2 * w ^ 3) * he
      · exact ⟨w, Or.inl (by simpa only [← mul_assoc, he, one_mul] using congrArg (η * ·) h₁)⟩
    · obtain ⟨w, h₁ | h₁ | h₁⟩ := ih _ lt (z := η * z) (by rw [Zsqrtd.norm_mul, hz]; decide) rfl
      · exact ⟨w, Or.inr (.inr (by rw [← h₁, ← mul_assoc, he', one_mul]))⟩
      · exact ⟨w, Or.inl (by simpa only [← mul_assoc, he', one_mul] using congrArg (star η * ·) h₁)⟩
      · refine ⟨star η * w, Or.inr (.inl ?_)⟩
        calc z = star η * (η * z) := by rw [← mul_assoc, mul_comm (star η), he, one_mul]
             _ = _ := by rw [h₁]; linear_combination -((star η) ^ 2 * w ^ 3) * he

private lemma cube_six {r t e : ℤ} (hr : ¬ 3 ∣ r) (ht : 3 ∣ t)
    (hn : r ^ 2 - 6 * t ^ 2 = e ^ 3) (hc : IsCoprime (e ^ 3) (24 * t ^ 2)) :
    ∃ m n : ℤ, r = m * (m ^ 2 + 18 * n ^ 2) ∧ t = 3 * n * (m ^ 2 + 2 * n ^ 2) ∧
      e = m ^ 2 - 6 * n ^ 2 := by
  let _ := sixEuclidean
  have hn' : (⟨r, t⟩ : S).norm = e ^ 3 := by simp [Zsqrtd.norm_def]; linarith
  have hcop : IsCoprime (⟨r, t⟩ : S) (star ⟨r, t⟩) := by
    apply coprime_conjugate
    rw [hn']
    convert hc.neg_right using 1
    simp [Zsqrtd.norm_def]; ring
  have hprod : (⟨r, t⟩ : S) * star ⟨r, t⟩ = (e : S) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn']; push_cast; rfl
  obtain ⟨g, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hu1 : (u : S).norm = 1 := by
    have h := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    have h' : (u : S).norm ≠ -1 := by
      intro he
      have hd : 3 ∣ (u : S).re ^ 2 + 1 := ⟨2 * (u : S).im ^ 2, by
        rw [Zsqrtd.norm_def] at he; linarith⟩
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd
      push_cast at hh
      exact (show ∀ a : ZMod 3, a ^ 2 + 1 ≠ 0 by decide) _ hh
    omega
  have hbad (z : S) (hz : z = η ∨ z = star η) (w : S) (he : (⟨r, t⟩ : S) = z * w ^ 3) : False := by
    have h₁ := congrArg Zsqrtd.re he
    have h₂ := congrArg Zsqrtd.im he
    have hi : 3 ∣ (w ^ 3).im := ⟨w.im * (w.re ^ 2 + 2 * w.im ^ 2), by
      simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring⟩
    rcases hz with rfl | rfl <;>
      simp only [η, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at h₁ h₂ <;> omega
  obtain ⟨w, hw | hw | hw⟩ := units_six u hu1
  · have hw' : (⟨r, t⟩ : S) = (g * w) ^ 3 := by rw [← hu, hw, mul_pow]
    have h₁ := congrArg Zsqrtd.re hw'
    have h₂ := congrArg Zsqrtd.im hw'
    have h₃ := congrArg Zsqrtd.norm hw'
    rw [hn', Zsqrtd.norm_pow] at h₃
    refine ⟨(g * w).re, (g * w).im, ?_, ?_, ?_⟩
    · rw [show r = ((g * w) ^ 3).re from h₁]
      generalize g * w = v
      simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    · rw [show t = ((g * w) ^ 3).im from h₂]
      generalize g * w = v
      simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    · rw [Odd.pow_injective (by decide : Odd 3) h₃, Zsqrtd.norm_def]; ring
  · exact (hbad η (.inl rfl) (g * w) (by rw [← hu, hw, mul_pow]; ring)).elim
  · exact (hbad (star η) (.inr rfl) (g * w) (by rw [← hu, hw, mul_pow]; ring)).elim

private lemma cop_three {a : ℤ} (h : ¬ 3 ∣ a) : IsCoprime a 3 :=
  (Int.prime_three.coprime_iff_not_dvd.mpr h).symm

private lemma cop_even {a b : ℤ} (h : IsCoprime a b) (he : 2 ∣ b) : IsCoprime a 2 :=
  h.of_isCoprime_of_dvd_right he

private lemma int_cubes {a b c : ℤ} (hc : IsCoprime a b) (h : a * b = c ^ 3) :
    ∃ u v : ℤ, a = u ^ 3 ∧ b = v ^ 3 ∧ c = u * v := by
  have aux {x y : ℤ} (hxy : IsCoprime x y) (he : x * y = c ^ 3) : ∃ u : ℤ, x = u ^ 3 := by
    obtain ⟨g, hg⟩ := exists_associated_pow_of_mul_eq_pow' hxy he
    rcases Int.associated_iff.mp hg with e | e
    · exact ⟨g, e.symm⟩
    · exact ⟨-g, by linarith⟩
  obtain ⟨u, hu⟩ := aux hc h
  obtain ⟨v, hv⟩ := aux hc.symm ((mul_comm _ _).trans h)
  refine ⟨u, v, hu, hv, Odd.pow_injective (by decide : Odd 3) ?_⟩
  change c ^ 3 = (u * v) ^ 3
  rw [mul_pow, ← hu, ← hv, h]

private lemma first_descent {X B Y : ℤ} (h : Good X B Y) :
    ∃ r t : ℤ, X = r ^ 2 + 2 * (3 * t) ^ 2 ∧ Y = r ^ 3 - 6 * r * (3 * t) ^ 2 ∧
      3 * t * (r ^ 2 - 6 * t ^ 2) = B ^ 3 := by
  have h2 := cop_even h.prim h.even
  have h3 := cop_three h.three
  have hc : IsCoprime (Y ^ 2 + 2 * (3 * B ^ 3) ^ 2) (8 * (3 * B ^ 3) ^ 2) := by
    rw [show Y ^ 2 + 2 * (3 * B ^ 3) ^ 2 = X ^ 3 by linarith only [h.eqn],
      show (8 : ℤ) = 2 ^ 3 by decide]
    exact (h2.pow_right.mul_right (h3.mul_right h.prim.pow_right).pow_right).pow_left
  have hn : (⟨Y, 3 * B ^ 3⟩ : R).norm = X ^ 3 := by
    simp [Zsqrtd.norm_def]; linarith only [h.eqn]
  obtain ⟨w, hw⟩ := exists_cube (isCoprime_star hc) hn
  have hn' := congrArg Zsqrtd.norm hw
  rw [hn, Zsqrtd.norm_pow] at hn'
  have hx := Odd.pow_injective (by decide : Odd 3) hn'
  have hi := congrArg Zsqrtd.im hw
  rw [im_cube] at hi
  change 3 * B ^ 3 = _ at hi
  have hr : Y = w.re ^ 3 - 6 * w.re * w.im ^ 2 := by
    change (⟨Y, 3 * B ^ 3⟩ : R).re = _
    rw [hw]; simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  have hd : 3 ∣ w.im ^ 3 := by
    have he : 3 ∣ 2 * w.im ^ 3 := ⟨w.im * w.re ^ 2 - B ^ 3, by linarith⟩
    exact (Int.prime_three.dvd_or_dvd he).resolve_left (by decide)
  obtain ⟨t, ht⟩ := Int.prime_three.dvd_of_dvd_pow hd
  rw [ht] at hi hr
  refine ⟨w.re, t, ?_, hr, by linarith only [hi]⟩
  rw [hx, Zsqrtd.norm_def, ht]; ring

private lemma middle_descent {X B Y r t : ℤ} (h : Good X B Y)
    (hx : X = r ^ 2 + 2 * (3 * t) ^ 2) (hb : 3 * t * (r ^ 2 - 6 * t ^ 2) = B ^ 3) :
    ∃ m n d e : ℤ, r = m * (m ^ 2 + 18 * n ^ 2) ∧ t = 9 * d ^ 3 ∧ e = m ^ 2 - 6 * n ^ 2 ∧
      B = 3 * d * e ∧ n * (m ^ 2 + 2 * n ^ 2) = 3 * d ^ 3 ∧ IsCoprime (m ^ 2 + 2 * n ^ 2) n ∧
      2 ∣ n := by
  have hxt : IsCoprime X (3 * t) := h.prim.pow_right.of_isCoprime_of_dvd_right ⟨_, hb.symm⟩
  have hcop : IsCoprime (r ^ 2 - 6 * t ^ 2) (3 * t) := by
    convert hxt.add_mul_right_left (-8 * t) using 1; rw [hx]; ring
  have he2 : IsCoprime (r ^ 2 - 6 * t ^ 2) 2 := by
    convert (cop_even h.prim h.even).add_mul_right_left (-12 * t ^ 2) using 1; rw [hx]; ring
  obtain ⟨d', e, hd', he, hB⟩ := int_cubes hcop.symm hb
  obtain ⟨d, hdd⟩ : (3 : ℤ) ∣ d' := Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨_, hd'.symm⟩
  rw [hdd] at hd' hB
  have ht : t = 9 * d ^ 3 := by linarith only [hd']
  have hr : ¬ 3 ∣ r := by
    intro h3
    obtain ⟨z, hz⟩ := h3
    exact h.three ⟨3 * z ^ 2 + 6 * t ^ 2, by rw [hx, hz]; ring⟩
  have hcn : IsCoprime (e ^ 3) (24 * t ^ 2) := by
    rw [← he, show 24 * t ^ 2 = 2 ^ 3 * 3 * t ^ 2 by ring]
    exact (he2.pow_right.mul_right hcop.of_mul_right_left).mul_right
      hcop.of_mul_right_right.pow_right
  obtain ⟨m, n, hm, hn, he'⟩ := cube_six hr (by rw [ht]; omega) he hcn
  have hmn : n * (m ^ 2 + 2 * n ^ 2) = 3 * d ^ 3 := by linarith only [ht, hn]
  have hen : IsCoprime e n := by
    rw [he] at hcop
    have hh := hcop.of_isCoprime_of_dvd_left (dvd_pow_self e (by decide : 3 ≠ 0))
    apply hh.of_isCoprime_of_dvd_right
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hce : IsCoprime e 2 := by
    rw [he] at he2
    exact he2.of_isCoprime_of_dvd_left (dvd_pow_self e (by decide : 3 ≠ 0))
  have hc : IsCoprime (m ^ 2 + 2 * n ^ 2) n := by
    convert hen.add_mul_right_left (8 * n) using 1; rw [he']; ring
  have h2 : 2 ∣ d := by
    have hh := h.even
    rw [hB] at hh
    exact (Int.prime_two.dvd_or_dvd (hce.symm.dvd_of_dvd_mul_right hh)).resolve_left (by decide)
  have hd2 : 2 ∣ n := by
    have hcoe : IsCoprime (m ^ 2 + 2 * n ^ 2) 2 := by
      convert hce.add_mul_right_left (4 * n ^ 2) using 1; rw [he']; ring
    apply hcoe.symm.dvd_of_dvd_mul_right
    rw [hmn]
    exact dvd_mul_of_dvd_right (dvd_pow h2 (by decide : (3 : ℕ) ≠ 0)) _
  exact ⟨m, n, d, e, hm, ht, he', hB, hmn, hc, hd2⟩

private lemma split_cubes {n z d : ℤ} (hc : IsCoprime z n) (he : n * z = 3 * d ^ 3) :
    (∃ a b : ℤ, n = 3 * b ^ 3 ∧ z = a ^ 3 ∧ d = a * b) ∨
      (∃ a b : ℤ, n = b ^ 3 ∧ z = 3 * a ^ 3 ∧ d = a * b ∧ ¬ 3 ∣ b) := by
  rcases Int.prime_three.dvd_or_dvd (show 3 ∣ n * z from ⟨_, he⟩) with hd | hd
  · obtain ⟨v, hv⟩ := hd
    rw [hv] at hc he
    obtain ⟨a, b, ha, hb, hd⟩ := int_cubes hc.of_mul_right_right
      (show z * v = d ^ 3 by linarith)
    exact Or.inl ⟨a, b, by rw [hv, hb], ha, hd⟩
  · obtain ⟨v, hv⟩ := hd
    rw [hv] at hc he
    obtain ⟨a, b, ha, hb, hd⟩ := int_cubes hc.of_mul_left_right
      (show v * n = d ^ 3 by linarith)
    have hn := Int.prime_three.coprime_iff_not_dvd.mp hc.of_mul_left_left
    exact Or.inr ⟨a, b, hb, by rw [hv, ha], hd,
      fun h => hn (by rw [hb]; exact dvd_pow h (by decide))⟩

/-- Each good triple has a smaller good preimage
or a preimage with numerator divisible by three. -/
private lemma descend {X B Y : ℤ} (h : Good X B Y) :
    (∃ x b c : ℤ, Good x b c ∧ b.natAbs < B.natAbs ∧ Lifted X B Y x b c 1) ∨
    (∃ a b m : ℤ, m ^ 2 + 2 * b ^ 6 = 3 * a ^ 3 ∧ IsCoprime a b ∧ 2 ∣ b ∧
      ¬ 3 ∣ b ∧ a % 3 = 1 ∧ Lifted X B Y (3 * a) b (3 * m) 27) := by
  obtain ⟨r, t, hx, hy, hb⟩ := first_descent h
  obtain ⟨m, n, d, e, hr, ht, he, hB, hmn, hc, hn⟩ := middle_descent h hx hb
  rcases split_cubes hc hmn with ⟨a, b, hn', ha, hd⟩ | ⟨a, b, hn', ha, hd, hb3⟩
  · have hg : a ^ 3 = m ^ 2 + 18 * b ^ 6 := by rw [← ha, hn']; ring
    rw [ha, hn'] at hc
    have hc' : IsCoprime a (3 * b ^ 3) := hc.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide))
    have hab := hc'.of_mul_right_right.of_isCoprime_of_dvd_right (dvd_pow_self b (by decide))
    have ha3 := Int.prime_three.coprime_iff_not_dvd.mp hc'.of_mul_right_left.symm
    rw [hn'] at hn
    have hb2 := Int.prime_two.dvd_of_dvd_pow
      ((Int.prime_two.dvd_or_dvd hn).resolve_left (by decide))
    have hdiv : 3 * b ∣ B := ⟨a * e, by rw [hB, hd]; ring⟩
    have hlt := Nat.le_of_dvd (Int.natAbs_pos.mpr h.nz) (Int.natAbs_dvd_natAbs.mpr hdiv)
    rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide] at hlt
    have hnz : b ≠ 0 := by rintro rfl; exact h.nz (by simpa using hdiv)
    refine Or.inl ⟨a, b, m, ⟨hg, hab, ha3, hb2, hnz⟩, by omega, ?_⟩
    rw [hr, ht, hd, hn'] at hx hy
    rw [hd, he, hn'] at hB
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]; ring
    · rw [hB, hg]; ring
    · rw [hy]; ring
  · have hg : m ^ 2 + 2 * b ^ 6 = 3 * a ^ 3 := by rw [← ha, hn']; ring
    rw [ha, hn'] at hc
    have hab : IsCoprime a b :=
      (hc.of_mul_left_right.of_isCoprime_of_dvd_left (dvd_pow_self a (by decide)))
        |>.of_isCoprime_of_dvd_right (dvd_pow_self b (by decide))
    rw [hn'] at hn
    have hb2 := Int.prime_two.dvd_of_dvd_pow hn
    refine Or.inr ⟨a, b, m, hg, hab, hb2, hb3, singular_residue hg hab hb3, ?_⟩
    rw [hr, ht, hd, hn'] at hx hy
    rw [hd, he, hn'] at hB
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]; ring
    · rw [hB]; linear_combination 81 * a * b * hg
    · rw [hy]; ring

/-- `z` is divisible by `d` with quotient prime to three. -/
private def Precise (d z : ℤ) : Prop := ∃ t, z = d * t ∧ ¬ 3 ∣ t

/-- A multiple `d` of three divides `B` to a quotient prime to three, its square divides
`X - 1`, and each split factor has square differing from one by `d` times a unit modulo three. -/
private def Invariant (X B Y : ℤ) : Prop :=
  ∃ d : ℤ, 3 ∣ d ∧ Precise d B ∧ d ^ 2 ∣ X - 1 ∧
    ∀ u v : ℤ, SplitAt X B Y u v → Precise d (u ^ 2 - 1) ∧ Precise d (v ^ 2 - 1)

/-- The signed form in the factorisation of the tripling polynomial. -/
private def f (x b c : ℤ) : ℤ :=
  4 * c ^ 2 * ((c + 3 * b ^ 3) ^ 2 - (x + 3 * b ^ 2) * (x - 3 * b ^ 2) ^ 2) -
    (x ^ 4 + 144 * x * b ^ 6) * (x - 3 * b ^ 2) ^ 2

private def fx (x b : ℤ) : ℤ :=
  2592 * b ^ 12 - 1944 * x * b ^ 10 + 648 * x ^ 2 * b ^ 8 - 288 * x ^ 3 * b ^ 6 +
    27 * x ^ 4 * b ^ 4 + 18 * x ^ 5 * b ^ 2 - x ^ 6

private def fy (x b : ℤ) : ℤ := 24 * (x ^ 3 - 18 * b ^ 6) * b ^ 3

private def dx (x b : ℤ) : ℤ :=
  (x ^ 3 - 18 * b ^ 6) * (x ^ 3 + 144 * b ^ 6) ^ 2 + 2 * (27 * x ^ 3 * b ^ 3) ^ 2

private def dy (x b : ℤ) : ℤ :=
  (x ^ 3 + 144 * b ^ 6) * ((x ^ 3 - 18 * b ^ 6) * (x ^ 3 + 144 * b ^ 6) ^ 2 -
    6 * (27 * x ^ 3 * b ^ 3) ^ 2)

private def db (x b : ℤ) : ℤ := 3 * x * b * (x ^ 3 - 72 * b ^ 6)

private lemma f_eq {x b c : ℤ} (he : x ^ 3 = c ^ 2 + 18 * b ^ 6) :
    f x b c = fx x b + c * fy x b := by
  unfold f fx fy
  rw [show (c + 3 * b ^ 3) ^ 2 = c ^ 2 + 6 * c * b ^ 3 + 9 * b ^ 6 by ring,
    show c ^ 2 = x ^ 3 - 18 * b ^ 6 by linarith]
  ring

private lemma lift_eq {X B Y x b c k : ℤ} (he : x ^ 3 = c ^ 2 + 18 * b ^ 6)
    (hl : Lifted X B Y x b c k) :
    k ^ 2 * X = dx x b ∧ k * B = db x b ∧ k ^ 3 * Y = c * dy x b := by
  obtain ⟨hx, hb, hy⟩ := hl
  have hc : c ^ 2 = x ^ 3 - 18 * b ^ 6 := by linarith
  refine ⟨?_, hb, ?_⟩
  · rw [hx, mul_pow, hc]; unfold dx; ring
  · rw [hy, mul_pow, pow_succ c 2, hc]; unfold dy; ring

/-- The product of the two signed forms in the tripling identities. -/
private lemma f_prod {X B Y x b c k : ℤ} (he : x ^ 3 = c ^ 2 + 18 * b ^ 6)
    (hl : Lifted X B Y x b c k) :
    f x b c * f x b (-c) = k ^ 2 * (X - 3 * B ^ 2) * (x - 3 * b ^ 2) ^ 3 := by
  obtain ⟨hx, hb, _⟩ := lift_eq he hl
  rw [f_eq he, f_eq (c := -c) (by simpa using he), neg_mul, ← sub_eq_add_neg,
    ← sq_sub_sq, mul_pow, show c ^ 2 = x ^ 3 - 18 * b ^ 6 by linarith,
    show k ^ 2 * (X - 3 * B ^ 2) = dx x b - 3 * (db x b) ^ 2 by rw [← hx, ← hb]; ring]
  unfold fx fy dx db
  ring

/-- The term independent of the ordinate in the quotient in `f_dvd`. -/
private def qx (x b : ℤ) : ℤ :=
  1119744 * b ^ 21 - 419904 * x ^ 2 * b ^ 17 + 93312 * x ^ 3 * b ^ 15 +
    11664 * x ^ 5 * b ^ 11 - 3240 * x ^ 6 * b ^ 9 - 81 * x ^ 8 * b ^ 5 - 57 * x ^ 9 * b ^ 3

/-- The coefficient of the ordinate in the quotient in `f_dvd`. -/
private def qy (x b : ℤ) : ℤ :=
  373248 * b ^ 18 - 279936 * x * b ^ 16 - 46656 * x ^ 2 * b ^ 14 + 31104 * x ^ 3 * b ^ 12 +
    19440 * x ^ 4 * b ^ 10 - 10368 * x ^ 5 * b ^ 8 + 1512 * x ^ 6 * b ^ 6 -
    216 * x ^ 7 * b ^ 4 - 9 * x ^ 8 * b ^ 2 - x ^ 9

private lemma f_real (x b : ℤ) :
    fx x b * (3 * db x b ^ 3) + (x ^ 3 - 18 * b ^ 6) * fy x b * dy x b =
      (dx x b - 3 * db x b ^ 2) * qx x b := by
  unfold fx fy dy db dx qx
  ring

private lemma f_imag (x b : ℤ) :
    fx x b * dy x b + fy x b * (3 * db x b ^ 3) = (dx x b - 3 * db x b ^ 2) * qy x b := by
  unfold fx fy dy db dx qy
  ring

private lemma f_dvd {X B Y x b c k : ℤ} (he : x ^ 3 = c ^ 2 + 18 * b ^ 6)
    (hl : Lifted X B Y x b c k) :
    X - 3 * B ^ 2 ∣ f x b c * (k ^ 3 * (Y + 3 * B ^ 3)) := by
  obtain ⟨hx, hb, hy⟩ := lift_eq he hl
  refine ⟨k ^ 2 * (qx x b + c * qy x b), ?_⟩
  rw [f_eq he, show k ^ 3 * (Y + 3 * B ^ 3) = c * dy x b + 3 * db x b ^ 3 by
    rw [← hy, ← hb]; ring]
  have hd : dx x b - 3 * db x b ^ 2 = k ^ 2 * (X - 3 * B ^ 2) := by rw [← hx, ← hb]; ring
  have hr := f_real x b
  have hi := f_imag x b
  rw [hd] at hr hi
  linear_combination hr + c * hi - fy x b * dy x b * he

private lemma Lifted.neg {X B Y x b c k : ℤ} (h : Lifted X B Y x b c k) :
    Lifted X B (-Y) x b (-c) k := by
  obtain ⟨hx, hb, hy⟩ := h
  exact ⟨by simpa using hx, hb, by linear_combination -hy⟩

private lemma cop_congr {u v w : ℤ} (h : IsCoprime u v) (hd : u ∣ w - v) : IsCoprime u w := by
  obtain ⟨t, ht⟩ := hd
  rw [show w = v + t * u by linarith]
  exact (h.symm.add_mul_right_left t).symm

private lemma Good.neg {X B Y : ℤ} (h : Good X B Y) : Good X B (-Y) :=
  ⟨by simpa using h.eqn, h.prim, h.three, h.even, h.nz⟩

private lemma SplitAt.flip {X B Y u v : ℤ} (h : SplitAt X B Y u v) : SplitAt X B (-Y) v u := by
  obtain ⟨hd, hu, hv⟩ := h
  exact ⟨hd.trans (mul_comm _ _),
    by rw [show -Y - 3 * B ^ 3 = -(Y + 3 * B ^ 3) by ring]; exact dvd_neg.mpr hv,
    by rw [show -Y + 3 * B ^ 3 = -(Y - 3 * B ^ 3) by ring]; exact dvd_neg.mpr hu⟩

private lemma cop_factor {X B Y x b c k u v : ℤ} (g : Good X B Y)
    (he : x ^ 3 = c ^ 2 + 18 * b ^ 6) (hl : Lifted X B Y x b c k)
    (hk : k ∣ 27) (hs : SplitAt X B Y u v) : IsCoprime u (f x b (-c)) := by
  obtain ⟨hd, hu, _⟩ := hs
  have huD : u ∣ X - 3 * B ^ 2 := ⟨_, hd⟩
  have hcB : IsCoprime u B := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ huD
    convert g.prim.add_mul_right_left (-3 * B) using 1; ring
  have hc3 : IsCoprime u 3 := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ huD
    convert (cop_three g.three).add_mul_right_left (-(B ^ 2)) using 1; ring
  have hc2 := cop_even hcB g.even
  have hck : IsCoprime u k := (hc3.pow_right (n := 3)).of_isCoprime_of_dvd_right hk
  have hcb : IsCoprime u b := (hck.mul_right hcB).of_isCoprime_of_dvd_right (by
    rw [hl.2.1]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hcy : IsCoprime u Y := cop_congr (hc3.mul_right hcB.pow_right) hu
  have hcc : IsCoprime u c := (hck.pow_right.mul_right hcy).of_isCoprime_of_dvd_right (by
    rw [(lift_eq he hl).2.2]; exact dvd_mul_right _ _)
  have hplus : IsCoprime u (Y + 3 * B ^ 3) := by
    apply cop_congr (v := 2 * (3 * B ^ 3)) (hc2.mul_right (hc3.mul_right hcB.pow_right))
    convert hu using 1; ring
  have hfu : u ∣ f x b c := (hck.pow_right.mul_right hplus).dvd_of_dvd_mul_right
    (huD.trans (f_dvd he hl))
  have h48 : IsCoprime u 48 := by
    rw [show (48 : ℤ) = 2 ^ 4 * 3 by decide]
    exact hc2.pow_right.mul_right hc3
  apply cop_congr (v := -(48 * c ^ 3 * b ^ 3))
    ((h48.mul_right hcc.pow_right).mul_right hcb.pow_right).neg_right
  convert hfu using 1
  unfold f; ring

private lemma factor_result {w z u v p q t : ℤ}
    (h : w * z = t * (u * v) * (p * q) ^ 3)
    (huz : IsCoprime u z) (hqz : IsCoprime q z) (hwv : IsCoprime w v)
    (hwp : IsCoprime w p) (hwt : IsCoprime w t) : w ^ 2 = u ^ 2 * (q ^ 2) ^ 3 := by
  have he : w * z = (u * q ^ 3) * (t * v * p ^ 3) := by rw [h]; ring
  have ha : u * q ^ 3 ∣ w := (huz.mul_left hqz.pow_left).dvd_of_dvd_mul_right ⟨_, he⟩
  have hb : w ∣ u * q ^ 3 := ((hwt.mul_right hwv).mul_right hwp.pow_right).dvd_of_dvd_mul_right
    ⟨_, he.symm⟩
  rcases Int.associated_iff.mp (associated_of_dvd_dvd hb ha) with e | e <;> rw [e] <;> ring

private lemma local_factor {p c s d : ℤ} (h₂ : IsCoprime p 2) (hs : IsCoprime p s)
    (hd : p ∣ d) (hc : p ∣ c - s) (A B : ℤ) :
    IsCoprime p (4 * c ^ 2 * ((c + s) ^ 2 - A * d ^ 2) - B * d ^ 2) := by
  have h₀ : IsCoprime p (16 * s ^ 4) := by
    rw [show (16 : ℤ) = 2 ^ 4 by decide]
    exact h₂.pow_right.mul_right hs.pow_right
  apply cop_congr h₀
  have aux : p ∣ 4 * c ^ 2 * (c + s) ^ 2 - 16 * s ^ 4 := by
    obtain ⟨t, ht⟩ := hc
    refine ⟨4 * t * (c + 2 * s) * (c * (c + s) + 2 * s ^ 2), ?_⟩
    linear_combination 4 * (c + 2 * s) * (c * (c + s) + 2 * s ^ 2) * ht
  have ht := dvd_mul_of_dvd_right (dvd_pow hd (by decide : (2 : ℕ) ≠ 0)) (4 * c ^ 2 * A + B)
  convert dvd_sub aux ht using 1; ring

private lemma f_local {x b c p : ℤ} (h : IsCoprime p b) (hb : 2 ∣ b)
    (h3 : IsCoprime p 3) (hx : p ∣ x - 3 * b ^ 2) (hc : p ∣ c - 3 * b ^ 3) :
    IsCoprime p (f x b c) :=
  local_factor (cop_even h hb) (h3.mul_right h.pow_right) hx hc _ _

/-- The square of the signed form for a good preimage. -/
private lemma f_step {X B Y x b c u v p q : ℤ} (h : Good X B Y) (g : Good x b c)
    (hl : Lifted X B Y x b c 1) (hs : SplitAt X B Y u v) (ht : SplitAt x b c p q) :
    f x b c ^ 2 = u ^ 2 * (q ^ 2) ^ 3 := by
  have h1 : IsCoprime (x - 3 * b ^ 2) b := by
    convert g.prim.add_mul_right_left (-3 * b) using 1; ring
  have h2 : IsCoprime (x - 3 * b ^ 2) 3 := by
    convert (cop_three g.three).add_mul_right_left (-(b ^ 2)) using 1; ring
  rw [ht.1] at h1 h2
  have hf := f_prod g.eqn hl
  rw [ht.1, hs.1, one_pow] at hf
  have hneg := cop_factor h.neg (c := -c) g.neg.eqn hl.neg (by decide) hs.flip
  rw [neg_neg] at hneg
  exact factor_result hf (cop_factor h g.eqn hl (by decide) hs)
    (f_local h1.of_mul_left_right g.even h2.of_mul_left_right ⟨_, ht.flip.1⟩ ht.flip.2.1)
    hneg.symm (f_local h1.of_mul_left_left g.even h2.of_mul_left_left ⟨_, ht.1⟩ ht.2.1).symm
    (by exact ⟨0, 1, by ring⟩)

private lemma unit_three {x y : ℤ} (h : ¬ 3 ∣ x) (g : ¬ 3 ∣ y) : ¬ 3 ∣ x * y :=
  fun e => g ((Int.prime_three.dvd_or_dvd e).resolve_left h)

private lemma Precise.plus {d z w : ℤ} (h : Precise d z) (hd : 3 * d ∣ w) :
    Precise d (z + w) := by
  obtain ⟨t, ht, hn⟩ := h
  obtain ⟨s, hs⟩ := hd
  exact ⟨t + 3 * s, by rw [ht, hs]; ring, by omega⟩

private lemma Precise.cube {d t : ℤ} (hd : 3 ∣ d) (h : Precise d (t - 1)) :
    Precise (3 * d) (t ^ 3 - 1) := by
  obtain ⟨u, hu, hn⟩ := h
  obtain ⟨w, hw⟩ := hd
  rw [show t = d * u + 1 by linarith, hw]
  exact ⟨u + 3 * (w * u ^ 2 + w ^ 2 * u ^ 3), by ring, by omega⟩

private lemma precise_step {d u q f₀ : ℤ} (hd : 3 ∣ d) (hq : Precise d (q ^ 2 - 1))
    (hu : ¬ 3 ∣ u) (hf : 9 * d ∣ f₀ + 1) (he : f₀ ^ 2 = u ^ 2 * (q ^ 2) ^ 3) :
    Precise (3 * d) (u ^ 2 - 1) := by
  obtain ⟨w, hw, hn⟩ := Precise.cube hd hq
  have hun : ¬ 3 ∣ -(u ^ 2) := by
    rw [dvd_neg]
    exact fun e => hu (Int.prime_three.dvd_of_dvd_pow e)
  have h₁ : Precise (3 * d) (-(u ^ 2) * ((q ^ 2) ^ 3 - 1)) :=
    ⟨-(u ^ 2) * w, by rw [hw]; ring, unit_three hun hn⟩
  have h₂ : 3 * (3 * d) ∣ f₀ ^ 2 - 1 := by
    rw [show 3 * (3 * d) = 9 * d by ring, show f₀ ^ 2 - 1 = (f₀ + 1) * (f₀ - 1) by ring]
    exact dvd_mul_of_dvd_left hf _
  convert h₁.plus h₂ using 1
  rw [he]; ring

private lemma step_congr {d X B Y x b c : ℤ} (hd : 3 ∣ d) (hb : d ∣ b)
    (hx : d ^ 2 ∣ x - 1) (g : Good x b c) (hl : Lifted X B Y x b c 1) :
    (3 * d) ^ 2 ∣ X - 1 ∧ 9 * d ∣ f x b c + 1 := by
  obtain ⟨w, hw⟩ := hd
  obtain ⟨t, ht⟩ := hb
  obtain ⟨m, hm⟩ := hx
  have hd3 : 3 ∣ x - 1 := ⟨3 * w ^ 2 * m, by rw [hm, hw]; ring⟩
  have hc : 3 ∣ x ^ 2 + x + 1 := by
    obtain ⟨j, hj⟩ := hd3
    exact ⟨3 * j ^ 2 + 3 * j + 1, by rw [show x = 3 * j + 1 by omega]; ring⟩
  have hx3 : 3 * d ^ 2 ∣ x ^ 3 - 1 := by
    rw [show x ^ 3 - 1 = (x ^ 2 + x + 1) * (x - 1) by ring]
    exact mul_dvd_mul hc ⟨_, hm⟩
  have hx9 : (3 * d) ^ 2 ∣ x ^ 9 - 1 := by
    obtain ⟨j, hj⟩ := hx3
    rw [show x ^ 9 - 1 = (x ^ 3 - 1) * ((x ^ 3) ^ 2 + x ^ 3 + 1) by ring]
    exact ⟨j * (3 * (d ^ 2 * j) ^ 2 + 3 * d ^ 2 * j + 1), by
      rw [show x ^ 3 = 3 * d ^ 2 * j + 1 by linarith]; ring⟩
  have hd6 : (3 * d) ^ 2 ∣ b ^ 6 := ⟨9 * w ^ 4 * t ^ 6, by rw [ht, hw]; ring⟩
  have hd2 : 9 * d ∣ 3 * b ^ 2 := ⟨w * t ^ 2, by rw [ht, hw]; ring⟩
  constructor
  · have he := (lift_eq g.eqn hl).1
    rw [one_pow, one_mul] at he
    rw [he, show dx x b - 1 = x ^ 9 - 1 + b ^ 6 * (1728 * x ^ 6 +
      15552 * x ^ 3 * b ^ 6 - 373248 * b ^ 12) by unfold dx; ring]
    exact dvd_add hx9 (dvd_mul_of_dvd_left hd6 _)
  · have hx6 : 9 * d ∣ x ^ 6 - 1 := by
      rw [show x ^ 6 - 1 = (x ^ 3 - 1) * (x ^ 3 + 1) by ring]
      have ht : 9 * d ∣ 3 * d ^ 2 := ⟨w, by rw [hw]; ring⟩
      exact dvd_mul_of_dvd_left (ht.trans hx3) _
    rw [f_eq g.eqn, show fx x b + c * fy x b + 1 = -(x ^ 6 - 1) + 3 * b ^ 2 *
      (864 * b ^ 10 - 648 * x * b ^ 8 + 216 * x ^ 2 * b ^ 6 - 96 * x ^ 3 * b ^ 4 +
      9 * x ^ 4 * b ^ 2 + 6 * x ^ 5 + 8 * c * (x ^ 3 - 18 * b ^ 6) * b) by
      unfold fx fy; ring]
    exact dvd_add (dvd_neg.mpr hx6) (dvd_mul_of_dvd_left hd2 _)

private lemma invariant_step {X B Y x b c : ℤ} (h : Good X B Y) (g : Good x b c)
    (hl : Lifted X B Y x b c 1) (ih : Invariant x b c) : Invariant X B Y := by
  obtain ⟨d, hd, ⟨t, ht, hn⟩, hx, hpq⟩ := ih
  have hb : Precise (3 * d) B := by
    have he : ¬ 3 ∣ x ^ 3 - 72 * b ^ 6 := by
      intro ha
      exact g.three (Int.prime_three.dvd_of_dvd_pow (n := 3) (by omega))
    refine ⟨x * t * (x ^ 3 - 72 * b ^ 6), ?_, unit_three (unit_three g.three hn) he⟩
    have hh := hl.2.1
    rw [one_mul, ht] at hh
    rw [hh, ht]; ring
  obtain ⟨hs, hf⟩ := step_congr hd ⟨_, ht⟩ hx g hl
  refine ⟨3 * d, dvd_mul_right _ _, hb, hs, ?_⟩
  intro u v huv
  have h3 : ¬ 3 ∣ u * v := by rw [← huv.1]; have := h.three; omega
  have hdiv : x - 3 * b ^ 2 ∣ (c - 3 * b ^ 3) * (c + 3 * b ^ 3) :=
    ⟨x ^ 2 + 3 * x * b ^ 2 + 9 * b ^ 4, by linear_combination -g.eqn⟩
  obtain ⟨p, q, hp, hq, hdvd⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  have hpq' : SplitAt x b c p q := ⟨hdvd, hp, hq⟩
  obtain ⟨h₁, h₂⟩ := hpq p q hpq'
  exact ⟨precise_step hd h₂ (fun e => h3 (dvd_mul_of_dvd_left e _)) hf
      (f_step h g hl huv hpq'),
    precise_step hd h₁ (fun e => h3 (dvd_mul_of_dvd_right e _))
      (step_congr hd ⟨_, ht⟩ hx g.neg hl.neg).2 (f_step h.neg g.neg hl.neg huv.flip hpq'.flip)⟩

/-- The signed form divided by `81` at the preimage with numerator divisible by three. -/
private def smallF (a b m : ℤ) : ℤ :=
  4 * m ^ 2 * ((m + b ^ 3) ^ 2 - 3 * (a + b ^ 2) * (a - b ^ 2) ^ 2) -
    (9 * a ^ 4 + 48 * a * b ^ 6) * (a - b ^ 2) ^ 2

private lemma smallF_factor {X B Y a b m u v : ℤ} (h : Good X B Y)
    (hm : m ^ 2 + 2 * b ^ 6 = 3 * a ^ 3) (hab : IsCoprime a b) (hb : 2 ∣ b)
    (hl : Lifted X B Y (3 * a) b (3 * m) 27) (hs : SplitAt X B Y u v)
    (hm3 : ¬ 3 ∣ m + b ^ 3) (hw : ¬ 3 ∣ smallF a b m) :
    ∃ q : ℤ, ¬ 3 ∣ q ∧ smallF a b m ^ 2 = u ^ 2 * (q ^ 2) ^ 3 := by
  have hd : a - b ^ 2 ∣ (m - b ^ 3) * (m + b ^ 3) :=
    ⟨3 * (a ^ 2 + a * b ^ 2 + b ^ 4), by linear_combination hm⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hq3 : ¬ 3 ∣ q := fun e => hm3 (e.trans hq)
  have hc : IsCoprime (p * q) b := by
    rw [← hpq]; convert hab.add_mul_right_left (-b) using 1; ring
  have he : (3 * a) ^ 3 = (3 * m) ^ 2 + 18 * b ^ 6 := by linarith
  have hf : f (3 * a) b (3 * m) = 81 * smallF a b m := by unfold f smallF; ring
  have hh := f_prod he hl
  rw [hf, hs.1, show 3 * a - 3 * b ^ 2 = 3 * (p * q) by rw [← hpq]; ring] at hh
  have hv := cop_factor h.neg (c := -(3 * m)) (by simpa using he) hl.neg (dvd_refl _) hs.flip
  rw [neg_neg, hf] at hv
  refine ⟨q, hq3, factor_result (p := p) (z := f (3 * a) b (-(3 * m))) (t := 3 ^ 5) ?_
    (cop_factor h he hl (dvd_refl _) hs) ?_ hv.of_mul_right_right.symm ?_ (cop_three hw).pow_right⟩
  · linarith only [hh]
  · apply f_local hc.of_mul_left_right hb (cop_three hq3)
    · exact ⟨3 * p, by linear_combination 3 * hpq⟩
    · obtain ⟨t, ht⟩ := hq
      exact ⟨-3 * t, by linear_combination -3 * ht⟩
  · exact (local_factor (cop_even hc.of_mul_left_left hb) hc.of_mul_left_left.pow_right
      ⟨q, hpq⟩ hp _ _).symm

private lemma precise_three {t : ℤ} (h : (t : ZMod 9) ^ 2 = 4 ∨ (t : ZMod 9) ^ 2 = 7) :
    Precise 3 (t ^ 2 - 1) := by
  have hv := ZMod.val_intCast (n := 9) (t ^ 2)
  rw [Int.cast_pow] at hv
  refine ⟨(t ^ 2 - 1) / 3, ?_, ?_⟩ <;> rcases h with h | h <;> rw [h] at hv <;>
    simp only [show (4 : ZMod 9).val = 4 by decide, show (7 : ZMod 9).val = 7 by decide] at hv <;>
    omega

private lemma precise_base {X B Y a b m u v : ℤ} (h : Good X B Y)
    (hm : m ^ 2 + 2 * b ^ 6 = 3 * a ^ 3) (hab : IsCoprime a b) (hb : 2 ∣ b)
    (hb3 : ¬ 3 ∣ b) (ha : a % 3 = 1) (hl : Lifted X B Y (3 * a) b (3 * m) 27)
    (hs : SplitAt X B Y u v) (hm3 : ¬ 3 ∣ m + b ^ 3) (hD : 9 ∣ X - 3 * B ^ 2 - 1) :
    Precise 3 (u ^ 2 - 1) ∧ Precise 3 (v ^ 2 - 1) := by
  have ht : ∀ i j l : ZMod 9, i.val % 3 = 1 → j.val % 3 ≠ 0 →
      l ^ 2 + 2 * j ^ 6 = 3 * i ^ 3 → (l + j ^ 3).val % 3 ≠ 0 →
      4 * l ^ 2 * ((l + j ^ 3) ^ 2 - 3 * (i + j ^ 2) * (i - j ^ 2) ^ 2) -
        (9 * i ^ 4 + 48 * i * j ^ 6) * (i - j ^ 2) ^ 2 = 7 := by decide
  have hw : (smallF a b m : ZMod 9) = 7 := by
    unfold smallF; push_cast
    have hv := ZMod.val_intCast (n := 9) (m + b ^ 3)
    push_cast at hv
    have hm0 := congrArg (Int.cast : ℤ → ZMod 9) hm
    push_cast at hm0
    exact ht a b m (by have := ZMod.val_intCast (n := 9) a; omega)
      (by have := ZMod.val_intCast (n := 9) b; omega) hm0 (by omega)
  have hn : ¬ 3 ∣ smallF a b m := by
    have hv := ZMod.val_intCast (n := 9) (smallF a b m)
    rw [hw] at hv
    rw [show (7 : ZMod 9).val = 7 by decide] at hv
    omega
  obtain ⟨q, hq, he⟩ := smallF_factor h hm hab hb hl hs hm3 hn
  have hu : (u : ZMod 9) ^ 2 = 4 := by
    have hp : ∀ j : ZMod 9, j.val % 3 ≠ 0 → (j ^ 2) ^ 3 = 1 := by decide
    have he' := congrArg (Int.cast : ℤ → ZMod 9) he
    push_cast at he'
    rw [hw, hp _ (by have := ZMod.val_intCast (n := 9) q; omega), mul_one] at he'
    exact he'.symm.trans (by decide)
  have hv : (v : ZMod 9) ^ 2 = 7 := by
    rw [hs.1] at hD
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hD
    push_cast at hd
    have tt : ∀ i j : ZMod 9, i ^ 2 = 4 → i * j - 1 = 0 → j ^ 2 = 7 := by decide
    exact tt _ _ hu hd
  exact ⟨precise_three (.inl hu), precise_three (.inr hv)⟩

private lemma invariant_base {X B Y a b m : ℤ} (h : Good X B Y)
    (hm : m ^ 2 + 2 * b ^ 6 = 3 * a ^ 3) (hab : IsCoprime a b) (hb : 2 ∣ b)
    (hb3 : ¬ 3 ∣ b) (ha : a % 3 = 1) (hl : Lifted X B Y (3 * a) b (3 * m) 27) :
    Invariant X B Y := by
  have he : ¬ 3 ∣ 3 * a ^ 3 - 8 * b ^ 6 := by
    have : ¬ 3 ∣ b ^ 6 := fun e => hb3 (Int.prime_three.dvd_of_dvd_pow e)
    omega
  have hB : Precise 3 B := ⟨a * b * (3 * a ^ 3 - 8 * b ^ 6), by linarith only [hl.2.1],
    unit_three (unit_three (by omega) hb3) he⟩
  have hX : 9 ∣ X - 1 := by
    have hx : X = (m * (m ^ 2 + 18 * b ^ 6)) ^ 2 + 2 * (27 * a ^ 3 * b ^ 3) ^ 2 := by
      linarith only [hl.1]
    have ht : ∀ i j l : ZMod 9, i.val % 3 = 1 → j.val % 3 ≠ 0 →
        l ^ 2 + 2 * j ^ 6 = 3 * i ^ 3 → (l * (l ^ 2 + 18 * j ^ 6)) ^ 2 +
        2 * (27 * i ^ 3 * j ^ 3) ^ 2 - 1 = 0 := by decide
    rw [hx]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    push_cast
    have hm' := congrArg (Int.cast : ℤ → ZMod 9) hm
    push_cast at hm'
    exact ht a b m (by have := ZMod.val_intCast (n := 9) a; omega)
      (by have := ZMod.val_intCast (n := 9) b; omega) hm'
  refine ⟨3, dvd_refl _, hB, hX, ?_⟩
  intro u v hs
  have hD : 9 ∣ X - 3 * B ^ 2 - 1 := by
    obtain ⟨t, ht, _⟩ := hB
    obtain ⟨s, hS⟩ := hX
    exact ⟨s - 3 * t ^ 2, by rw [ht]; linarith⟩
  by_cases hm3 : 3 ∣ m + b ^ 3
  · have hm3' : ¬ 3 ∣ -m + b ^ 3 := by
      have : ¬ 3 ∣ b ^ 3 := fun e => hb3 (Int.prime_three.dvd_of_dvd_pow e)
      omega
    have hl' : Lifted X B (-Y) (3 * a) b (3 * -m) 27 := by rw [mul_neg]; exact hl.neg
    exact (precise_base h.neg (m := -m) (by simpa using hm) hab hb hb3 ha hl' hs.flip hm3' hD).symm
  · exact precise_base h hm hab hb hb3 ha hl hs hm3 hD

private lemma invariant {X B Y : ℤ} (h : Good X B Y) : Invariant X B Y := by
  induction n : B.natAbs using Nat.strong_induction_on generalizing X B Y with
  | ind n ih =>
    rcases descend h with ⟨x, b, c, g, lt, hl⟩ | ⟨a, b, m, hm, hab, hb, hb3, ha, hl⟩
    · exact invariant_step h g hl (ih _ (lt.trans_eq n) g rfl)
    · exact invariant_base h hm hab hb hb3 ha hl

/-- A nontrivial integral solution gives a good triple with a unit factor. -/
private lemma translate {x y : ℤ} (h : y ^ 2 + 2 = 3 * x ^ 3) (hx : x ≠ 1)
    (hy : y % 3 = 1) (hx3 : x % 3 = 1) : ∃ X B Y v : ℤ, Good X B Y ∧ SplitAt X B Y 1 v := by
  have hd : 0 < (y + 1).gcd (x - 1) := by
    have hh := Int.gcd_dvd_right (y + 1) (x - 1)
    by_contra! hz
    rw [show (y + 1).gcd (x - 1) = 0 by omega] at hh
    simp at hh
    omega
  obtain ⟨t, B, hcop, ht, hB⟩ := Int.exists_gcd_one hd
  have hcop' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb : B ≠ 0 := by rintro rfl; simp at hB; omega
  have hlin : t * (x - 1) = B * (y + 1) := by linear_combination t * hB - B * ht
  have hquad : t * (y - 1) = 3 * B * (x ^ 2 + x + 1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination (y - 1) * hlin + B * h
  have hb3 : 3 ∣ B := by
    have h3 : 3 ∣ B * (y + 1) := hlin ▸ dvd_mul_of_dvd_right (show 3 ∣ x - 1 by omega) t
    exact (Int.prime_three.dvd_or_dvd h3).resolve_right (by omega)
  have hyodd := odd_of_sq_add_two (x := x) (k := 1) (by simpa using h)
  have hbe : 2 ∣ B := by
    have he : 2 ∣ 3 * B * (x ^ 2 + x + 1) := hquad ▸
      dvd_mul_of_dvd_right (show 2 ∣ y - 1 by omega) t
    have ho : ¬ 2 ∣ x ^ 2 + x + 1 := by
      have := Int.even_mul_succ_self x
      rw [even_iff_two_dvd, mul_add, mul_one, ← pow_two] at this
      omega
    exact (Int.prime_two.dvd_or_dvd ((Int.prime_two.dvd_or_dvd he).resolve_right ho)).resolve_left
      (by decide)
  let X := t ^ 2 - 3 * (x + 1) * B ^ 2
  let Y := t * (X - 3 * B ^ 2) - 3 * B ^ 3
  have hc : IsCoprime X B := by
    convert (hcop'.pow_left (m := 2)).add_mul_right_left (-3 * (x + 1) * B) using 1
    dsimp [X]; ring
  refine ⟨X, B, Y, X - 3 * B ^ 2, ⟨?_, hc, ?_, hbe, hb⟩, by simp [SplitAt, Y]⟩
  · have hq : X ^ 2 + (3 * B ^ 2 - t ^ 2) * X + 9 * B ^ 4 + 3 * t ^ 2 * B ^ 2 +
        6 * t * B ^ 3 = 0 := by
      dsimp [X]
      linear_combination -3 * B ^ 2 * t * hlin - 3 * B ^ 3 * hquad
    dsimp [Y]
    linear_combination (X - 3 * B ^ 2) * hq
  · exact Int.prime_three.coprime_iff_not_dvd.mp (hc.symm.of_isCoprime_of_dvd_left hb3)

private lemma eq_one_of_three {x y : ℤ} (h : y ^ 2 + 2 = 3 * x ^ 3) (hϖ : ϖ ∣ (⟨y, 1⟩ : R)) :
    y = 1 := by
  have hy : y % 3 = 1 := by
    obtain ⟨⟨a, b⟩, he⟩ := hϖ
    have h₁ : y = a - 2 * b := by simpa [ϖ, sub_eq_add_neg] using congrArg Zsqrtd.re he
    have h₂ : 1 = b + a := by simpa [ϖ] using congrArg Zsqrtd.im he
    omega
  have hx3 : x % 3 = 1 := singular_residue (b := 1) (m := y) (by simpa using h)
    ⟨0, 1, by ring⟩ (by decide)
  by_cases hx : x = 1
  · subst x
    have : (y - 1) * (y + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with he | he <;> omega
  obtain ⟨X, B, Y, v, g, hv⟩ := translate h hx hy hx3
  obtain ⟨d, _, ⟨t, ht, _⟩, _, hh⟩ := invariant g
  obtain ⟨s, hs, hn⟩ := (hh _ _ hv).1
  norm_num at hs
  rcases hs with hd | he
  · exact (g.nz (by rw [ht, hd, zero_mul])).elim
  · exact (hn (by rw [he]; simp)).elim

/-- `y² + 2 = 9x³` has no integer solution with `1 + √-2` dividing `y + √-2`. -/
private lemma not_of_nine {x y : ℤ} (h : y ^ 2 + 2 = 9 * x ^ 3) (hϖ : ϖ ∣ (⟨y, 1⟩ : R)) :
    False := by
  have hodd : IsCoprime (y ^ 2 + 2 * 1 ^ 2) 2 := by
    have hy := odd_of_sq_add_two (x := x) (y := y) (k := 2) (by linarith)
    obtain ⟨m, hm⟩ : ∃ m, y = 2 * m + 1 := ⟨y / 2, by omega⟩
    exact ⟨1, -(2 * m ^ 2 + 2 * m + 1), by rw [hm]; ring⟩
  obtain ⟨w, hw, _⟩ := eq_ϖ_pow_mul_cube (x := x) (k := 2) (by linarith)
    (by simpa using hodd.pow_right (n := 3)) hϖ
  have him := congrArg Zsqrtd.im hw
  rw [im_ϖ_sq_mul_cube] at him
  have h9 := congrArg (Int.cast : ℤ → ZMod 9) him
  push_cast at h9
  have table : ∀ a b : ZMod 9, 2 * a ^ 3 - 3 * a ^ 2 * b - 12 * a * b ^ 2 + 2 * b ^ 3 ≠ 1 := by
    decide
  exact table _ _ h9.symm

/-- The integer solutions of `y² + 2 = 3x³` are `(1, ±1)`. -/
private lemma sq_add_two_eq_three_mul_cube {x y : ℤ} (h : y ^ 2 + 2 = 3 * x ^ 3) :
    x = 1 ∧ (y = 1 ∨ y = -1) := by
  have hy : y = 1 ∨ y = -1 := by
    rcases ϖ_dvd_or (y := y) (c := 1) ⟨x ^ 3, by linarith⟩ with h1 | h1
    · exact Or.inl (eq_one_of_three h h1)
    · exact Or.inr (by linarith [eq_one_of_three (y := -y) (by linarith) h1])
  refine ⟨?_, hy⟩
  have hx : x ^ 3 = 1 ^ 3 := by rcases hy with rfl | rfl <;> linarith
  exact Odd.pow_injective (by decide : Odd 3) hx

/-- `y² + 2 = 9x³` has no integer solution. -/
private lemma sq_add_two_ne_nine_mul_cube (x y : ℤ) : y ^ 2 + 2 ≠ 9 * x ^ 3 := by
  intro h
  rcases ϖ_dvd_or (y := y) (c := 1) ⟨3 * x ^ 3, by linarith⟩ with h1 | h1
  · exact not_of_nine h h1
  · exact not_of_nine (y := -y) (by linarith) h1

end MordellCurvesTwoEighteenOneSixtyTwo

open MordellCurvesTwoEighteenOneSixtyTwo

/-- **Integer points on three Mordell curves.** The integer solutions of $y^2 = x^3 - 2$ are
exactly $(x, y) = (3, 5)$ and $(3, -5)$, the integer solutions of $y^2 = x^3 - 18$ are exactly
$(x, y) = (3, 3)$ and $(3, -3)$, and $y^2 = x^3 - 162$ has no integer solutions.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Lemma 7 (quoted from the LMFDB). -/
public theorem mordell_curves_two_eighteen_one_six_two_integer_points :
    (∀ x y : ℤ, y ^ 2 = x ^ 3 - 2 ↔ x = 3 ∧ (y = 5 ∨ y = -5)) ∧
      (∀ x y : ℤ, y ^ 2 = x ^ 3 - 18 ↔ x = 3 ∧ (y = 3 ∨ y = -3)) ∧
      ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 - 162 := by
  refine ⟨mordell_sub_two_iff, fun x y => ⟨fun h => ?_, ?_⟩, fun x y h => ?_⟩
  · by_cases hy : (3 : ℤ) ∣ y
    · obtain ⟨y₁, rfl⟩ := hy
      obtain ⟨x₁, rfl⟩ : (3 : ℤ) ∣ x :=
        Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨3 * y₁ ^ 2 + 6, by linarith⟩
      obtain ⟨rfl, rfl | rfl⟩ := sq_add_two_eq_three_mul_cube (x := x₁) (y := y₁) (by linarith)
      · exact ⟨by norm_num, Or.inl (by norm_num)⟩
      · exact ⟨by norm_num, Or.inr (by norm_num)⟩
    · exact (no_small_imaginary_part (c := 3) (y := y) (by linarith)
        (isCoprime_six (t := 0) (by linarith) hy) (.inl rfl)).elim
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
  · by_cases hy : (3 : ℤ) ∣ y
    · obtain ⟨y₁, rfl⟩ := hy
      obtain ⟨x₁, rfl⟩ : (3 : ℤ) ∣ x :=
        Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨3 * y₁ ^ 2 + 54, by linarith⟩
      obtain ⟨y₂, rfl⟩ : (3 : ℤ) ∣ y₁ :=
        Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨x₁ ^ 3 - 6, by linarith⟩
      obtain ⟨x₂, rfl⟩ : (3 : ℤ) ∣ x₁ :=
        Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨y₂ ^ 2 + 2, by linarith⟩
      exact sq_add_two_ne_nine_mul_cube x₂ y₂ (by linarith)
    · exact no_small_imaginary_part (c := 9) (y := y) (by linarith)
        (isCoprime_six (t := 1) (by linarith) hy) (.inr rfl)

end MetaMathlibExt
