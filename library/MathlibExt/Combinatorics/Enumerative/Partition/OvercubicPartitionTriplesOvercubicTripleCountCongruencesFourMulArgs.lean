/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriples
public import MathlibExt.Combinatorics.Enumerative.Partition.GaussThetaEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.NumberTheory.SquareModEight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Congruences for overcubic partition triples

Statements from S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar,
*Divisibility Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80.

We prove the congruences at multiples of four in Theorem 5, eqs. (18)-(24).
Gauss's theta identity reduces the generating function modulo sixteen to square-series
products. Congruence obstructions to `x² + 2y²` give the first three progressions.
Two- and three-dissections modulo two reduce the remaining progressions to coefficients
of the cube of the triangular-number series, including a recurrence with multiplier 81.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **Signed square series.** The power series $\sum_{m\ge1}(-1)^m q^{m^2}$ with integer
coefficients. -/
noncomputable def squareSeries : ℤ⟦X⟧ :=
  positiveUnilateralSeries (fun m => m ^ 2) (fun m => (-1 : ℤ) ^ m)

/-- **Inverse of the overcubic triple series.** With $S=\sum_{m\ge1}(-1)^mq^{m^2}$, the product
$(1+2S(q))^3(1+2S(q^2))^3$ times the generating series of overcubic partition triples is $1$. -/
lemma theta_denominator :
    ((1 + 2 * squareSeries) ^ 3 *
      (1 + 2 * expand 2 two_ne_zero squareSeries) ^ 3) * overcubicTripleSeries = 1 := by
  have h₁ : 𝔣 1 ^ 2 = 𝔣 2 * (1 + 2 * squareSeries) := by
    rw [qEulerProduct_square_theta_identity.1, qEulerProduct_square_theta_identity.2]
    rfl
  have h₂ := congrArg (expand 2 two_ne_zero) h₁
  simp only [map_pow, map_mul, map_add, map_one, map_ofNat,
    expand_qEulerProduct 2 1 two_ne_zero one_ne_zero,
    expand_qEulerProduct 2 2 two_ne_zero two_ne_zero, Nat.reduceMul] at h₂
  have hg := overcubicTripleCount_generatingFunction
  have hmk : mk overcubicTripleCount = overcubicTripleSeries := by
    ext n
    simp [overcubicTripleCount]
  rw [hmk] at hg
  have hu : IsUnit (𝔣 4) := by
    rw [isUnit_iff_constantCoeff, constantCoeff_qEulerProduct (by decide : 1 ≤ 4)]
    exact isUnit_one
  apply (hu.pow 3).mul_left_cancel
  calc
    𝔣 4 ^ 3 * (((1 + 2 * squareSeries) ^ 3 *
        (1 + 2 * expand 2 two_ne_zero squareSeries) ^ 3) * overcubicTripleSeries) =
        (𝔣 4 * (1 + 2 * expand 2 two_ne_zero squareSeries)) ^ 3 *
          (1 + 2 * squareSeries) ^ 3 * overcubicTripleSeries := by ring
    _ = 𝔣 2 ^ 6 * (1 + 2 * squareSeries) ^ 3 * overcubicTripleSeries := by
      rw [← h₂]
      ring
    _ = (𝔣 2 * (1 + 2 * squareSeries)) ^ 3 * 𝔣 2 ^ 3 * overcubicTripleSeries := by ring
    _ = 𝔣 1 ^ 6 * 𝔣 2 ^ 3 * overcubicTripleSeries := by
      rw [← h₁]
      ring
    _ = 𝔣 4 ^ 3 * 1 := by simpa using hg

/-- **Support of the signed square series.** A nonzero coefficient of $q^n$ in
`squareSeries` occurs only when $n=m^2$ for some $m>0$. -/
lemma square_support (n : ℕ) (h : coeff n squareSeries ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 = n := by
  simp only [squareSeries, positiveUnilateralSeries, coeff_mk] at h
  obtain ⟨m, hm, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨m, (Finset.mem_Icc.mp hm).1, ?_⟩
  by_contra hn
  simp [hn] at he

/-- **Support of an expanded signed square series.** A nonzero coefficient of $q^n$ in
`squareSeries` with $q$ replaced by $q^k$, $k\ne0$, occurs only when $n=km^2$ for some $m>0$. -/
lemma expanded_square_support (k n : ℕ) (hk : k ≠ 0)
    (h : coeff n (expand k hk squareSeries) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ k * m ^ 2 = n := by
  have hd : k ∣ n := by
    by_contra hn
    exact h (coeff_expand_of_not_dvd k hk squareSeries hn)
  obtain ⟨j, rfl⟩ := hd
  rw [coeff_expand_mul] at h
  obtain ⟨m, hm, he⟩ := square_support j h
  exact ⟨m, hm, congrArg (k * ·) he⟩

private lemma norm_product_zero (n : ℕ)
    (h : ∀ x y : ℕ, x ^ 2 + 2 * y ^ 2 ≠ n) :
    coeff n (squareSeries * expand 2 two_ne_zero squareSeries) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases hx : coeff p.1 squareSeries = 0
  · simp [hx]
  by_cases hy : coeff p.2 (expand 2 two_ne_zero squareSeries) = 0
  · simp [hy]
  obtain ⟨x, _, he⟩ := square_support p.1 hx
  obtain ⟨y, _, hf⟩ := expanded_square_support 2 p.2 two_ne_zero hy
  exact False.elim (h x y (by rw [he, hf]; exact Finset.mem_antidiagonal.mp hp))

private lemma norm_div_four (x y r : ℕ) (h : x ^ 2 + 2 * y ^ 2 = 4 * r) :
    ∃ a b : ℕ, a ^ 2 + 2 * b ^ 2 = r := by
  have hx : Even x := by
    have he : Even (x * x) := Nat.even_iff.mpr (by rw [← sq]; omega)
    exact (Nat.even_mul.mp he).elim id id
  obtain ⟨a, rfl⟩ := hx
  have hh : 2 * a ^ 2 + y ^ 2 = 2 * r := by nlinarith [h]
  have hy : Even y := by
    have he : Even (y * y) := Nat.even_iff.mpr (by rw [← sq]; omega)
    exact (Nat.even_mul.mp he).elim id id
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a, b, by nlinarith [h]⟩

/-- **No representation by $x^2+2y^2$ in two classes modulo eight.** If $n\equiv5$ or
$n\equiv7\pmod8$, then $n\ne x^2+2y^2$ for all natural numbers $x$ and $y$. -/
lemma no_norm_five_seven (n : ℕ) (hn : n % 8 = 5 ∨ n % 8 = 7) :
    ∀ x y : ℕ, x ^ 2 + 2 * y ^ 2 ≠ n := by
  intro x y h
  have hx := Nat.sq_mod_eight x
  have hy := Nat.sq_mod_eight y
  have hm := congrArg (· % 8) h
  rw [Nat.add_mod, Nat.mul_mod] at hm
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> omega

private lemma no_norm_fourteen (n : ℕ) :
    ∀ x y : ℕ, x ^ 2 + 2 * y ^ 2 ≠ 16 * n + 14 := by
  have key : ∀ a b : ZMod 16, a ^ 2 + 2 * b ^ 2 ≠ 14 := by decide
  intro x y h
  apply key x y
  have he := congrArg (fun m : ℕ => (m : ZMod 16)) h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (16 : ZMod 16) = 0 from rfl, zero_mul, zero_add] using he

private lemma sixteen_zero : (16 : (ZMod 16)⟦X⟧) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (C (R := ZMod 16)) (by decide : (16 : ZMod 16) = 0)

private lemma inverse_cube_mod_sixteen (a : (ZMod 16)⟦X⟧) :
    (1 + 2 * a) ^ 3 * (1 + 10 * a + 8 * a ^ 2) = 1 := by
  linear_combination (a + 5 * a ^ 2 + 11 * a ^ 3 + 11 * a ^ 4 + 4 * a ^ 5) * sixteen_zero

private lemma reduced_series_mod_sixteen :
    map (Int.castRingHom (ZMod 16)) overcubicTripleSeries =
      let a := map (Int.castRingHom (ZMod 16)) squareSeries
      let b := map (Int.castRingHom (ZMod 16)) (expand 2 two_ne_zero squareSeries)
      1 + 10 * (a + b) + 8 * (a ^ 2 + b ^ 2) + 4 * a * b := by
  let a := map (Int.castRingHom (ZMod 16)) squareSeries
  let b := map (Int.castRingHom (ZMod 16)) (expand 2 two_ne_zero squareSeries)
  have hd := congrArg (map (Int.castRingHom (ZMod 16))) theta_denominator
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat] at hd
  change ((1 + 2 * a) ^ 3 * (1 + 2 * b) ^ 3) *
    map (Int.castRingHom (ZMod 16)) overcubicTripleSeries = 1 at hd
  have hi : ((1 + 10 * a + 8 * a ^ 2) * (1 + 10 * b + 8 * b ^ 2)) *
      ((1 + 2 * a) ^ 3 * (1 + 2 * b) ^ 3) = 1 := by
    calc
      _ = ((1 + 2 * a) ^ 3 * (1 + 10 * a + 8 * a ^ 2)) *
        ((1 + 2 * b) ^ 3 * (1 + 10 * b + 8 * b ^ 2)) := by ring
      _ = 1 := by rw [inverse_cube_mod_sixteen, inverse_cube_mod_sixteen, one_mul]
  calc
    _ = ((1 + 10 * a + 8 * a ^ 2) * (1 + 10 * b + 8 * b ^ 2)) *
        (((1 + 2 * a) ^ 3 * (1 + 2 * b) ^ 3) *
          map (Int.castRingHom (ZMod 16)) overcubicTripleSeries) := by
      rw [← mul_assoc, hi, one_mul]
    _ = (1 + 10 * a + 8 * a ^ 2) * (1 + 10 * b + 8 * b ^ 2) := by rw [hd, mul_one]
    _ = 1 + 10 * (a + b) + 8 * (a ^ 2 + b ^ 2) + 4 * a * b := by
      linear_combination (6 * a * b + 5 * a * b ^ 2 + 5 * a ^ 2 * b +
        4 * a ^ 2 * b ^ 2) * sixteen_zero

/-- **Even coefficients of a square.** For an integer power series $F$, if the coefficient of
$q^n$ in $F(q^2)$ vanishes, then the coefficient of $q^n$ in $F^2$ is even. -/
lemma square_coefficient_even (F : ℤ⟦X⟧) (n : ℕ)
    (h : coeff n (expand 2 two_ne_zero F) = 0) :
    ∃ u : ℤ, coeff n (F ^ 2) = 2 * u := by
  let f := map (Int.castRingHom (ZMod 2)) F
  have hs : f ^ 2 = expand 2 two_ne_zero f := by
    simpa using (FiniteField.PowerSeries.expand_card f).symm
  change (2 : ℤ) ∣ coeff n (F ^ 2)
  apply Int.modEq_zero_iff_dvd.mp
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  have he := congrArg (coeff n) hs
  simpa [f, ← map_pow, ← map_expand, h, Int.coe_castRingHom] using he

private noncomputable def squareSeriesTwo : (ZMod 2)⟦X⟧ :=
  map (Int.castRingHom (ZMod 2)) squareSeries

private noncomputable def triangularSeriesTwo : (ZMod 2)⟦X⟧ :=
  map (Int.castRingHom (ZMod 2)) jacobiCubeSeries

private lemma triangular_coefficient (r : ℕ) :
    coeff ((r + 1).choose 2) triangularSeriesTwo = 1 := by
  simp only [triangularSeriesTwo, coeff_map, coeff_jacobiCubeSeries_triangle,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one, Int.cast_neg]
  simp only [show (-1 : ZMod 2) = 1 from rfl, show (2 : ZMod 2) = 0 from rfl,
    one_pow, zero_mul, zero_add, mul_one]

private lemma triangular_zero (n : ℕ) (h : ∀ r : ℕ, (r + 1).choose 2 ≠ n) :
    coeff n triangularSeriesTwo = 0 := by
  simp only [triangularSeriesTwo, coeff_map, coeff_jacobiCubeSeries_eq_zero h, map_zero]

private lemma square_coefficient (r : ℕ) (hr : 0 < r) :
    coeff (r ^ 2) squareSeriesTwo = 1 := by
  simp only [squareSeriesTwo, coeff_map, squareSeries, positiveUnilateralSeries, coeff_mk]
  have he : (∑ m ∈ Finset.Icc 1 (r ^ 2),
      if m ^ 2 = r ^ 2 then (-1 : ℤ) ^ m else 0) = (-1 : ℤ) ^ r := by
    convert Finset.sum_eq_single r ?_ ?_ using 1
    · simp
    · intro m _ hm
      have hn : m ^ 2 ≠ r ^ 2 := fun he => hm (Nat.mul_self_inj.mp (by simpa [sq] using he))
      simp [hn]
    · intro hn
      have hle : r ≤ r ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) r
      exact False.elim (hn (Finset.mem_Icc.mpr ⟨hr, hle⟩))
  rw [he]
  simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_neg, Int.cast_one]
  simp only [show (-1 : ZMod 2) = 1 from rfl, one_pow]

private lemma square_two_support (n : ℕ) (h : coeff n squareSeriesTwo ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ r ^ 2 = n := by
  apply square_support
  intro he
  exact h (by simp only [squareSeriesTwo, coeff_map, he, map_zero])

private lemma square_two_zero (n : ℕ) (h : ∀ r : ℕ, 0 < r → r ^ 2 ≠ n) :
    coeff n squareSeriesTwo = 0 := by
  by_contra he
  obtain ⟨r, hr, hh⟩ := square_two_support n he
  exact h r hr hh

private lemma triangular_three_one (r : ℕ) :
    (3 * r + 2).choose 2 = 9 * (r + 1).choose 2 + 1 := by
  have h₁ := two_mul_choose_two_succ (3 * r + 1)
  have h₂ := two_mul_choose_two_succ r
  nlinarith

private lemma square_two_dissection :
    squareSeriesTwo = expand 4 (by decide) squareSeriesTwo +
      X * expand 8 (by decide) triangularSeriesTwo := by
  ext n
  cases n with
  | zero =>
      simp only [coeff_zero_eq_constantCoeff, map_add, map_mul,
        constantCoeff_expand, constantCoeff_X, zero_mul, add_zero]
  | succ n =>
      rw [map_add, coeff_succ_X_mul]
      by_cases hs : ∃ r : ℕ, 0 < r ∧ r ^ 2 = n + 1
      · obtain ⟨r, hr, he⟩ := hs
        rw [← he, square_coefficient r hr]
        rcases Nat.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · have hn : ¬ 8 ∣ n := by
            have hh : (s + s) ^ 2 = 4 * s ^ 2 := by ring
            omega
          have hp : 0 < s := by omega
          rw [show (s + s) ^ 2 = 4 * s ^ 2 by ring, coeff_expand_mul,
            square_coefficient s hp, coeff_expand_of_not_dvd 8 (by decide) _ hn, add_zero]
        · have ht := two_mul_choose_two_succ s
          have hn : n = 8 * (s + 1).choose 2 := by nlinarith [he]
          have hd : ¬ 4 ∣ (2 * s + 1) ^ 2 := by
            have hpow : (2 * s + 1) ^ 2 = 8 * (s + 1).choose 2 + 1 := by nlinarith [ht]
            omega
          rw [coeff_expand_of_not_dvd 4 (by decide) _ hd, hn, coeff_expand_mul,
            triangular_coefficient, zero_add]
      · have hz : coeff (n + 1) squareSeriesTwo = 0 :=
          square_two_zero _ fun r hr he => hs ⟨r, hr, he⟩
        rw [hz]
        have h₄ : coeff (n + 1) (expand 4 (by decide) squareSeriesTwo) = 0 := by
          by_cases hd : 4 ∣ n + 1
          · obtain ⟨j, hj⟩ := hd
            rw [hj, coeff_expand_mul]
            apply square_two_zero
            intro r hr he
            exact hs ⟨2 * r, by omega, by nlinarith [hj, he]⟩
          · exact coeff_expand_of_not_dvd 4 (by decide) _ hd
        have h₈ : coeff n (expand 8 (by decide) triangularSeriesTwo) = 0 := by
          by_cases hd : 8 ∣ n
          · obtain ⟨j, hj⟩ := hd
            rw [hj, coeff_expand_mul]
            apply triangular_zero
            intro r he
            have ht := two_mul_choose_two_succ r
            exact hs ⟨2 * r + 1, by omega, by nlinarith [hj, he]⟩
          · exact coeff_expand_of_not_dvd 8 (by decide) _ hd
        rw [h₄, h₈, add_zero]

private lemma triangular_three_zero (r : ℕ) :
    (3 * r + 1).choose 2 = 3 * pentagonal (-(r : ℤ)) := by
  have ht := congrArg (fun m : ℕ => (m : ℤ)) (two_mul_choose_two_succ (3 * r))
  have hp := two_mul_natCast_pentagonal_neg (r : ℤ)
  push_cast at ht
  exact_mod_cast (by nlinarith [ht, hp] :
    (((3 * r + 1).choose 2 : ℕ) : ℤ) = 3 * (pentagonal (-(r : ℤ)) : ℤ))

private lemma triangular_three_two (r : ℕ) :
    (3 * r + 3).choose 2 = 3 * pentagonal ((r : ℤ) + 1) := by
  have ht := congrArg (fun m : ℕ => (m : ℤ)) (two_mul_choose_two_succ (3 * r + 2))
  have hp := two_mul_natCast_pentagonal ((r : ℤ) + 1)
  push_cast at ht
  exact_mod_cast (by nlinarith [ht, hp] :
    (((3 * r + 3).choose 2 : ℕ) : ℤ) = 3 * (pentagonal ((r : ℤ) + 1) : ℤ))

private lemma three_pentagonal_triangular (z : ℤ) :
    ∃ r : ℕ, (r + 1).choose 2 = 3 * pentagonal z := by
  by_cases hz : 0 < z
  · let r := (3 * z - 1).toNat
    have hr : (r : ℤ) = 3 * z - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨r, ?_⟩
    have ht := congrArg (fun m : ℕ => (m : ℤ)) (two_mul_choose_two_succ r)
    have hp := two_mul_natCast_pentagonal z
    push_cast at ht
    rw [hr] at ht
    exact_mod_cast (by nlinarith [ht, hp] :
      (((r + 1).choose 2 : ℕ) : ℤ) = 3 * (pentagonal z : ℤ))
  · let r := (-3 * z).toNat
    have hr : (r : ℤ) = -3 * z := Int.toNat_of_nonneg (by omega)
    refine ⟨r, ?_⟩
    have ht := congrArg (fun m : ℕ => (m : ℤ)) (two_mul_choose_two_succ r)
    have hp := two_mul_natCast_pentagonal z
    push_cast at ht
    rw [hr] at ht
    exact_mod_cast (by nlinarith [ht, hp] :
      (((r + 1).choose 2 : ℕ) : ℤ) = 3 * (pentagonal z : ℤ))


private lemma euler_pentagonal_coefficient (z : ℤ) :
    coeff (pentagonal z) (map (Int.castRingHom (ZMod 2)) (𝔣 1)) = 1 := by
  simp only [coeff_map, Int.coe_castRingHom, qEulerProduct_one,
    coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  simp only [show (-1 : ZMod 2) = 1 from rfl, one_pow]

private lemma triangular_three_dissection :
    triangularSeriesTwo = map (Int.castRingHom (ZMod 2)) (𝔣 3) +
      X * expand 9 (by decide) triangularSeriesTwo := by
  have h₃ : map (Int.castRingHom (ZMod 2)) (𝔣 3) =
      expand 3 (by decide) (map (Int.castRingHom (ZMod 2)) (𝔣 1)) := by
    simpa only [← map_expand, Nat.mul_one] using
      congrArg (map (Int.castRingHom (ZMod 2)))
        (expand_qEulerProduct 3 1 (by decide) one_ne_zero).symm
  rw [h₃]
  ext n
  cases n with
  | zero =>
      have ht : coeff 0 triangularSeriesTwo = 1 := by simpa using triangular_coefficient 0
      rw [ht, map_add, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
        zero_mul, add_zero, constantCoeff_expand]
      change 1 = (Int.castRingHom (ZMod 2)) (constantCoeff (𝔣 1))
      rw [constantCoeff_qEulerProduct (le_refl 1), map_one]
  | succ n =>
      rw [map_add, coeff_succ_X_mul]
      by_cases ht : ∃ r : ℕ, (r + 1).choose 2 = n + 1
      · obtain ⟨r, he⟩ := ht
        rw [← he, triangular_coefficient]
        have hr : r = 3 * (r / 3) ∨ r = 3 * (r / 3) + 1 ∨ r = 3 * (r / 3) + 2 := by omega
        rcases hr with hr | hr | hr
        · have hh : (r + 1).choose 2 = 3 * pentagonal (-((r / 3 : ℕ) : ℤ)) := by
            conv_lhs => rw [hr]
            exact triangular_three_zero _
          have hd : ¬ 9 ∣ n := by omega
          rw [hh, coeff_expand_mul, euler_pentagonal_coefficient,
            coeff_expand_of_not_dvd 9 (by decide) _ hd, add_zero]
        · have hh : (r + 1).choose 2 = 9 * (r / 3 + 1).choose 2 + 1 := by
            conv_lhs => rw [hr]
            simpa only [Nat.add_assoc] using triangular_three_one (r / 3)
          have hd : ¬ 3 ∣ (r + 1).choose 2 := by omega
          have hn : n = 9 * (r / 3 + 1).choose 2 := by omega
          rw [coeff_expand_of_not_dvd 3 (by decide) _ hd, hn, coeff_expand_mul,
            triangular_coefficient, zero_add]
        · have hh : (r + 1).choose 2 = 3 * pentagonal ((r / 3 : ℕ) + 1 : ℤ) := by
            conv_lhs => rw [hr]
            simpa only [Nat.add_assoc] using triangular_three_two (r / 3)
          have hd : ¬ 9 ∣ n := by omega
          rw [hh, coeff_expand_mul, euler_pentagonal_coefficient,
            coeff_expand_of_not_dvd 9 (by decide) _ hd, add_zero]
      · rw [triangular_zero _ (fun r hr => ht ⟨r, hr⟩)]
        have hleft : coeff (n + 1)
            (expand 3 (by decide) (map (Int.castRingHom (ZMod 2)) (𝔣 1))) = 0 := by
          by_cases hd : 3 ∣ n + 1
          · obtain ⟨j, hj⟩ := hd
            rw [hj, coeff_expand_mul, coeff_map, qEulerProduct_one]
            have hp : j ∉ Set.range pentagonal := by
              rintro ⟨z, rfl⟩
              obtain ⟨r, hr⟩ := three_pentagonal_triangular z
              exact ht ⟨r, hr.trans hj.symm⟩
            rw [coeff_pentagonalSeries_eq_zero ℤ hp, map_zero]
          · exact coeff_expand_of_not_dvd 3 (by decide) _ hd
        have hright : coeff n (expand 9 (by decide) triangularSeriesTwo) = 0 := by
          by_cases hd : 9 ∣ n
          · obtain ⟨j, hj⟩ := hd
            rw [hj, coeff_expand_mul]
            apply triangular_zero
            intro r hr
            refine ht ⟨3 * r + 1, ?_⟩
            simpa only [Nat.add_assoc, hr, ← hj] using triangular_three_one r
          · exact coeff_expand_of_not_dvd 9 (by decide) _ hd
        rw [hleft, hright, add_zero]

private lemma shifted_expand_zero (F : (ZMod 2)⟦X⟧) (p r n : ℕ) (hp : p ≠ 0)
    (h : n < r ∨ ¬ p ∣ n - r) : coeff n (X ^ r * expand p hp F) = 0 := by
  rw [coeff_X_pow_mul']
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr]
    exact coeff_expand_of_not_dvd p hp F (h.resolve_left (by omega))
  · rw [ite_eq_right hr]

private lemma shifted_expand_coefficient (F : (ZMod 2)⟦X⟧) (p r n : ℕ) (hp : p ≠ 0) :
    coeff (p * n + r) (X ^ r * expand p hp F) = coeff n F := by
  rw [coeff_X_pow_mul, coeff_expand_mul]

/-- **Squaring modulo two.** For a power series $F$ over $\mathbb Z/2$, $F^2=F(q^2)$. -/
lemma square_frobenius (F : (ZMod 2)⟦X⟧) : F ^ 2 = expand 2 two_ne_zero F := by
  simpa using (FiniteField.PowerSeries.expand_card F).symm

private lemma norm_two_dissection :
    squareSeriesTwo * expand 2 two_ne_zero squareSeriesTwo =
      expand 4 (by decide) (squareSeriesTwo * expand 2 two_ne_zero squareSeriesTwo) +
      X * expand 8 (by decide) (triangularSeriesTwo * squareSeriesTwo) +
      X ^ 2 * expand 4 (by decide)
        (squareSeriesTwo * expand 4 (by decide) triangularSeriesTwo) +
      X ^ 3 * expand 8 (by decide)
        (triangularSeriesTwo * expand 2 two_ne_zero triangularSeriesTwo) := by
  have h₂ := congrArg (expand 2 two_ne_zero) square_two_dissection
  simp only [map_add, map_mul, expand_X, ← expand_mul, Nat.reduceMul] at h₂
  calc
    _ = (expand 4 (by decide) squareSeriesTwo +
        X * expand 8 (by decide) triangularSeriesTwo) *
        (expand 8 (by decide) squareSeriesTwo +
          X ^ 2 * expand 16 (by decide) triangularSeriesTwo) := by
      exact congrArg₂ (fun a b : (ZMod 2)⟦X⟧ => a * b) square_two_dissection h₂
    _ = _ := by
      simp only [map_mul, ← expand_mul, Nat.reduceMul]
      ring

private lemma norm_coefficient (n : ℕ) :
    coeff (64 * n + 24) (squareSeriesTwo * expand 2 two_ne_zero squareSeriesTwo) =
      coeff n (triangularSeriesTwo ^ 3) := by
  have h₁ : coeff (64 * n + 24)
      (squareSeriesTwo * expand 2 two_ne_zero squareSeriesTwo) =
      coeff (16 * n + 6) (squareSeriesTwo * expand 2 two_ne_zero squareSeriesTwo) := by
    have ha : coeff (64 * n + 24)
        (X * expand 8 (by decide) (triangularSeriesTwo * squareSeriesTwo)) = 0 := by
      simpa only [pow_one] using shifted_expand_zero
        (triangularSeriesTwo * squareSeriesTwo) 8 1 (64 * n + 24) (by decide)
        (Or.inr (by omega))
    have hb := shifted_expand_zero
      (squareSeriesTwo * expand 4 (by decide) triangularSeriesTwo) 4 2 (64 * n + 24)
      (by decide) (Or.inr (by omega))
    have hc := shifted_expand_zero
      (triangularSeriesTwo * expand 2 two_ne_zero triangularSeriesTwo) 8 3 (64 * n + 24)
      (by decide) (Or.inr (by omega))
    conv_lhs => rw [norm_two_dissection]
    rw [map_add, map_add, map_add, ha, hb, hc, add_zero, add_zero, add_zero,
      show 64 * n + 24 = 4 * (16 * n + 6) by ring, coeff_expand_mul]
  have h₂ : coeff (16 * n + 6)
      (squareSeriesTwo * expand 2 two_ne_zero squareSeriesTwo) =
      coeff (4 * n + 1) (squareSeriesTwo * expand 4 (by decide) triangularSeriesTwo) := by
    have ha : coeff (16 * n + 6)
        (X * expand 8 (by decide) (triangularSeriesTwo * squareSeriesTwo)) = 0 := by
      simpa only [pow_one] using shifted_expand_zero
        (triangularSeriesTwo * squareSeriesTwo) 8 1 (16 * n + 6) (by decide)
        (Or.inr (by omega))
    have hc := shifted_expand_zero
      (triangularSeriesTwo * expand 2 two_ne_zero triangularSeriesTwo) 8 3 (16 * n + 6)
      (by decide) (Or.inr (by omega))
    conv_lhs => rw [norm_two_dissection]
    rw [map_add, map_add, map_add,
      coeff_expand_of_not_dvd 4 (by decide) _ (by omega), ha, hc,
      zero_add, zero_add, add_zero]
    simpa only [show 4 * (4 * n + 1) + 2 = 16 * n + 6 by ring] using
      shifted_expand_coefficient
        (squareSeriesTwo * expand 4 (by decide) triangularSeriesTwo) 4 2 (4 * n + 1) (by decide)
  have h₃ : squareSeriesTwo * expand 4 (by decide) triangularSeriesTwo =
      expand 4 (by decide) (squareSeriesTwo * triangularSeriesTwo) +
        X * expand 4 (by decide) (expand 2 two_ne_zero triangularSeriesTwo *
          triangularSeriesTwo) := by
    calc
      _ = (expand 4 (by decide) squareSeriesTwo +
          X * expand 8 (by decide) triangularSeriesTwo) *
          expand 4 (by decide) triangularSeriesTwo :=
        congrArg (· * expand 4 (by decide) triangularSeriesTwo) square_two_dissection
      _ = _ := by
        simp only [map_mul, ← expand_mul, Nat.reduceMul]
        ring
  have hp : expand 2 two_ne_zero triangularSeriesTwo * triangularSeriesTwo =
      triangularSeriesTwo ^ 3 := by
    rw [← square_frobenius]
    ring
  rw [h₁, h₂, h₃, map_add, coeff_expand_of_not_dvd 4 (by decide) _ (by omega),
    zero_add, hp]
  simpa only [pow_one] using
    shifted_expand_coefficient (triangularSeriesTwo ^ 3) 4 1 n (by decide)

private lemma reduced_euler_expand (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    expand a ha (map (Int.castRingHom (ZMod 2)) (𝔣 b)) =
      map (Int.castRingHom (ZMod 2)) (𝔣 (a * b)) := by
  rw [← PowerSeries.map_expand, expand_qEulerProduct a b ha hb]

private lemma triangular_three_two_zero (n : ℕ) :
    coeff (3 * n + 2) triangularSeriesTwo = 0 := by
  conv_lhs => rw [triangular_three_dissection]
  rw [map_add, ← reduced_euler_expand 3 1 (by decide) one_ne_zero,
    coeff_expand_of_not_dvd 3 (by decide) _ (by omega),
    show 3 * n + 2 = (3 * n + 1) + 1 by omega, coeff_succ_X_mul,
    coeff_expand_of_not_dvd 9 (by decide) _ (by omega), add_zero]

private lemma triangular_nine_one (n : ℕ) :
    coeff (9 * n + 1) triangularSeriesTwo = coeff n triangularSeriesTwo := by
  conv_lhs => rw [triangular_three_dissection]
  rw [map_add, ← reduced_euler_expand 3 1 (by decide) one_ne_zero,
    coeff_expand_of_not_dvd 3 (by decide) _ (by omega), coeff_succ_X_mul,
    coeff_expand_mul, zero_add]

private lemma triangular_cube_dissection :
    triangularSeriesTwo ^ 3 = expand 3 (by decide) triangularSeriesTwo +
      X * expand 3 (by decide)
        (map (Int.castRingHom (ZMod 2)) (𝔣 2) * expand 3 (by decide) triangularSeriesTwo) +
      X ^ 2 * expand 3 (by decide)
        (map (Int.castRingHom (ZMod 2)) (𝔣 1) * expand 6 (by decide) triangularSeriesTwo) +
      X ^ 3 * expand 9 (by decide) (triangularSeriesTwo ^ 3) := by
  have hg : triangularSeriesTwo = (map (Int.castRingHom (ZMod 2)) (𝔣 1)) ^ 3 := by
    rw [← map_pow, qEulerProduct_one, pentagonalSeries_pow_three]
    rfl
  have h₃ : expand 3 (by decide) triangularSeriesTwo =
      (map (Int.castRingHom (ZMod 2)) (𝔣 3)) ^ 3 := by
    rw [hg, map_pow, reduced_euler_expand 3 1 (by decide) one_ne_zero]
  have h₂ := congrArg (expand 2 two_ne_zero) triangular_three_dissection
  simp only [map_add, map_mul, expand_X, ← expand_mul, Nat.reduceMul,
    reduced_euler_expand 2 3 two_ne_zero (by decide)] at h₂
  have h₁₈ : expand 18 (by decide) triangularSeriesTwo =
      (expand 9 (by decide) triangularSeriesTwo) ^ 2 := by
    rw [square_frobenius, ← expand_mul]
  calc
    _ = triangularSeriesTwo * triangularSeriesTwo ^ 2 := by ring
    _ = (map (Int.castRingHom (ZMod 2)) (𝔣 3) +
          X * expand 9 (by decide) triangularSeriesTwo) *
        (map (Int.castRingHom (ZMod 2)) (𝔣 6) +
          X ^ 2 * expand 18 (by decide) triangularSeriesTwo) :=
      congrArg₂ (fun a b : (ZMod 2)⟦X⟧ => a * b)
        triangular_three_dissection ((square_frobenius _).trans h₂)
    _ = _ := by
      simp only [map_mul, map_pow, ← expand_mul, Nat.reduceMul,
        reduced_euler_expand 3 2 (by decide) two_ne_zero,
        reduced_euler_expand 3 1 (by decide) one_ne_zero]
      rw [h₃, h₁₈]
      have h₆ : map (Int.castRingHom (ZMod 2)) (𝔣 6) =
          (map (Int.castRingHom (ZMod 2)) (𝔣 3)) ^ 2 := by
        rw [square_frobenius, reduced_euler_expand 2 3 two_ne_zero (by decide)]
      rw [h₆]
      ring

private lemma cube_nine_zero (n : ℕ) :
    coeff (9 * n) (triangularSeriesTwo ^ 3) = coeff (3 * n) triangularSeriesTwo := by
  have ha : coeff (9 * n) (X * expand 3 (by decide)
      (map (Int.castRingHom (ZMod 2)) (𝔣 2) * expand 3 (by decide) triangularSeriesTwo)) = 0 := by
    simpa only [pow_one] using shifted_expand_zero _ 3 1 (9 * n) (by decide) (by omega)
  have hb := shifted_expand_zero
    (map (Int.castRingHom (ZMod 2)) (𝔣 1) * expand 6 (by decide) triangularSeriesTwo)
    3 2 (9 * n) (by decide) (by omega)
  have hc := shifted_expand_zero (triangularSeriesTwo ^ 3) 9 3 (9 * n) (by decide) (by omega)
  conv_lhs => rw [triangular_cube_dissection]
  rw [map_add, map_add, map_add, ha, hb, hc, add_zero, add_zero, add_zero,
    show 9 * n = 3 * (3 * n) by ring, coeff_expand_mul]

private lemma cube_nine_three (n : ℕ) :
    coeff (9 * n + 3) (triangularSeriesTwo ^ 3) =
      coeff (3 * n + 1) triangularSeriesTwo + coeff n (triangularSeriesTwo ^ 3) := by
  have ha : coeff (9 * n + 3) (X * expand 3 (by decide)
      (map (Int.castRingHom (ZMod 2)) (𝔣 2) * expand 3 (by decide) triangularSeriesTwo)) = 0 := by
    simpa only [pow_one] using shifted_expand_zero _ 3 1 (9 * n + 3) (by decide) (by omega)
  have hb := shifted_expand_zero
    (map (Int.castRingHom (ZMod 2)) (𝔣 1) * expand 6 (by decide) triangularSeriesTwo)
    3 2 (9 * n + 3) (by decide) (by omega)
  conv_lhs => rw [triangular_cube_dissection]
  rw [map_add, map_add, map_add, ha, hb, add_zero, add_zero,
    shifted_expand_coefficient (triangularSeriesTwo ^ 3) 9 3 n (by decide),
    show 9 * n + 3 = 3 * (3 * n + 1) by ring, coeff_expand_mul]

private lemma cube_nine_six (n : ℕ) : coeff (9 * n + 6) (triangularSeriesTwo ^ 3) = 0 := by
  have ha : coeff (9 * n + 6) (X * expand 3 (by decide)
      (map (Int.castRingHom (ZMod 2)) (𝔣 2) * expand 3 (by decide) triangularSeriesTwo)) = 0 := by
    simpa only [pow_one] using shifted_expand_zero _ 3 1 (9 * n + 6) (by decide) (by omega)
  have hb := shifted_expand_zero
    (map (Int.castRingHom (ZMod 2)) (𝔣 1) * expand 6 (by decide) triangularSeriesTwo)
    3 2 (9 * n + 6) (by decide) (by omega)
  have hc := shifted_expand_zero (triangularSeriesTwo ^ 3) 9 3 (9 * n + 6) (by decide) (by omega)
  conv_lhs => rw [triangular_cube_dissection]
  rw [map_add, map_add, map_add, ha, hb, hc, add_zero, add_zero, add_zero,
    show 9 * n + 6 = 3 * (3 * n + 2) by ring, coeff_expand_mul, triangular_three_two_zero]

private lemma cube_eightyOne_three (n : ℕ) :
    coeff (81 * n + 3) (triangularSeriesTwo ^ 3) = 0 := by
  rw [show 81 * n + 3 = 9 * (9 * n) + 3 by ring, cube_nine_three,
    show 3 * (9 * n) + 1 = 9 * (3 * n) + 1 by ring, triangular_nine_one, cube_nine_zero,
    ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

private lemma cube_eightyOne_fiftySeven (n : ℕ) :
    coeff (81 * n + 57) (triangularSeriesTwo ^ 3) = 0 := by
  rw [show 81 * n + 57 = 9 * (9 * n + 6) + 3 by ring, cube_nine_three,
    show 3 * (9 * n + 6) + 1 = 9 * (3 * n + 2) + 1 by ring,
    triangular_nine_one, triangular_three_two_zero, cube_nine_six, add_zero]

private lemma cube_eightyOne_recurrence (n : ℕ) :
    coeff (81 * n + 30) (triangularSeriesTwo ^ 3) = coeff n (triangularSeriesTwo ^ 3) := by
  rw [show 81 * n + 30 = 9 * (9 * n + 3) + 3 by ring, cube_nine_three,
    show 3 * (9 * n + 3) + 1 = 9 * (3 * n + 1) + 1 by ring,
    triangular_nine_one, cube_nine_three, ← add_assoc, ← two_mul,
    show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- **Overcubic triples at non-norms.** If $n$ is not of the form $x^2+2y^2$ with natural
numbers $x$ and $y$, then the number of overcubic partition triples of $n$ is divisible by
$16$. -/
lemma count_zero_of_no_norm (n : ℕ)
    (h : ∀ x y : ℕ, x ^ 2 + 2 * y ^ 2 ≠ n) :
    overcubicTripleCount n ≡ 0 [ZMOD 16] := by
  have hn : n ≠ 0 := fun hn => h 0 0 (by simp [hn])
  have ha : coeff n squareSeries = 0 := by
    by_contra he
    obtain ⟨x, _, hx⟩ := square_support n he
    exact h x 0 (by simpa using hx)
  have hb : coeff n (expand 2 two_ne_zero squareSeries) = 0 := by
    by_contra he
    obtain ⟨y, _, hy⟩ := expanded_square_support 2 n two_ne_zero he
    exact h 0 y (by simpa using hy)
  have hc : coeff n (expand 4 (by decide) squareSeries) = 0 := by
    by_contra he
    obtain ⟨x, _, hx⟩ := expanded_square_support 4 n (by decide) he
    exact h (2 * x) 0 (by nlinarith [hx])
  obtain ⟨u, hu⟩ := square_coefficient_even squareSeries n hb
  have he : coeff n (expand 2 two_ne_zero (expand 2 two_ne_zero squareSeries)) = 0 := by
    simpa only [← expand_mul, Nat.reduceMul] using hc
  obtain ⟨v, hv⟩ := square_coefficient_even (expand 2 two_ne_zero squareSeries) n he
  have hv' : coeff n (expand 2 two_ne_zero (squareSeries ^ 2)) = 2 * v := by
    simpa only [map_pow] using hv
  apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
  have hg := congrArg (coeff n) reduced_series_mod_sixteen
  have hab := norm_product_zero n h
  dsimp only at hg
  simp only [mul_assoc, ← map_pow, ← map_mul] at hg
  simp only [map_add, coeff_ofNat_mul, coeff_one, ite_eq_right hn, coeff_map,
    Int.coe_castRingHom, ha, hb, hab, Int.cast_zero, add_zero, zero_add, mul_zero, hu, hv',
    Int.cast_mul, Int.cast_ofNat] at hg
  have hz : (16 : ZMod 16) = 0 := by decide
  calc
    _ = 8 * (2 * (u : ZMod 16) + 2 * (v : ZMod 16)) := hg
    _ = 0 := by linear_combination ((u : ZMod 16) + (v : ZMod 16)) * hz


private lemma count_mod_eight (n : ℕ) (hn : n ≠ 0)
    (ha : coeff n squareSeries = 0)
    (hb : coeff n (expand 2 two_ne_zero squareSeries) = 0) :
    overcubicTripleCount n ≡
      4 * coeff n (squareSeries * expand 2 two_ne_zero squareSeries) [ZMOD 8] := by
  have h₁₆ : overcubicTripleCount n ≡
      8 * (coeff n (squareSeries ^ 2) +
        coeff n (expand 2 two_ne_zero (squareSeries ^ 2))) +
      4 * coeff n (squareSeries * expand 2 two_ne_zero squareSeries) [ZMOD 16] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    have hg := congrArg (coeff n) reduced_series_mod_sixteen
    dsimp only at hg
    simp only [mul_assoc, ← map_pow, ← map_mul] at hg
    simp only [map_add, coeff_ofNat_mul, coeff_one, ite_eq_right hn, coeff_map,
      Int.coe_castRingHom, ha, hb, Int.cast_zero, add_zero, zero_add, mul_zero] at hg
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, overcubicTripleCount] using hg
  apply (h₁₆.of_dvd (by norm_num : (8 : ℤ) ∣ 16)).trans
  rw [Int.ModEq]
  omega

private lemma count_zero_sixtyFour (n : ℕ) (h : coeff n (triangularSeriesTwo ^ 3) = 0) :
    overcubicTripleCount (64 * n + 24) ≡ 0 [ZMOD 8] := by
  have key : ∀ a : ZMod 16, a ^ 2 ≠ 8 ∧ a ^ 2 ≠ 12 := by decide
  have ha : coeff (64 * n + 24) squareSeries = 0 := by
    by_contra he
    obtain ⟨x, _, hx⟩ := square_support _ he
    apply (key x).1
    have hh := congrArg (fun m : ℕ => (m : ZMod 16)) hx
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (64 : ZMod 16) = 0 from rfl, zero_mul, zero_add,
      show (24 : ZMod 16) = 8 from rfl] using hh
  have hb : coeff (64 * n + 24) (expand 2 two_ne_zero squareSeries) = 0 := by
    by_contra he
    obtain ⟨y, _, hy⟩ := expanded_square_support 2 _ two_ne_zero he
    have hh : y ^ 2 = 32 * n + 12 := by omega
    apply (key y).2
    have hc := congrArg (fun m : ℕ => (m : ZMod 16)) hh
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (32 : ZMod 16) = 0 from rfl, zero_mul, zero_add] using hc
  have he : coeff (64 * n + 24)
      (squareSeries * expand 2 two_ne_zero squareSeries) ≡ 0 [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    have hh := (norm_coefficient n).trans h
    simpa only [squareSeriesTwo, ← map_expand, ← map_mul, coeff_map,
      Int.coe_castRingHom, Int.cast_zero] using hh
  obtain ⟨u, hu⟩ := Int.modEq_zero_iff_dvd.mp he
  have hc := count_mod_eight (64 * n + 24) (by omega) ha hb
  rw [hu] at hc
  apply hc.trans
  rw [Int.ModEq]
  omega

/-- **Congruences for overcubic partition triples at multiples of 4.** Let $\mathrm{bt}(n)$ be the
number of overcubic partition triples of $n$. For all natural numbers $n$ and $\alpha$, both
$\mathrm{bt}(32n+28)$ and $\mathrm{bt}(32n+20)$ are divisible by $16$, and each of
$\mathrm{bt}(64n+56)$, $\mathrm{bt}(576n+408)$, $\mathrm{bt}(5184n+216)$, $\mathrm{bt}(5184n+3672)$
and $\mathrm{bt}(64 \cdot 81^{\alpha+2} n + 216 \cdot 81^{\alpha+1})$ is divisible by $8$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 5,
eqs. (18)-(24) (`integers-2024-A80-thm-5`). -/
public theorem overcubicTripleCount_congruences_four_mul_args (n α : ℕ) :
    overcubicTripleCount (32 * n + 28) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (32 * n + 20) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (64 * n + 56) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (576 * n + 408) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (5184 * n + 216) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (5184 * n + 3672) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (64 * 81 ^ (α + 2) * n + 216 * 81 ^ (α + 1)) ≡ 0 [ZMOD 8]
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply count_zero_of_no_norm
    intro x y h
    obtain ⟨a, b, he⟩ := norm_div_four x y (8 * n + 7) (by
      convert h using 1; ring)
    exact no_norm_five_seven (8 * n + 7) (Or.inr (by omega)) a b he
  · apply count_zero_of_no_norm
    intro x y h
    obtain ⟨a, b, he⟩ := norm_div_four x y (8 * n + 5) (by
      convert h using 1; ring)
    exact no_norm_five_seven (8 * n + 5) (Or.inl (by omega)) a b he
  · have h : overcubicTripleCount (64 * n + 56) ≡ 0 [ZMOD 16] := by
      apply count_zero_of_no_norm
      intro x y h
      obtain ⟨a, b, he⟩ := norm_div_four x y (16 * n + 14) (by
        convert h using 1; ring)
      exact no_norm_fourteen n a b he
    exact h.of_dvd (by norm_num : (8 : ℤ) ∣ 16)
  · have he : 576 * n + 408 = 64 * (9 * n + 6) + 24 := by ring
    rw [he]
    exact count_zero_sixtyFour (9 * n + 6) (cube_nine_six n)
  · have he : 5184 * n + 216 = 64 * (81 * n + 3) + 24 := by ring
    rw [he]
    exact count_zero_sixtyFour (81 * n + 3) (cube_eightyOne_three n)
  · have he : 5184 * n + 3672 = 64 * (81 * n + 57) + 24 := by ring
    rw [he]
    exact count_zero_sixtyFour (81 * n + 57) (cube_eightyOne_fiftySeven n)
  · have hf : ∀ k : ℕ, ∃ m : ℕ,
        81 ^ k * (5184 * n + 216) = 64 * m + 24 ∧
          coeff m (triangularSeriesTwo ^ 3) = 0 := by
      intro k
      induction k with
      | zero =>
          exact ⟨81 * n + 3, by ring, cube_eightyOne_three n⟩
      | succ k ih =>
          obtain ⟨m, hm, hh⟩ := ih
          refine ⟨81 * m + 30, ?_, (cube_eightyOne_recurrence m).trans hh⟩
          calc
            _ = 81 * (81 ^ k * (5184 * n + 216)) := by rw [pow_succ]; ring
            _ = 81 * (64 * m + 24) := by rw [hm]
            _ = 64 * (81 * m + 30) + 24 := by ring
    obtain ⟨m, hm, hh⟩ := hf (α + 1)
    have he : 64 * 81 ^ (α + 2) * n + 216 * 81 ^ (α + 1) =
        81 ^ (α + 1) * (5184 * n + 216) := by
      rw [show α + 2 = (α + 1) + 1 by omega, pow_succ]
      ring
    rw [he, hm]
    exact count_zero_sixtyFour m hh

end

end MetaMathlibExt
