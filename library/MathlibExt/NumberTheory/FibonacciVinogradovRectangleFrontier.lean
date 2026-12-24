/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# The exact rectangular minimum of the Fibonacci congruence lattice
-/

namespace FibonacciLattice
open Nat
private abbrev f (i : ℕ) : ℤ :=
  Nat.fib i

private def a (s i : ℕ) : ℤ :=
  (-1 : ℤ) ^ i * f (s - i)

private def b (i : ℕ) : ℤ :=
  f (i + 1)

private def congruent (s : ℕ) (x y : ℤ) : Prop :=
  f (s + 1) ∣ x - f s * y

private def pair (p q r t x y : ℤ) : Prop :=
  ∃ u v : ℤ, x = u * p + v * r ∧ y = u * q + v * t

private lemma advance (p q r t x y : ℤ) :
    pair p q r t x y ↔ pair r t (p + r) (q + t) x y := by
  constructor
  · rintro ⟨u, v, h, k⟩; exact ⟨v - u, u, by rw [h]; ring, by rw [k]; ring⟩
  · rintro ⟨u, v, h, k⟩; exact ⟨v, u + v, by rw [h]; ring, by rw [k]; ring⟩

private lemma bases (s i : ℕ) (l : i + 1 ≤ s) (x y : ℤ) :
    congruent s x y ↔ pair (a s i) (b i) (a s (i + 1)) (b (i + 1)) x y := by
  induction i with
  |
    zero =>
    have e : f (s + 1) = f (s - 1) + f s := by
      exact_mod_cast Nat.fib_add_one (by omega : s ≠ 0)
    change (_ ∣ _) ↔ ∃ u v : ℤ, x = u * a s 0 + v * a s 1 ∧ y = u * b 0 + v * b 1
    simp only [a, b, pow_zero, pow_one, tsub_zero, one_mul, neg_one_mul, Nat.zero_add,
      show f 1 = 1 by decide, show f (1 + 1) = 1 by decide, mul_one]
    constructor
    · rintro ⟨k, h⟩; exact ⟨y + k, -k, by linear_combination h + k * e, by ring⟩
    · rintro ⟨u, v, rfl, rfl⟩; exact ⟨-v, by rw [e]; ring⟩
  | succ i ih =>
    rw [ih (by omega), advance]
    have hrec : f (s - i) = f (s - (i + 2)) + f (s - (i + 1)) := by
      rw [show s - i = (s - (i + 2)) + 2 by
      omega]
      change (Nat.fib (s - (i + 2) + 2) : ℤ) = _
      rw [Nat.fib_add_two, Nat.cast_add, show s - (i + 2) + 1 = s - (i + 1) by omega]
    have ax : a s i + a s (i + 1) = a s (i + 2) := by
      dsimp only [a]
      rw [hrec, pow_succ, pow_succ (-1 : ℤ) (i + 1), pow_succ]; ring
    have byy : b i + b (i + 1) = b (i + 2) := by
      dsimp only [b, f]
      exact_mod_cast (Nat.fib_add_two (n := i + 1)).symm
    rw [ax, byy]

private lemma bound {u v A B C D y : ℤ} (ac : 0 < A) (bc : 0 ≤ B) (cc : 0 < C)
    (dc : 0 < D) (pos : 0 < y) (lt : y < D) (hy : y = u * C + v * D) :
    A ≤ |u * A - v * B| := by
  by_cases hu : u = 0
  · rw [hu, zero_mul, zero_add] at hy; by_cases h : 0 < v
    · nlinarith [mul_nonneg (show 0 ≤ v - 1 by omega) dc.le]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) dc.le]
  rcases lt_or_gt_of_ne hu with h | h
  · have vp : 0 < v := by
      by_contra! neg
      nlinarith [mul_neg_of_neg_of_pos h cc, mul_nonpos_of_nonpos_of_nonneg neg dc.le]
    exact
      (show A ≤ -(u * A - v * B) by
            nlinarith [mul_nonneg (show 0 ≤ -u - 1 by omega) ac.le,
              mul_nonneg vp.le bc]).trans
        (neg_le_abs _)
  · have vn : v ≤ 0 := by
      by_contra! vp
      nlinarith [mul_pos h cc, mul_nonneg (show 0 ≤ v - 1 by omega) dc.le]
    exact
      (show A ≤ u * A - v * B by
            nlinarith [mul_nonneg (show 0 ≤ u - 1 by omega) ac.le,
              mul_nonpos_of_nonpos_of_nonneg vn bc]).trans
        (le_abs_self _)

private lemma least (s j Y : ℕ) (hj : 2 ≤ j) (js : j < s) (lo : Nat.fib j ≤ Y)
    (hi : Y < Nat.fib (j + 1)) :
    IsLeast {h : ℤ | ∃ x y : ℤ, congruent s x y ∧ 0 < y ∧ y ≤ Y ∧ h = |x|}
      (f (s + 1 - j)) := by
  let i := j - 1; have ij : i + 1 = j := by dsimp [i]; omega
  have di : s - i = s + 1 - j := by dsimp [i]; omega
  have base := bases s i (show i + 1 ≤ s by omega)
  have ca : 0 < f (s - i) := Int.natCast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have cb : 0 < b i := Int.natCast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have db : 0 < b (i + 1) := Int.natCast_pos.mpr (Nat.fib_pos.mpr (by omega))
  constructor
  · refine ⟨a s i, b i, (base ..).mpr ⟨1, 0, by ring, by ring⟩, cb, ?_, ?_⟩
    · exact Int.ofNat_le.mpr (show Nat.fib (i + 1) ≤ Y by rwa [ij])
    · rw [a, abs_mul, abs_pow]; norm_num [abs_of_pos ca, di]
  · rintro z ⟨x, y, h, yp, yl, rfl⟩; obtain ⟨u, v, hx, hy⟩ := (base ..).mp h
    have lt : y < b (i + 1) :=
      lt_of_le_of_lt yl (Int.ofNat_lt.mpr (show Y < Nat.fib (i + 1 + 1) by rwa [ij]))
    have ab :=
      bound (u := u) (v := v) ca (show 0 ≤ f (s - (i + 1)) by positivity) cb db yp lt hy
    have eq : x = (-1) ^ i * (u * f (s - i) - v * f (s - (i + 1))) := by
      rw [hx]
      dsimp only [a]; rw [pow_succ]; ring
    simpa only [eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, di] using ab

/-- **The rectangle frontier of a Fibonacci congruence lattice.** Let $s\ge4$. With consecutive
Fibonacci numbers $F_s,F_{s+1}$, consider $x\equiv F_sy$ modulo $F_{s+1}$.
For positive heights up to half the modulus, choose $j$ so that
$F_j\le Y<F_{j+1}$, with $j\ge2$. The least absolute horizontal coordinate
among lattice points with $1\le y\le Y$ is $F_{s+1-j}$. It is attained at
height $F_j$ with sign $(-1)^{j-1}$. Every one of these record heights occurs,
from index two through $s-1$. Adjacent alternating Fibonacci vectors generate
the entire congruence lattice, which rules out intervening improvements.
For modulus 1597 the frontier starts at 610 and first reaches one at height 610.

Source: Pete L. Clark, [*Geometry of Numbers with Applications to Number Theory*](http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf#page=66),
Theorem 12.1 and the following proof, pp. 66–67; §13.2, pp. 72–73 (not read; unverified). The full
frontier specializes and sharpens the rectangular existence statement. -/
public theorem fibonacci_vinogradov_rectangle_frontier (s : ℕ) (hs : 4 ≤ s) :
    let N := Nat.fib (s + 1)
    let C (x y : ℤ) := (N : ℤ) ∣ x - (Nat.fib s : ℤ) * y
    let A (Y : ℕ) : Set ℤ := {h | ∃ x y : ℤ, C x y ∧ 0 < y ∧ y ≤ Y ∧ h = |x|}
    (∀ Y : ℕ,
        0 < Y →
          2 * Y ≤ N →
            ∃ j : ℕ,
              2 ≤ j ∧
                j < s ∧
                  Nat.fib j ≤ Y ∧
                    Y < Nat.fib (j + 1) ∧ IsLeast (A Y) (Nat.fib (s + 1 - j) : ℤ)) ∧
      (∀ j : ℕ,
          2 ≤ j →
            j < s →
              2 * Nat.fib j ≤ N ∧
                C ((-1) ^ (j - 1) * (Nat.fib (s + 1 - j) : ℤ)) (Nat.fib j) ∧
                  IsLeast (A (Nat.fib j)) (Nat.fib (s + 1 - j) : ℤ)) ∧
        (s = 16 → N = 1597 ∧ Nat.fib (s - 1) = 610 ∧ IsLeast {Y : ℕ | 1 ∈ A Y} 610) := by
  intro N C A
  have plus : Nat.fib (s + 1) = Nat.fib (s - 1) + Nat.fib s := Nat.fib_add_one (by omega)
  have prev : Nat.fib (s - 1) < Nat.fib s := by
    have e := Nat.fib_lt_fib_succ (n := s - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at e
  have row (j : ℕ) (hj : 2 ≤ j) (js : j < s) :
    2 * Nat.fib j ≤ N ∧
      C ((-1) ^ (j - 1) * (Nat.fib (s + 1 - j) : ℤ)) (Nat.fib j) ∧
        IsLeast (A (Nat.fib j)) (Nat.fib (s + 1 - j) : ℤ) := by
    have ij : j - 1 + 1 = j := by omega
    have eq : s - (j - 1) = s + 1 - j := by omega
    have le := Nat.fib_mono (show j ≤ s - 1 by omega)
    refine ⟨by dsimp [N]; omega, ?_, least _ _ _ hj js le_rfl (Nat.fib_lt_fib_succ hj)⟩
    have base := bases s (j - 1) (by omega) (a s (j - 1)) (b (j - 1))
    have e := base.mpr ⟨1, 0, by ring, by ring⟩; change congruent s _ _
    simpa only [a, b, f, eq, ij] using e
  constructor
  · intro Y hy bound; let j := Nat.greatestFib Y
    have h2 : 2 ≤ j := Nat.le_greatestFib.mpr (by change 1 ≤ Y; omega)
    have js : j < s :=
      Nat.greatestFib_lt.mpr (by change 2 * Y ≤ Nat.fib (s + 1) at bound; omega)
    exact
      ⟨j, h2, js, Nat.fib_greatestFib_le _, Nat.lt_fib_greatestFib_add_one _,
        least _ _ _ h2 js (Nat.fib_greatestFib_le _) (Nat.lt_fib_greatestFib_add_one _)⟩
  refine ⟨row, ?_⟩; rintro rfl
  refine ⟨by decide, by decide, (row 15 (by decide) (by decide)).2.2.1, ?_⟩; intro Y mem
  by_contra! lt; obtain ⟨x, y, _, yp, yY, _⟩ := mem; have yy : 0 < Y := by omega
  let j := Nat.greatestFib Y
  have j2 : 2 ≤ j := Nat.le_greatestFib.mpr (by change 1 ≤ Y; omega)
  have js : j < 15 := Nat.greatestFib_lt.mpr (by exact lt)
  have min :=
    least 16 j Y j2 (by omega) (Nat.fib_greatestFib_le _)
      (Nat.lt_fib_greatestFib_add_one _)
  have big := Nat.fib_mono (show 3 ≤ 16 + 1 - j by omega)
  have e := min.2 (show (1 : ℤ) ∈ A Y from ⟨x, y, by assumption, yp, yY, by assumption⟩)
  change (2 : ℕ) ≤ _ at big; dsimp only [f] at e; omega


end FibonacciLattice
