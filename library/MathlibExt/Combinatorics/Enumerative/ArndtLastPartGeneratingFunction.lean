/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ArndtLastPart
public import MathlibExt.Combinatorics.Enumerative.BlockArndtGeneratingFunction

/-!
# Generating function of Arndt compositions by last part

We use the two terms of the closed count formula for a fixed positive last part. They
correspond to a terminal singleton and a terminal descending pair. Keeping them separate
allows each geometric factor to be cleared by a shift in the last-part index.
-/

namespace MetaMathlibExt

namespace ArndtLastPartGeneratingFunction

noncomputable section

open PowerSeries

private abbrev Series := PowerSeries ℤ
private abbrev Bivariate := PowerSeries (Polynomial ℤ)
private abbrev liftSeries := PowerSeries.map (Polynomial.C : ℤ →+* Polynomial ℤ)

local notation "Y" => C (Polynomial.X : Polynomial ℤ)

private def fibonacci : Series := mk fun n ↦ (Nat.fib (n + 1) : ℤ)

private lemma fibonacci_mul : fibonacci * (1 - X - X ^ 2) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub, mul_sub, mul_one, show fibonacci * X = fibonacci * X ^ 1 by rw [pow_one]]
  simp only [map_sub, coeff_mul_X_pow', fibonacci, coeff_mk, coeff_one]
  match n with
  | 0 | 1 => norm_num [Nat.fib]
  | n + 2 =>
    have h := congrArg (fun k : ℕ ↦ (k : ℤ)) (Nat.fib_add_two (n := n + 1))
    rw [show n + 1 + 2 = n + 2 + 1 by omega] at h
    simp only [Nat.cast_add] at h
    simp [show n + 2 - 1 = n + 1 by omega]
    omega

private def singletonPrefix : Series := 1 + fibonacci * X ^ 3

-- This series includes the unit weight for the strict inequality in the terminal pair.
private def pairPrefix : Series := (1 + fibonacci * X) * X

private lemma coeff_singletonPrefix (n : ℕ) :
    coeff n singletonPrefix = (if n = 0 then 1 else if n = 1 then 0 else Nat.fib (n - 2) : ℕ) := by
  match n with
  | 0 | 1 | 2 => norm_num [singletonPrefix, map_add, coeff_mul_X_pow', coeff_one, Nat.fib]
  | n + 3 =>
    simp [singletonPrefix, map_add, coeff_mul_X_pow', coeff_one, fibonacci,
      show n + 3 - 2 = n + 1 by omega]

private lemma coeff_pairPrefix (n : ℕ) :
    coeff n pairPrefix = (if n = 0 then 0 else if n = 1 then 1 else Nat.fib (n - 1) : ℕ) := by
  match n with
  | 0 | 1 => norm_num [pairPrefix, add_mul, ← pow_two, map_add, coeff_X, coeff_mul_X_pow']
  | n + 2 =>
    simp [pairPrefix, add_mul, map_add, coeff_X, fibonacci, show n + 2 - 1 = n + 1 by omega]

private lemma singletonPrefix_mul :
    singletonPrefix * (1 - X - X ^ 2) = (1 - X) * (1 - X ^ 2) := by
  calc
    _ = (1 - X - X ^ 2) + (fibonacci * (1 - X - X ^ 2)) * X ^ 3 := by
      unfold singletonPrefix
      ring
    _ = _ := by rw [fibonacci_mul]; ring

private lemma pairPrefix_mul :
    pairPrefix * (1 - X - X ^ 2) = X * (1 - X ^ 2) := by
  calc
    _ = X * (1 - X - X ^ 2) + (fibonacci * (1 - X - X ^ 2)) * X ^ 2 := by
      unfold pairPrefix
      ring
    _ = _ := by rw [fibonacci_mul]; ring

-- Read the coefficient of y^m as a power series in x.
private def slice (m : ℕ) : Bivariate →+ Series where
  toFun F := mk fun n ↦ (coeff n F).coeff m
  map_zero' := by ext; simp
  map_add' F G := by ext; simp

private lemma coeff_slice (m n : ℕ) (F : Bivariate) :
    coeff n (slice m F) = (coeff n F).coeff m := by simp [slice]

private lemma eq_of_slices {F G : Bivariate} (h : ∀ m, slice m F = slice m G) : F = G := by
  apply PowerSeries.ext
  intro n
  apply AddMonoidAlgebra.ext
  ext m
  simpa only [coeff_slice] using congrArg (coeff n) (h m)

private lemma slice_lift (m : ℕ) (F : Series) :
    slice m (liftSeries F) = if m = 0 then F else 0 := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_slice, coeff_map, Polynomial.coeff_C]
  split_ifs <;> simp

private lemma slice_one (m : ℕ) : slice m 1 = if m = 0 then 1 else 0 := by
  simpa only [map_one] using slice_lift m 1

private lemma slice_mul_X_pow (m d : ℕ) (F : Bivariate) :
    slice m (F * X ^ d) = slice m F * X ^ d := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_slice, coeff_mul_X_pow']
  split_ifs <;> simp

private lemma slice_zero_mul_Y (F : Bivariate) : slice 0 (F * Y) = 0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_slice, coeff_mul_C, ← pow_one (Polynomial.X : Polynomial ℤ),
    Polynomial.coeff_mul_X_pow']
  simp

private lemma slice_succ_mul_Y (m : ℕ) (F : Bivariate) : slice (m + 1) (F * Y) = slice m F := by
  apply PowerSeries.ext
  intro n
  rw [coeff_slice, coeff_mul_C, ← pow_one (Polynomial.X : Polynomial ℤ),
    Polynomial.coeff_mul_X_pow', ite_eq_left (by omega), Nat.add_sub_cancel, coeff_slice]

-- A positive last part m shifts the weight by d * m. For d ≥ 1, terms with m > n
-- cannot contribute to the polynomial at degree n in x.
private def terminalSeries (d : ℕ) (F : Series) : Bivariate :=
  mk fun n ↦ ∑ m ∈ Finset.range (n + 1),
    Polynomial.monomial m (if m = 0 then 0 else coeff n (F * X ^ (d * m)))

private lemma slice_terminalSeries {d : ℕ} (hd : 1 ≤ d) (F : Series) (m : ℕ) :
    slice m (terminalSeries d F) = if m = 0 then 0 else F * X ^ (d * m) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_slice]
  simp only [terminalSeries, coeff_mk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  by_cases h : m < n + 1
  · by_cases hm : m = 0 <;> simp [h, hm]
  · have hdm : m ≤ d * m := Nat.le_mul_of_pos_left m hd
    have hn : ¬ d * m ≤ n := by omega
    have hm : m ≠ 0 := by omega
    rw [ite_eq_right h, ite_eq_right hm, coeff_mul_X_pow', ite_eq_right hn]

-- Clearing 1 - x^d y leaves only the column with last part one.
private lemma terminalSeries_mul {d : ℕ} (hd : 1 ≤ d) (F : Series) :
    terminalSeries d F * (1 - X ^ d * Y) = liftSeries F * X ^ d * Y := by
  apply eq_of_slices
  intro m
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  match m with
  | 0 => simp [slice_zero_mul_Y, slice_terminalSeries hd]
  | 1 => simp [slice_succ_mul_Y, slice_mul_X_pow, slice_terminalSeries hd, slice_lift]
  | m + 2 =>
    rw [show m + 2 = (m + 1) + 1 by omega, slice_succ_mul_Y, slice_succ_mul_Y,
      slice_mul_X_pow, slice_mul_X_pow, slice_lift]
    simp [slice_terminalSeries hd, Nat.mul_succ, pow_add, mul_assoc]

private lemma coeff_count (n m : ℕ) :
    (coeff n (bivariateCountGF arndtLastPartCount)).coeff m =
      if m ≤ n then (arndtLastPartCount n m : ℤ) else 0 := by
  rw [coeff_bivariateCountGF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma arndtLastPartCount_zero (n : ℕ) :
    arndtLastPartCount n 0 = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [arndtLastPartCount, hn]
  · simp only [arndtLastPartCount, hn, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ h
    exact (Nat.ne_of_gt (h.1 (Fin.last k))) h.2.2

private lemma count_decomposition :
    bivariateCountGF arndtLastPartCount =
      1 + terminalSeries 1 singletonPrefix + terminalSeries 2 pairPrefix := by
  apply eq_of_slices
  intro m
  rw [map_add, map_add, slice_one, slice_terminalSeries (by decide),
    slice_terminalSeries (by decide)]
  apply PowerSeries.ext
  intro n
  rw [coeff_slice, coeff_count]
  by_cases hm : m = 0
  · subst m
    simp [arndtLastPartCount_zero, coeff_one]
  · simp only [hm, ↓reduceIte, zero_add, map_add, coeff_mul_X_pow', one_mul]
    by_cases hmn : m ≤ n
    · have hc := arndtLastPartCount_eq n m (by omega) (by omega)
      dsimp only at hc
      rw [ite_eq_left hmn, ite_eq_left hmn, hc, ite_eq_right (Nat.not_lt.mpr hmn),
        coeff_singletonPrefix]
      by_cases h₂ : 2 * m ≤ n
      · simp [h₂, Nat.not_lt.mpr h₂, coeff_pairPrefix]
      · simp [h₂, Nat.lt_of_not_ge h₂]
    · have h₂ : ¬ 2 * m ≤ n := by omega
      simp [hmn, h₂]

end

end ArndtLastPartGeneratingFunction

open ArndtLastPartGeneratingFunction PowerSeries in
/-- **Generating function of Arndt compositions by last part.** Let $b(n, m)$ be the number of
Arndt compositions of $n$ with last part $m$, where the empty composition of $0$ counts as
having last part $0$ (so $b(0, 0) = 1$), and let
$B(x, y) = \sum_{n \ge 0} \sum_{m=0}^{n} b(n, m)\, x^n y^m \in \mathbb{Z}[y][[x]]$. Then
$B(x, y)\,(1 - x - x^2)(1 - xy)(1 - x^2y) =
1 - x - x^2 - x^2y + 2x^3y + 2x^4y - x^5y - x^4y^2$.

Source: Daniel F. Checa and José L. Ramírez, *Arndt Compositions: A Generating Functions
Approach*, INTEGERS 24 (2024), Article A35, Theorem 8 (`integers-2024-A35-thm-8`). -/
public theorem bivariateCountGF_arndtLastPart :
    bivariateCountGF arndtLastPartCount *
        ((1 - PowerSeries.X - PowerSeries.X ^ 2) *
          (1 - PowerSeries.C Polynomial.X * PowerSeries.X) *
            (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ 2)) =
      1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 +
        PowerSeries.C (2 * Polynomial.X) * PowerSeries.X ^ 3 +
          PowerSeries.C (2 * Polynomial.X) * PowerSeries.X ^ 4 -
            PowerSeries.C Polynomial.X * PowerSeries.X ^ 5 -
              PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 4 := by
  let x : Bivariate := X
  let y : Bivariate := C Polynomial.X
  let D := 1 - x - x ^ 2
  let U := 1 - x * y
  let V := 1 - x ^ 2 * y
  have h₁ : terminalSeries 1 singletonPrefix * U = liftSeries singletonPrefix * x * y := by
    simpa [U, x, y] using terminalSeries_mul (d := 1) (by decide) singletonPrefix
  have h₂ : terminalSeries 2 pairPrefix * V = liftSeries pairPrefix * x ^ 2 * y := by
    simpa [V, x, y] using terminalSeries_mul (d := 2) (by decide) pairPrefix
  have h₃ : liftSeries singletonPrefix * D = (1 - x) * (1 - x ^ 2) := by
    simpa [D, x, map_sub, map_pow, map_mul, PowerSeries.map_X] using
      congrArg liftSeries singletonPrefix_mul
  have h₄ : liftSeries pairPrefix * D = x * (1 - x ^ 2) := by
    simpa [D, x, map_sub, map_pow, map_mul, PowerSeries.map_X] using
      congrArg liftSeries pairPrefix_mul
  calc
    _ = (1 + terminalSeries 1 singletonPrefix + terminalSeries 2 pairPrefix) * (D * U * V) := by
      rw [count_decomposition]
      dsimp [D, U, V, x, y]
      ring
    _ = D * U * V + terminalSeries 1 singletonPrefix * U * D * V +
        terminalSeries 2 pairPrefix * V * D * U := by ring
    _ = D * U * V + (liftSeries singletonPrefix * D) * x * y * V +
        (liftSeries pairPrefix * D) * x ^ 2 * y * U := by rw [h₁, h₂]; ring
    _ = _ := by
      rw [h₃, h₄]
      dsimp [D, U, V, x, y]
      rw [map_mul, map_ofNat, map_pow]
      ring

end MetaMathlibExt
