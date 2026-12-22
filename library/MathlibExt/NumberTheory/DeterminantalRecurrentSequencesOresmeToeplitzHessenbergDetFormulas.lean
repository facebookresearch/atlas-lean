/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import MathlibExt.Combinatorics.Enumerative.PellLucasNumber
public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.PellNumberSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

/-!
# Toeplitz–Hessenberg determinants with Oresme entries

The theorem `oresme_toeplitzHessenberg_det_formulas` evaluates nine Toeplitz–Hessenberg
determinants $\det(a_0; a_1, \dots, a_n)$ whose entries $a_1, \dots, a_n$ are Oresme numbers
$O_k = k/2^k$, in terms of Fibonacci, Lucas, Pell, Pell–Lucas and Jacobsthal numbers.

In each of the nine cases $a_0 = s$ and $a_k = (\alpha k + \beta) r^k$ for every $k \ge 1$. The
proof reads the values and the recurrence of the determinants $D_n = \det(a_0; a_1, \dots, a_n)$
off the existing generating-function identity
`toeplitzHessenberg_det_linear_mul_pow_generatingFunction` (with $a = s$, $b = \alpha$,
$c = \beta$, $d = r$): comparing the coefficients of $x$, $x^2$ and $x^{n+3}$ on both sides gives
$D_1 = (\alpha + \beta) r$, $D_2 = ((\alpha + \beta) r)^2 - s (2\alpha + \beta) r^2$ and
$D_{n+3} = r (\alpha + \beta - 2s) D_{n+2} + s r^2 (\beta - s) D_{n+1}$. Each of the nine
formulas is then checked to have the same values at $n = 1, 2$ and to satisfy the same recurrence,
splitting by the parity of $n$ for (19), (20) and (21); for (20) and (21) this uses the identity
$Q_{k+1} = 2 (P_{k+1} + P_k)$ between Pell–Lucas and Pell numbers.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Corollary 4.
-/

namespace MetaMathlibExt

open PowerSeries in
/-- A Toeplitz–Hessenberg determinant with $a_0 = s$ and $a_k = (\alpha k + \beta) r^k$ for
$k \ge 1$ equals $f(n)$ for every $n \ge 1$ when $f$ has the determinant's values at $n = 1, 2$ and
satisfies its second-order recurrence; the values and the recurrence are read off the
coefficients of `toeplitzHessenberg_det_linear_mul_pow_generatingFunction`. -/
private lemma det_formula (s α β r : ℚ) (E : ℕ → ℚ)
    (hE : ∀ k, E (k + 1) = (α * ((k : ℚ) + 1) + β) * r ^ (k + 1)) (f : ℕ → ℚ)
    (hf1 : f 1 = (α + β) * r) (hf2 : f 2 = ((α + β) * r) ^ 2 - s * ((2 * α + β) * r ^ 2))
    (hf : ∀ n, f (n + 3) = r * (α + β - 2 * s) * f (n + 2) + s * r ^ 2 * (β - s) * f (n + 1))
    (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
      (if (i : ℕ) + 1 - (j : ℕ) = 0 then s else E ((i : ℕ) + 1 - (j : ℕ))) else 0) = f n := by
  set u : ℕ → ℚ := fun n => Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
    (if (i : ℕ) + 1 - (j : ℕ) = 0 then s
      else (α * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℚ) + β) * r ^ ((i : ℕ) + 1 - (j : ℕ)))
    else 0)
  have hmat : Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
      (if (i : ℕ) + 1 - (j : ℕ) = 0 then s else E ((i : ℕ) + 1 - (j : ℕ))) else 0) = u n := by
    refine congrArg Matrix.det (funext fun i => funext fun j => ?_)
    split_ifs with h₁ h₂
    · rfl
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) + 1 - (j : ℕ) = k + 1 := ⟨(i : ℕ) - (j : ℕ), by omega⟩
      rw [hk, hE]
      push_cast
      ring
    · rfl
  have G := toeplitzHessenberg_det_linear_mul_pow_generatingFunction s α β r
  set F := PowerSeries.mk (fun n => if n = 0 then 0 else u n) with hF
  have G' : F + C (r * (2 * s - α - β)) * (F * X) + C (s * r ^ 2 * (s - β)) * (F * X ^ 2) =
      C r * (C (α + β) * X) + C r * (C (s * β * r) * X ^ 2) := by
    linear_combination G
  have hc : ∀ m, coeff m F + r * (2 * s - α - β) * coeff m (F * X) +
      s * r ^ 2 * (s - β) * coeff m (F * X ^ 2) =
      r * ((α + β) * coeff m (X : PowerSeries ℚ)) +
        r * (s * β * r * coeff m (X ^ 2 : PowerSeries ℚ)) := by
    intro m
    have h := congrArg (coeff m) G'
    simp only [map_add, add_mul, coeff_C_mul] at h
    linear_combination h
  have h1 : u 1 = (α + β) * r := by
    have := hc 1
    simp only [hF, coeff_mk, one_ne_zero, ↓reduceIte, coeff_succ_mul_X, mul_zero, add_zero,
      coeff_mul_X_pow', Nat.not_ofNat_le_one, coeff_one_X, mul_one, coeff_X_pow,
      OfNat.one_ne_ofNat] at this
    linear_combination this
  have h2 : u 2 = ((α + β) * r) ^ 2 - s * ((2 * α + β) * r ^ 2) := by
    have := hc 2
    simp only [hF, coeff_mk, OfNat.ofNat_ne_zero, ↓reduceIte, coeff_succ_mul_X, one_ne_zero,
      coeff_mul_X_pow', Std.le_refl, tsub_self, mul_zero, add_zero, coeff_X, OfNat.ofNat_ne_one,
      coeff_X_pow, mul_one, zero_add] at this
    linear_combination this - r * (2 * s - α - β) * h1
  have h3 : ∀ m, u (m + 3) =
      r * (α + β - 2 * s) * u (m + 2) + s * r ^ 2 * (β - s) * u (m + 1) := by
    intro m
    have := hc (m + 3)
    simp only [hF, coeff_mk, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      coeff_succ_mul_X, coeff_mul_X_pow', le_add_iff_nonneg_left, zero_le, Nat.reduceSubDiff,
      one_ne_zero, coeff_X, Nat.reduceEqDiff, mul_zero, coeff_X_pow, add_zero] at this
    linear_combination this
  have key : ∀ m, u (m + 1) = f (m + 1) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => rw [h1, hf1]
    | one => rw [h2, hf2]
    | more m ih1 ih2 => rw [h3, hf, ih1, ih2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hmat, key m]

/-- $Q_{k+1} = 2 (P_{k+1} + P_k)$. -/
private lemma pellLucas_succ_eq_two_mul (k : ℕ) :
    pellLucas (k + 1) = 2 * (pellNumber (k + 1) + pellNumber k) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih₀ ih₁ =>
    have ih₁' : pellLucas (k + 2) = 2 * (pellNumber (k + 2) + pellNumber (k + 1)) := ih₁
    have hQ : pellLucas (k + 3) = 2 * pellLucas (k + 2) + pellLucas (k + 1) :=
      pellLucas_add_two (k + 1)
    have hP : pellNumber (k + 3) = 2 * pellNumber (k + 2) + pellNumber (k + 1) := rfl
    have hP' : pellNumber (k + 2) = 2 * pellNumber (k + 1) + pellNumber k := rfl
    change pellLucas (k + 3) = 2 * (pellNumber (k + 3) + pellNumber (k + 2))
    omega

/-- Formula (19). -/
private lemma det19 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-2 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 1 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 1)) else 0) =
      (if Odd n then 5 ^ ((n - 1) / 2) / 2 ^ n * (Nat.fib (n + 1) : ℚ)
        else 5 ^ ((n - 2) / 2) / 2 ^ n * (lucasNumber (n + 1) : ℚ)) := by
  refine det_formula (-2) (1 / 2) (1 / 2) (1 / 2) (fun k => ((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1))
    (fun k => ?_) (fun n => if Odd n then 5 ^ ((n - 1) / 2) / 2 ^ n * (Nat.fib (n + 1) : ℚ)
      else 5 ^ ((n - 2) / 2) / 2 ^ n * (lucasNumber (n + 1) : ℚ)) ?_ ?_ (fun n => ?_) n hn
  · push_cast
    rw [div_pow, one_pow]
    field_simp
    ring
  · norm_num
  · norm_num [lucasNumber]
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have o1 : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
      have o2 : ¬Odd (2 * m + 2) := Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩
      have o3 : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [o1, o2, o3, ↓reduceIte]
      rw [show (2 * m + 3 - 1) / 2 = m + 1 by omega, show (2 * m + 2 - 2) / 2 = m by omega,
        show (2 * m + 1 - 1) / 2 = m by omega, lucasNumber_add_one_eq_fib_add_fib,
        show Nat.fib (2 * m + 3 + 1) = Nat.fib (2 * m + 2 + 2) from rfl,
        show Nat.fib (2 * m + 1 + 1) = Nat.fib (2 * m + 2) from rfl]
      push_cast
      ring
    · rw [show 2 * m + 1 + 3 = 2 * m + 4 by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring,
        show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      have o1 : ¬Odd (2 * m + 4) := Nat.not_odd_iff_even.2 ⟨m + 2, by ring⟩
      have o2 : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
      have o3 : ¬Odd (2 * m + 2) := Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩
      simp only [o1, o2, o3, ↓reduceIte]
      rw [show (2 * m + 4 - 2) / 2 = m + 1 by omega, show (2 * m + 3 - 1) / 2 = m + 1 by omega,
        show (2 * m + 2 - 2) / 2 = m by omega, lucasNumber_add_one_eq_fib_add_fib,
        lucasNumber_add_one_eq_fib_add_fib,
        show Nat.fib (2 * m + 3 + 1) = Nat.fib (2 * m + 4) from rfl,
        show Nat.fib (2 * m + 2 + 2) = Nat.fib (2 * m + 4) from rfl]
      have e : (Nat.fib (2 * m + 4 + 2) : ℚ) + Nat.fib (2 * m + 2) = 3 * Nat.fib (2 * m + 4) := by
        have h1 : Nat.fib (2 * m + 4 + 2) = Nat.fib (2 * m + 4) + Nat.fib (2 * m + 5) :=
          Nat.fib_add_two
        have h2 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) :=
          Nat.fib_add_two
        have h3 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) :=
          Nat.fib_add_two
        exact_mod_cast (by omega : Nat.fib (2 * m + 4 + 2) + Nat.fib (2 * m + 2) =
          3 * Nat.fib (2 * m + 4))
      push_cast
      linear_combination (5 : ℚ) ^ (m + 1) / 2 ^ (2 * m + 4) * e

/-- Formula (20). -/
private lemma det20 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-4 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) - 1 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) - 1)) else 0) =
      (if Odd n then 2 ^ ((n + 1) / 2) * (pellNumber (n - 1) : ℚ)
        else 2 ^ ((n - 2) / 2) * (pellLucas (n - 1) : ℚ)) := by
  refine det_formula (-4) 2 (-2) (1 / 2) (fun k => ((k - 1 : ℕ) : ℚ) / 2 ^ (k - 1))
    (fun k => ?_) (fun n => if Odd n then 2 ^ ((n + 1) / 2) * (pellNumber (n - 1) : ℚ)
      else 2 ^ ((n - 2) / 2) * (pellLucas (n - 1) : ℚ)) ?_ ?_ (fun n => ?_) n hn
  · simp only [Nat.add_sub_cancel]
    rw [div_pow, one_pow]
    field_simp
    ring
  · norm_num [pellNumber]
  · norm_num [pellLucas]
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have o1 : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
      have o2 : ¬Odd (2 * m + 2) := Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩
      have o3 : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [o1, o2, o3, ↓reduceIte]
      rw [show (2 * m + 3 + 1) / 2 = m + 2 by omega, show (2 * m + 2 - 2) / 2 = m by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, show 2 * m + 3 - 1 = 2 * m + 2 by omega,
        show 2 * m + 2 - 1 = 2 * m + 1 by omega, show 2 * m + 1 - 1 = 2 * m by omega]
      have hQ := pellLucas_succ_eq_two_mul (2 * m)
      have hP : pellNumber (2 * m + 2) = 2 * pellNumber (2 * m + 1) + pellNumber (2 * m) := rfl
      have e : (pellNumber (2 * m + 2) : ℚ) + pellNumber (2 * m) = pellLucas (2 * m + 1) := by
        exact_mod_cast (by omega : pellNumber (2 * m + 2) + pellNumber (2 * m) =
          pellLucas (2 * m + 1))
      linear_combination (2 : ℚ) ^ (m + 2) * e
    · rw [show 2 * m + 1 + 3 = 2 * m + 4 by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring,
        show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      have o1 : ¬Odd (2 * m + 4) := Nat.not_odd_iff_even.2 ⟨m + 2, by ring⟩
      have o2 : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
      have o3 : ¬Odd (2 * m + 2) := Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩
      simp only [o1, o2, o3, ↓reduceIte]
      rw [show (2 * m + 4 - 2) / 2 = m + 1 by omega, show (2 * m + 3 + 1) / 2 = m + 2 by omega,
        show (2 * m + 2 - 2) / 2 = m by omega, show 2 * m + 4 - 1 = 2 * m + 3 by omega,
        show 2 * m + 3 - 1 = 2 * m + 2 by omega, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
      have hQ : pellLucas (2 * m + 3) =
          2 * (pellNumber (2 * m + 3) + pellNumber (2 * m + 2)) :=
        pellLucas_succ_eq_two_mul (2 * m + 2)
      have hQ' := pellLucas_succ_eq_two_mul (2 * m)
      have hP : pellNumber (2 * m + 3) = 2 * pellNumber (2 * m + 2) + pellNumber (2 * m + 1) :=
        rfl
      have hP' : pellNumber (2 * m + 2) = 2 * pellNumber (2 * m + 1) + pellNumber (2 * m) := rfl
      have e : (pellLucas (2 * m + 3) : ℚ) + pellLucas (2 * m + 1) =
          8 * pellNumber (2 * m + 2) := by
        exact_mod_cast (by omega : pellLucas (2 * m + 3) + pellLucas (2 * m + 1) =
          8 * pellNumber (2 * m + 2))
      linear_combination (2 : ℚ) ^ (m + 1) * e

/-- Formula (21). -/
private lemma det21 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-1 / 2 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 1 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 1)) else 0) =
      (if Odd n then (pellNumber (n + 1) : ℚ) / 2 ^ ((3 * n + 1) / 2)
        else (pellLucas (n + 1) : ℚ) / 2 ^ ((3 * n + 4) / 2)) := by
  refine det_formula (-1 / 2) (1 / 2) (1 / 2) (1 / 2) (fun k => ((k + 1 : ℕ) : ℚ) / 2 ^ (k + 1))
    (fun k => ?_) (fun n => if Odd n then (pellNumber (n + 1) : ℚ) / 2 ^ ((3 * n + 1) / 2)
      else (pellLucas (n + 1) : ℚ) / 2 ^ ((3 * n + 4) / 2)) ?_ ?_ (fun n => ?_) n hn
  · push_cast
    rw [div_pow, one_pow]
    field_simp
    ring
  · norm_num [pellNumber]
  · norm_num [pellLucas]
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have o1 : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
      have o2 : ¬Odd (2 * m + 2) := Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩
      have o3 : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [o1, o2, o3, ↓reduceIte]
      rw [show (3 * (2 * m + 3) + 1) / 2 = 3 * m + 5 by omega,
        show (3 * (2 * m + 2) + 4) / 2 = 3 * m + 5 by omega,
        show (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 by omega,
        show 2 * m + 3 + 1 = 2 * m + 4 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring,
        show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      have hQ : pellLucas (2 * m + 3) =
          2 * (pellNumber (2 * m + 3) + pellNumber (2 * m + 2)) :=
        pellLucas_succ_eq_two_mul (2 * m + 2)
      have hP : pellNumber (2 * m + 4) = 2 * pellNumber (2 * m + 3) + pellNumber (2 * m + 2) :=
        rfl
      have e : (pellNumber (2 * m + 4) : ℚ) + pellNumber (2 * m + 2) = pellLucas (2 * m + 3) := by
        exact_mod_cast (by omega : pellNumber (2 * m + 4) + pellNumber (2 * m + 2) =
          pellLucas (2 * m + 3))
      linear_combination (1 : ℚ) / 2 ^ (3 * m + 5) * e
    · rw [show 2 * m + 1 + 3 = 2 * m + 4 by ring, show 2 * m + 1 + 2 = 2 * m + 3 by ring,
        show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      have o1 : ¬Odd (2 * m + 4) := Nat.not_odd_iff_even.2 ⟨m + 2, by ring⟩
      have o2 : Odd (2 * m + 3) := ⟨m + 1, by ring⟩
      have o3 : ¬Odd (2 * m + 2) := Nat.not_odd_iff_even.2 ⟨m + 1, by ring⟩
      simp only [o1, o2, o3, ↓reduceIte]
      rw [show (3 * (2 * m + 4) + 4) / 2 = 3 * m + 8 by omega,
        show (3 * (2 * m + 3) + 1) / 2 = 3 * m + 5 by omega,
        show (3 * (2 * m + 2) + 4) / 2 = 3 * m + 5 by omega]
      have hQ : pellLucas (2 * m + 5) =
          2 * (pellNumber (2 * m + 5) + pellNumber (2 * m + 4)) :=
        pellLucas_succ_eq_two_mul (2 * m + 4)
      have hQ' : pellLucas (2 * m + 3) =
          2 * (pellNumber (2 * m + 3) + pellNumber (2 * m + 2)) :=
        pellLucas_succ_eq_two_mul (2 * m + 2)
      have hP : pellNumber (2 * m + 5) = 2 * pellNumber (2 * m + 4) + pellNumber (2 * m + 3) :=
        rfl
      have hP' : pellNumber (2 * m + 4) = 2 * pellNumber (2 * m + 3) + pellNumber (2 * m + 2) :=
        rfl
      have e : (pellLucas (2 * m + 4 + 1) : ℚ) + pellLucas (2 * m + 2 + 1) =
          8 * pellNumber (2 * m + 3 + 1) := by
        exact_mod_cast (by omega : pellLucas (2 * m + 5) + pellLucas (2 * m + 3) =
          8 * pellNumber (2 * m + 4))
      linear_combination (1 : ℚ) / 2 ^ (3 * m + 8) * e

/-- Formula (22). -/
private lemma det22 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (1 / 4 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 2 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 2)) else 0) =
      (Nat.fib (n + 3) : ℚ) / 2 ^ (3 * n) := by
  refine det_formula (1 / 4) (1 / 4) (1 / 2) (1 / 2) (fun k => ((k + 2 : ℕ) : ℚ) / 2 ^ (k + 2))
    (fun k => ?_) (fun n => (Nat.fib (n + 3) : ℚ) / 2 ^ (3 * n)) ?_ ?_ (fun n => ?_) n hn
  · push_cast
    rw [div_pow, one_pow]
    field_simp
    ring
  · norm_num [Nat.fib_add_two]
  · norm_num [Nat.fib_add_two]
  · have h : Nat.fib (n + 3 + 3) = Nat.fib (n + 2 + 3) + Nat.fib (n + 1 + 3) := by
      rw [show n + 3 + 3 = n + 4 + 2 by ring, Nat.fib_add_two, add_comm]
    rw [h]
    push_cast
    ring

/-- Formula (23). -/
private lemma det23 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-1 / 8 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 3 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 3)) else 0) =
      (Nat.fib (2 * n + 4) : ℚ) / 2 ^ (3 * n + 2) := by
  refine det_formula (-1 / 8) (1 / 8) (3 / 8) (1 / 2) (fun k => ((k + 3 : ℕ) : ℚ) / 2 ^ (k + 3))
    (fun k => ?_) (fun n => (Nat.fib (2 * n + 4) : ℚ) / 2 ^ (3 * n + 2)) ?_ ?_ (fun n => ?_) n hn
  · push_cast
    rw [div_pow, one_pow]
    field_simp
    ring
  · norm_num [Nat.fib_add_two]
  · norm_num [Nat.fib_add_two]
  · rw [show 2 * (n + 3) + 4 = 2 * n + 10 by ring, show 2 * (n + 2) + 4 = 2 * n + 8 by ring,
      show 2 * (n + 1) + 4 = 2 * n + 6 by ring]
    have h1 : Nat.fib (2 * n + 10) = Nat.fib (2 * n + 8) + Nat.fib (2 * n + 9) := Nat.fib_add_two
    have h2 : Nat.fib (2 * n + 9) = Nat.fib (2 * n + 7) + Nat.fib (2 * n + 8) := Nat.fib_add_two
    have h3 : Nat.fib (2 * n + 8) = Nat.fib (2 * n + 6) + Nat.fib (2 * n + 7) := Nat.fib_add_two
    have e : (Nat.fib (2 * n + 10) : ℚ) + Nat.fib (2 * n + 6) = 3 * Nat.fib (2 * n + 8) := by
      exact_mod_cast (by omega : Nat.fib (2 * n + 10) + Nat.fib (2 * n + 6) =
        3 * Nat.fib (2 * n + 8))
    linear_combination (1 : ℚ) / 2 ^ (3 * n + 11) * e

/-- Formula (24). -/
private lemma det24 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (1 / 4 : ℚ) else
          ((2 * ((i : ℕ) + 1 - (j : ℕ)) + 1 : ℕ) : ℚ) / 2 ^ (2 * ((i : ℕ) + 1 - (j : ℕ)) + 1))
        else 0) =
      (Nat.fib (3 * n + 1) : ℚ) / 2 ^ (4 * n - 1) := by
  refine det_formula (1 / 4) 1 (1 / 2) (1 / 4) (fun k => ((2 * k + 1 : ℕ) : ℚ) / 2 ^ (2 * k + 1))
    (fun k => ?_) (fun n => (Nat.fib (3 * n + 1) : ℚ) / 2 ^ (4 * n - 1)) ?_ ?_ (fun n => ?_) n hn
  · push_cast
    rw [div_pow, one_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
    field_simp
    ring
  · norm_num [Nat.fib_add_two]
  · norm_num [Nat.fib_add_two]
  · rw [show 3 * (n + 3) + 1 = 3 * n + 10 by ring, show 3 * (n + 2) + 1 = 3 * n + 7 by ring,
      show 3 * (n + 1) + 1 = 3 * n + 4 by ring, show 4 * (n + 3) - 1 = 4 * n + 11 by omega,
      show 4 * (n + 2) - 1 = 4 * n + 7 by omega, show 4 * (n + 1) - 1 = 4 * n + 3 by omega]
    have h1 : Nat.fib (3 * n + 10) = Nat.fib (3 * n + 8) + Nat.fib (3 * n + 9) := Nat.fib_add_two
    have h2 : Nat.fib (3 * n + 9) = Nat.fib (3 * n + 7) + Nat.fib (3 * n + 8) := Nat.fib_add_two
    have h3 : Nat.fib (3 * n + 8) = Nat.fib (3 * n + 6) + Nat.fib (3 * n + 7) := Nat.fib_add_two
    have h4 : Nat.fib (3 * n + 7) = Nat.fib (3 * n + 5) + Nat.fib (3 * n + 6) := Nat.fib_add_two
    have h5 : Nat.fib (3 * n + 6) = Nat.fib (3 * n + 4) + Nat.fib (3 * n + 5) := Nat.fib_add_two
    have e : (Nat.fib (3 * n + 10) : ℚ) = 4 * Nat.fib (3 * n + 7) + Nat.fib (3 * n + 4) := by
      exact_mod_cast (by omega : Nat.fib (3 * n + 10) = 4 * Nat.fib (3 * n + 7) +
        Nat.fib (3 * n + 4))
    linear_combination (1 : ℚ) / 2 ^ (4 * n + 11) * e

/-- Formula (25). -/
private lemma det25 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (1 / 4 : ℚ) else
          ((2 * ((i : ℕ) + 1 - (j : ℕ)) + 3 : ℕ) : ℚ) / 2 ^ (2 * ((i : ℕ) + 1 - (j : ℕ)) + 3))
        else 0) =
      (lucasU ⟨1, -2, by decide⟩ (n + 3) : ℚ) / 2 ^ (5 * n) := by
  refine det_formula (1 / 4) (1 / 4) (3 / 8) (1 / 4)
    (fun k => ((2 * k + 3 : ℕ) : ℚ) / 2 ^ (2 * k + 3)) (fun k => ?_)
    (fun n => (lucasU ⟨1, -2, by decide⟩ (n + 3) : ℚ) / 2 ^ (5 * n)) ?_ ?_ (fun n => ?_) n hn
  · push_cast
    rw [div_pow, one_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
    field_simp
    ring
  · norm_num [lucasU]
  · norm_num [lucasU]
  · have h : lucasU ⟨1, -2, by decide⟩ (n + 3 + 3) =
        lucasU ⟨1, -2, by decide⟩ (n + 2 + 3) + 2 * lucasU ⟨1, -2, by decide⟩ (n + 1 + 3) := by
      rw [show n + 3 + 3 = n + 4 + 2 by ring, lucasU_add_two]
      ring
    rw [h]
    push_cast
    ring

/-- Formula (26). -/
private lemma det26 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-2 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ))) else 0) =
      (lucasU ⟨1, -2, by decide⟩ (2 * n) : ℚ) / 2 ^ n := by
  refine det_formula (-2) 1 0 (1 / 2) (fun k => (k : ℚ) / 2 ^ k) (fun k => ?_)
    (fun n => (lucasU ⟨1, -2, by decide⟩ (2 * n) : ℚ) / 2 ^ n) ?_ ?_ (fun n => ?_) n hn
  · rw [div_pow, one_pow]
    field_simp
    push_cast
    ring
  · norm_num [lucasU]
  · norm_num [lucasU]
  · rw [show 2 * (n + 3) = 2 * n + 6 by ring, show 2 * (n + 2) = 2 * n + 4 by ring,
      show 2 * (n + 1) = 2 * n + 2 by ring]
    have h1 := lucasU_add_two ⟨1, -2, by decide⟩ (2 * n + 4)
    have h2 := lucasU_add_two ⟨1, -2, by decide⟩ (2 * n + 3)
    have h3 := lucasU_add_two ⟨1, -2, by decide⟩ (2 * n + 2)
    have e : lucasU ⟨1, -2, by decide⟩ (2 * n + 6) =
        5 * lucasU ⟨1, -2, by decide⟩ (2 * n + 4) - 4 * lucasU ⟨1, -2, by decide⟩ (2 * n + 2) := by
      simp only at h1 h2 h3
      linear_combination h1 + h2 - 2 * h3
    rw [e]
    push_cast
    ring

/-- Formula (27). -/
private lemma det27 (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-1 / 4 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ))) else 0) =
      (pellNumber (2 * n) : ℚ) / 2 ^ (3 * n - 1) := by
  refine det_formula (-1 / 4) 1 0 (1 / 2) (fun k => (k : ℚ) / 2 ^ k) (fun k => ?_)
    (fun n => (pellNumber (2 * n) : ℚ) / 2 ^ (3 * n - 1)) ?_ ?_ (fun n => ?_) n hn
  · rw [div_pow, one_pow]
    field_simp
    push_cast
    ring
  · norm_num [pellNumber]
  · norm_num [pellNumber]
  · rw [show 2 * (n + 3) = 2 * n + 6 by ring, show 2 * (n + 2) = 2 * n + 4 by ring,
      show 2 * (n + 1) = 2 * n + 2 by ring, show 3 * (n + 3) - 1 = 3 * n + 8 by omega,
      show 3 * (n + 2) - 1 = 3 * n + 5 by omega, show 3 * (n + 1) - 1 = 3 * n + 2 by omega]
    have h1 : pellNumber (2 * n + 6) = 2 * pellNumber (2 * n + 5) + pellNumber (2 * n + 4) := rfl
    have h2 : pellNumber (2 * n + 5) = 2 * pellNumber (2 * n + 4) + pellNumber (2 * n + 3) := rfl
    have h3 : pellNumber (2 * n + 4) = 2 * pellNumber (2 * n + 3) + pellNumber (2 * n + 2) := rfl
    have e : (pellNumber (2 * n + 6) : ℚ) + pellNumber (2 * n + 2) =
        6 * pellNumber (2 * n + 4) := by
      exact_mod_cast (by omega : pellNumber (2 * n + 6) + pellNumber (2 * n + 2) =
        6 * pellNumber (2 * n + 4))
    linear_combination (1 : ℚ) / 2 ^ (3 * n + 8) * e

/-- **Toeplitz–Hessenberg determinants with Oresme entries.** For numbers $a_0, a_1, \dots, a_n$,
let $\det(a_0; a_1, \dots, a_n)$ be the determinant of the $n \times n$ matrix whose $(i, j)$
entry is $a_{i-j+1}$ if $j \le i + 1$ and $0$ otherwise, so that $a_0$ fills the superdiagonal.
Let $O_k = k/2^k$ be the Oresme numbers, $F_n$ the Fibonacci numbers, $L_n$ the Lucas numbers,
$P_n$ the Pell numbers, $Q_n$ the Pell–Lucas numbers ($Q_0 = Q_1 = 2$) and $J_n$ the Jacobsthal
numbers, the Lucas sequence $U(1, -2)$ ($J_0 = 0$, $J_1 = 1$, $J_{k+2} = J_{k+1} + 2J_k$). Then
for every $n \ge 1$ the following hold in $\mathbb{Q}$:
(19) $\det(-2; O_2, \dots, O_{n+1})$ equals $5^{(n-1)/2} F_{n+1}/2^n$ for odd $n$ and
$5^{(n-2)/2} L_{n+1}/2^n$ for even $n$;
(20) $\det(-4; O_0, \dots, O_{n-1})$ equals $2^{(n+1)/2} P_{n-1}$ for odd $n$ and
$2^{(n-2)/2} Q_{n-1}$ for even $n$;
(21) $\det(-1/2; O_2, \dots, O_{n+1})$ equals $P_{n+1}/2^{(3n+1)/2}$ for odd $n$ and
$Q_{n+1}/2^{(3n+4)/2}$ for even $n$;
(22) $\det(1/4; O_3, \dots, O_{n+2}) = F_{n+3}/2^{3n}$;
(23) $\det(-1/8; O_4, \dots, O_{n+3}) = F_{2n+4}/2^{3n+2}$;
(24) $\det(1/4; O_3, O_5, \dots, O_{2n+1}) = F_{3n+1}/2^{4n-1}$;
(25) $\det(1/4; O_5, O_7, \dots, O_{2n+3}) = J_{n+3}/2^{5n}$;
(26) $\det(-2; O_1, \dots, O_n) = J_{2n}/2^n$;
(27) $\det(-1/4; O_1, \dots, O_n) = P_{2n}/2^{3n-1}$.

The exponents of (20) are typeset $2^{(n+1/2)}$ and $2^{(n-2/2)}$ in the source; they are read as
$2^{(n+1)/2}$ and $2^{(n-2)/2}$, since the literal $2^{n+1/2}$ is irrational while the
determinant is rational (for $n = 3$ the determinant is $8 = 2^2 P_2$).

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Corollary 4 (`integers-2025-A97-cor-4`). -/
public theorem oresme_toeplitzHessenberg_det_formulas (n : ℕ) (hn : 1 ≤ n) :
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-2 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 1 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 1)) else 0) =
      (if Odd n then 5 ^ ((n - 1) / 2) / 2 ^ n * (Nat.fib (n + 1) : ℚ)
        else 5 ^ ((n - 2) / 2) / 2 ^ n * (lucasNumber (n + 1) : ℚ)) ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-4 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) - 1 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) - 1)) else 0) =
      (if Odd n then 2 ^ ((n + 1) / 2) * (pellNumber (n - 1) : ℚ)
        else 2 ^ ((n - 2) / 2) * (pellLucas (n - 1) : ℚ)) ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-1 / 2 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 1 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 1)) else 0) =
      (if Odd n then (pellNumber (n + 1) : ℚ) / 2 ^ ((3 * n + 1) / 2)
        else (pellLucas (n + 1) : ℚ) / 2 ^ ((3 * n + 4) / 2)) ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (1 / 4 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 2 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 2)) else 0) =
      (Nat.fib (n + 3) : ℚ) / 2 ^ (3 * n) ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-1 / 8 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) + 3 : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ) + 3)) else 0) =
      (Nat.fib (2 * n + 4) : ℚ) / 2 ^ (3 * n + 2) ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (1 / 4 : ℚ) else
          ((2 * ((i : ℕ) + 1 - (j : ℕ)) + 1 : ℕ) : ℚ) / 2 ^ (2 * ((i : ℕ) + 1 - (j : ℕ)) + 1))
        else 0) =
      (Nat.fib (3 * n + 1) : ℚ) / 2 ^ (4 * n - 1) ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (1 / 4 : ℚ) else
          ((2 * ((i : ℕ) + 1 - (j : ℕ)) + 3 : ℕ) : ℚ) / 2 ^ (2 * ((i : ℕ) + 1 - (j : ℕ)) + 3))
        else 0) =
      (lucasU ⟨1, -2, by decide⟩ (n + 3) : ℚ) / 2 ^ (5 * n) ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-2 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ))) else 0) =
      (lucasU ⟨1, -2, by decide⟩ (2 * n) : ℚ) / 2 ^ n ∧
    Matrix.det (fun i j : Fin n => if (j : ℕ) ≤ (i : ℕ) + 1 then
        (if (i : ℕ) + 1 - (j : ℕ) = 0 then (-1 / 4 : ℚ) else
          (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℚ) / 2 ^ ((i : ℕ) + 1 - (j : ℕ))) else 0) =
      (pellNumber (2 * n) : ℚ) / 2 ^ (3 * n - 1) :=
  ⟨det19 n hn, det20 n hn, det21 n hn, det22 n hn, det23 n hn, det24 n hn, det25 n hn,
    det26 n hn, det27 n hn⟩

end MetaMathlibExt
