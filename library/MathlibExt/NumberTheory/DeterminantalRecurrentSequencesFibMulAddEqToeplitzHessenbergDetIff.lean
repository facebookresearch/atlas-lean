/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

/-!
# Fibonacci subsequences represented by Toeplitz–Hessenberg determinants

For positive stride `ℓ`, the subsequence `F_{ℓ n + m}` has the prescribed determinant
representation for all positive `n` exactly when `(ℓ, m)` is `(1, 3)` or `(2, 0)`.
The determinant generating function and Catalan's identity identify its recurrence
coefficients. A numerical restriction on Fibonacci numbers gives the classification;
explicit parameters and the same recurrence give both representations.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Proposition 2
(`integers-2025-A97-prop-2`).
-/

namespace MetaMathlibExt

private lemma fib_step (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) :
    (Nat.fib (k + 2 * ℓ) : ℤ) =
      ((Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1)) * Nat.fib (k + ℓ) -
      (-1 : ℤ) ^ ℓ * Nat.fib k := by
  have hl : (ℓ : ℤ) - 1 = ((ℓ - 1 : ℕ) : ℤ) := by omega
  have h1 := Int.fib_add (ℓ : ℤ) (k : ℤ)
  have h2 := Int.fib_add ((ℓ : ℤ) + 1) (k : ℤ)
  have h3 := Int.fib_add (ℓ : ℤ) ((k : ℤ) + ℓ)
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq (ℓ : ℤ)
  simp only [hl, ← Nat.cast_add_one, ← Nat.cast_add, Int.fib_natCast,
    Int.natAbs_natCast] at h1 h2 h3 hc
  have hk : ℓ + k = k + ℓ := by omega
  have hk1 : ℓ + 1 + k = k + ℓ + 1 := by omega
  have hk2 : ℓ + (k + ℓ) = k + 2 * ℓ := by omega
  rw [hk] at h1
  have ht : ((ℓ + 1 : ℕ) : ℤ) - 1 = ℓ := by omega
  rw [ht, Int.fib_natCast, hk1] at h2
  rw [hk2] at h3
  linear_combination h3 + (Nat.fib ℓ : ℤ) * h2 - (Nat.fib (ℓ + 1) : ℤ) * h1 -
    (Nat.fib k : ℤ) * hc

private lemma fib_hankel (ℓ m : ℕ) :
    (Nat.fib (m + ℓ) : ℤ) ^ 2 - (Nat.fib m : ℤ) * Nat.fib (m + 2 * ℓ) =
      (-1 : ℤ) ^ m * (Nat.fib ℓ : ℤ) ^ 2 := by
  have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (m : ℤ) (ℓ : ℤ)
  have ht : (m : ℤ) + 2 * ℓ = ((m + 2 * ℓ : ℕ) : ℤ) := by simp
  simpa only [ht, ← Nat.cast_add, Int.fib_natCast, Int.natAbs_natCast] using h

open PowerSeries

private def u (a b c d : ℂ) (n : ℕ) : ℂ :=
  toeplitzHessenbergDet (fun p => if p = 0 then a else (b * (p : ℂ) + c) * d ^ p) n

private lemma u_equations (a b c d : ℂ) :
    u a b c d 1 = d * (b + c) ∧
    u a b c d 2 + d * (2 * a - b - c) * u a b c d 1 = a * c * d ^ 2 ∧
    ∀ k, u a b c d (k + 3) + d * (2 * a - b - c) * u a b c d (k + 2) +
      a * d ^ 2 * (a - c) * u a b c d (k + 1) = 0 := by
  have h := toeplitzHessenberg_det_linear_mul_pow_generatingFunction a b c d
  change mk (fun n => if n = 0 then 0 else u a b c d n) * _ = _ at h
  have hn : C d * X * (C (b + c) + C (a * c * d) * X) =
      C (d * (b + c)) * X + C (a * c * d ^ 2) * X ^ 2 := by
    simp only [map_mul, map_pow]
    ring
  rw [hn, mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc] at h
  have h1 := congrArg (coeff 1) h
  have h2 := congrArg (coeff 2) h
  constructor
  · simpa only [map_add, coeff_mk, coeff_succ_mul_X, coeff_mul_C,
      coeff_mul_X_pow', coeff_C, ite_true, ite_false, one_ne_zero, zero_mul,
      zero_add, mul_zero, add_zero, Nat.reduceSub, Nat.reduceLeDiff] using h1
  constructor
  · have he : u a b c d 2 + u a b c d 1 * (d * (2 * a - b - c)) =
        a * c * d ^ 2 := by
      simpa only [map_add, coeff_mk, coeff_succ_mul_X, coeff_mul_C,
        coeff_mul_X_pow', coeff_C, ite_true, ite_false, Nat.reduceEqDiff,
        zero_mul, zero_add, mul_zero, add_zero, Nat.reduceSub, Nat.reduceLeDiff] using h2
    simpa only [mul_comm (u a b c d 1)] using he
  intro k
  have hk := congrArg (coeff (k + 3)) h
  have he : u a b c d (k + 3) + u a b c d (k + 2) * (d * (2 * a - b - c)) +
      u a b c d (k + 1) * (a * d ^ 2 * (a - c)) = 0 := by
    simpa (disch := omega) only [map_add, coeff_mk, coeff_succ_mul_X, coeff_mul_C,
      coeff_mul_X_pow', coeff_C, ite_false, ite_true, zero_add, add_zero,
      show k + 3 - 2 = k + 1 by omega, show k + 3 ≠ 0 by omega,
      show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, show 2 ≤ k + 3 by omega] using hk
  simpa only [mul_comm (u a b c d (k + 2)), mul_comm (u a b c d (k + 1))] using he

private lemma fib_classify (ℓ m : ℕ) (hℓ : 1 ≤ ℓ)
    (h : ((Nat.fib (ℓ + m) : ℤ) -
        ((Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1))) ^ 2 =
      4 * (-1 : ℤ) ^ ℓ * (1 - Nat.fib m))
    (hne : (Nat.fib (ℓ + m) : ℤ) ≠
      (Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1)) :
    (ℓ = 1 ∧ m = 3) ∨ (ℓ = 2 ∧ m = 0) := by
  have hpos : (1 : ℤ) ≤ Nat.fib ℓ := by
    exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < ℓ)
  have hprev : (0 : ℤ) ≤ Nat.fib (ℓ - 1) := by positivity
  have hnext : (Nat.fib (ℓ + 1) : ℤ) = Nat.fib (ℓ - 1) + Nat.fib ℓ := by
    exact_mod_cast Nat.fib_add_one (by omega : ℓ ≠ 0)
  have hadd : (Nat.fib (ℓ + m) : ℤ) =
      (Nat.fib (ℓ - 1) : ℤ) * Nat.fib m + (Nat.fib ℓ : ℤ) * Nat.fib (m + 1) := by
    have ha := Nat.fib_add (ℓ - 1) m
    have he : ℓ - 1 + m + 1 = ℓ + m := by omega
    rw [he, Nat.sub_add_cancel hℓ] at ha
    exact_mod_cast ha
  have hm : m ≤ 3 := by
    by_contra hm
    have hm4 : 4 ≤ m := by omega
    have hp : (3 : ℤ) ≤ Nat.fib m := by
      have hp := Nat.fib_mono hm4
      norm_num [Nat.fib_add_two] at hp
      exact_mod_cast hp
    have hq : (Nat.fib m : ℤ) + 1 ≤ Nat.fib (m + 1) := by
      exact_mod_cast Nat.fib_lt_fib_succ (by omega : 2 ≤ m)
    have hd : (Nat.fib m : ℤ) ≤ (Nat.fib (ℓ + m) : ℤ) -
        ((Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpos) (by omega :
          (0 : ℤ) ≤ (Nat.fib (m + 1) : ℤ) - 1),
        mul_nonneg hprev (by omega : (0 : ℤ) ≤ (Nat.fib m : ℤ) - 2)]
    rcases neg_one_pow_eq_or (ℤ) ℓ with hs | hs <;> rw [hs] at h <;> nlinarith [sq_nonneg
      ((Nat.fib (ℓ + m) : ℤ) - ((Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1)) - Nat.fib m)]
  interval_cases m
  · norm_num [Nat.fib_add_two] at h hadd
    have hf : Nat.fib (ℓ - 1) = 1 := by
      rcases neg_one_pow_eq_or (ℤ) ℓ with hs | hs <;> rw [hs] at h <;>
        nlinarith [sq_nonneg ((Nat.fib (ℓ - 1) : ℤ) - 1)]
    have hl : ℓ ≤ 3 := by
      by_contra hl
      have hh := Nat.fib_mono (show 3 ≤ ℓ - 1 by omega)
      norm_num [hf, Nat.fib_add_two] at hh
    interval_cases ℓ <;> norm_num [Nat.fib_add_two] at *
  · exfalso
    apply hne
    have he : ((Nat.fib (ℓ + 1) : ℤ) -
        ((Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1))) ^ 2 = 0 := by
      simpa only [Nat.fib_one, Nat.cast_one, sub_self, mul_zero] using h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · exfalso
    apply hne
    have he : ((Nat.fib (ℓ + 2) : ℤ) -
        ((Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1))) ^ 2 = 0 := by
      simpa only [Nat.fib_two, Nat.cast_one, sub_self, mul_zero] using h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · norm_num [Nat.fib_add_two] at hadd h
    have hf : Nat.fib ℓ = 1 := by
      rcases neg_one_pow_eq_or (ℤ) ℓ with hs | hs <;> rw [hs] at h <;>
        nlinarith [sq_nonneg ((Nat.fib ℓ : ℤ) - 1)]
    have hl : ℓ ≤ 2 := by
      by_contra hl
      have hh := Nat.fib_mono (show 3 ≤ ℓ by omega)
      norm_num [hf, Nat.fib_add_two] at hh
    interval_cases ℓ <;> norm_num [Nat.fib_add_two] at *

private lemma fib_subsequence_step (ℓ m n : ℕ) (hℓ : 1 ≤ ℓ) :
    (Nat.fib (ℓ * (n + 2) + m) : ℂ) =
      ((Nat.fib (ℓ - 1) : ℂ) + Nat.fib (ℓ + 1)) * Nat.fib (ℓ * (n + 1) + m) -
      (-1 : ℂ) ^ ℓ * Nat.fib (ℓ * n + m) := by
  have hstep : (Nat.fib (ℓ * n + m + 2 * ℓ) : ℂ) =
      ((Nat.fib (ℓ - 1) : ℂ) + Nat.fib (ℓ + 1)) * (Nat.fib (ℓ * n + m + ℓ) : ℂ) -
      (-1 : ℂ) ^ ℓ * (Nat.fib (ℓ * n + m) : ℂ) := by
    exact_mod_cast fib_step ℓ (ℓ * n + m) hℓ
  have e1 : ℓ * n + m + 2 * ℓ = ℓ * (n + 2) + m := by ring
  have e2 : ℓ * n + m + ℓ = ℓ * (n + 1) + m := by ring
  simpa only [e1, e2] using hstep

private lemma det_condition (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (a b c d : ℂ)
    (hu : ∀ n : ℕ, 1 ≤ n → (Nat.fib (ℓ * n + m) : ℂ) = u a b c d n) :
    ((Nat.fib (ℓ + m) : ℤ) -
        ((Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1))) ^ 2 =
      4 * (-1 : ℤ) ^ ℓ * (1 - Nat.fib m) ∧
    (Nat.fib (ℓ + m) : ℤ) ≠ (Nat.fib (ℓ - 1) : ℤ) + Nat.fib (ℓ + 1) := by
  let f (n : ℕ) : ℂ := Nat.fib (ℓ * n + m)
  let L : ℂ := (Nat.fib (ℓ - 1) : ℂ) + Nat.fib (ℓ + 1)
  let s : ℂ := (-1) ^ ℓ
  let P : ℂ := d * (2 * a - b - c)
  let Q : ℂ := a * d ^ 2 * (a - c)
  have hr (n : ℕ) : f (n + 2) = L * f (n + 1) - s * f n :=
    fib_subsequence_step ℓ m n hℓ
  have hh : f 2 ^ 2 - f 1 * f 3 = (-1 : ℂ) ^ (ℓ + m) * (Nat.fib ℓ : ℂ) ^ 2 := by
    have hc : (Nat.fib (ℓ + m + ℓ) : ℂ) ^ 2 -
        (Nat.fib (ℓ + m) : ℂ) * Nat.fib (ℓ + m + 2 * ℓ) =
        (-1 : ℂ) ^ (ℓ + m) * (Nat.fib ℓ : ℂ) ^ 2 := by
      exact_mod_cast fib_hankel ℓ (ℓ + m)
    simpa only [f, Nat.mul_succ, mul_zero, two_mul, zero_add, add_zero,
      add_comm, add_left_comm, add_assoc] using hc
  have hh0 : f 2 ^ 2 - f 1 * f 3 ≠ 0 := by
    rw [hh]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    apply pow_ne_zero
    exact_mod_cast (Nat.fib_pos.mpr (by omega : 0 < ℓ)).ne'
  obtain ⟨h1, h2, hd⟩ := u_equations a b c d
  have hd1 : f 1 = d * (b + c) := (hu 1 (by omega)).trans h1
  have hd2 : f 2 + P * f 1 = a * c * d ^ 2 := by
    simpa only [f, hu 1 (by omega), hu 2 (by omega), P] using h2
  have hd3 : f 3 + P * f 2 + Q * f 1 = 0 := by
    simpa only [f, hu 1 (by omega), hu 2 (by omega), hu 3 (by omega), P, Q] using hd 0
  have hd4 : f 4 + P * f 3 + Q * f 2 = 0 := by
    simpa only [f, hu 2 (by omega), hu 3 (by omega), hu 4 (by omega), P, Q] using hd 1
  have he1 : (P + L) * f 2 + (Q - s) * f 1 = 0 := by
    linear_combination hd3 - hr 1
  have he2 : (P + L) * f 3 + (Q - s) * f 2 = 0 := by
    linear_combination hd4 - hr 2
  have hP : P = -L := by
    have he : (P + L) * (f 2 ^ 2 - f 1 * f 3) = 0 := by
      linear_combination f 2 * he1 - f 1 * he2
    have he := (mul_eq_zero.mp he).resolve_right hh0
    linear_combination he
  have hQ : Q = s := by
    have he : (Q - s) * (f 2 ^ 2 - f 1 * f 3) = 0 := by
      linear_combination f 2 * he2 - f 3 * he1
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hh0)
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hA : 2 * (a * d) = f 1 - L := by
    dsimp only [P] at hP
    linear_combination hP - hd1
  have hAC : a * c * d ^ 2 = -s * f 0 := by
    linear_combination -hd2 + hr 0 + f 1 * hP
  have hsq : (f 1 - L) ^ 2 = 4 * s * (1 - f 0) := by
    dsimp only [Q] at hQ
    linear_combination -(f 1 - L + 2 * (a * d)) * hA + 4 * hQ + 4 * hAC
  have hne : f 1 ≠ L := by
    intro he
    have had : a * d = 0 := by rw [he] at hA; linear_combination hA / 2
    apply hs
    rw [← hQ]
    change a * d ^ 2 * (a - c) = 0
    calc
      a * d ^ 2 * (a - c) = (a * d) * (d * (a - c)) := by ring
      _ = 0 := by rw [had, zero_mul]
  constructor
  · dsimp only [f, L, s] at hsq
    norm_num only [mul_one, mul_zero, zero_add] at hsq
    exact_mod_cast hsq
  · intro he
    apply hne
    dsimp only [f, L]
    norm_num only [mul_one]
    exact_mod_cast he

private lemma u_fib (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (a b c d : ℂ)
    (hseed : d * (b + c) = (Nat.fib (ℓ + m) : ℂ))
    (hnum : a * c * d ^ 2 = -(-1 : ℂ) ^ ℓ * Nat.fib m)
    (hlin : d * (2 * a - b - c) =
      -((Nat.fib (ℓ - 1) : ℂ) + Nat.fib (ℓ + 1)))
    (hquad : a * d ^ 2 * (a - c) = (-1 : ℂ) ^ ℓ) :
    ∀ n : ℕ, 1 ≤ n → (Nat.fib (ℓ * n + m) : ℂ) = u a b c d n := by
  let f (n : ℕ) : ℂ := Nat.fib (ℓ * n + m)
  let L : ℂ := (Nat.fib (ℓ - 1) : ℂ) + Nat.fib (ℓ + 1)
  let s : ℂ := (-1) ^ ℓ
  obtain ⟨h1, h2, hd⟩ := u_equations a b c d
  have hseed1 : u a b c d 1 = f 1 := by
    simpa only [f, mul_one] using h1.trans hseed
  have hseed2 : u a b c d 2 = f 2 := by
    have hf := fib_subsequence_step ℓ m 0 hℓ
    rw [hlin] at h2
    change f 2 = L * f 1 - s * f 0 at hf
    have hnum0 : a * c * d ^ 2 = -s * f 0 := by
      simpa only [f, s, mul_zero, zero_add] using hnum
    linear_combination h2 - hf + L * hseed1 + hnum0
  have hall (k : ℕ) : u a b c d (k + 1) = f (k + 1) := by
    induction k using Nat.twoStepInduction with
    | zero => exact hseed1
    | one => exact hseed2
    | more k ih1 ih2 =>
      have hf := fib_subsequence_step ℓ m (k + 1) hℓ
      have he := hd k
      rw [hlin, hquad, ih1, ih2] at he
      change f (k + 3) = L * f (k + 2) - s * f (k + 1) at hf
      change u a b c d (k + 3) = f (k + 3)
      linear_combination he - hf
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (hall k).symm

@[expose] public section

/-- **Fibonacci subsequences $F_{\ell n + m}$ that are Toeplitz–Hessenberg determinants.** For
complex numbers $a, b, c, d$ and $n \ge 1$, let $u_n(a, b, c, d)$ be the determinant of the
$n \times n$ matrix whose entry in row $i$ and column $j$ is $a$ if $j = i + 1$, is
$(bp + c) d^p$ with $p = i - j + 1$ if $j \le i$, and is $0$ if $j > i + 1$. Let $F_k$ be the
Fibonacci numbers and let $\ell \ge 1$ and $m \ge 0$ be integers. There are complex numbers
$a, b, c, d$ with $F_{\ell n + m} = u_n(a, b, c, d)$ for every $n \ge 1$ if and only if
$(\ell, m) = (1, 3)$ or $(\ell, m) = (2, 0)$, that is, exactly for the sequences $F_{n+3}$ and
$F_{2n}$.

In the source's terms, $F_{n+3}$ and $F_{2n}$ are the only good sequences among the
$F_{\ell n + m}$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Proposition 2
(`integers-2025-A97-prop-2`). -/
public theorem fib_mul_add_eq_toeplitzHessenberg_det_iff (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) :
    (∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      (Nat.fib (ℓ * n + m) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0)) ↔
      (ℓ = 1 ∧ m = 3) ∨ (ℓ = 2 ∧ m = 0)
    := by
  constructor
  · rintro ⟨a, b, c, d, hu⟩
    change ∀ n : ℕ, 1 ≤ n → (Nat.fib (ℓ * n + m) : ℂ) = u a b c d n at hu
    obtain ⟨he, hne⟩ := det_condition ℓ m hℓ a b c d hu
    exact fib_classify ℓ m hℓ he hne
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨1, 1, 2, 1, ?_⟩
      change ∀ n : ℕ, 1 ≤ n → (Nat.fib (1 * n + 3) : ℂ) = u 1 1 2 1 n
      apply u_fib 1 3 (by omega) <;> norm_num [Nat.fib_add_two]
    · refine ⟨-1, 1, 0, 1, ?_⟩
      change ∀ n : ℕ, 1 ≤ n → (Nat.fib (2 * n + 0) : ℂ) = u (-1) 1 0 1 n
      apply u_fib 2 0 (by omega) <;> norm_num [Nat.fib_add_two]

end

end MetaMathlibExt
