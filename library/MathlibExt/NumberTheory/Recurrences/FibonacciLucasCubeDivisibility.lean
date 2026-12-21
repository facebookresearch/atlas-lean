/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
import MathlibExt.NumberTheory.Recurrences.LucasCompanionIdentity
import MathlibExt.NumberTheory.Recurrences.SubsequenceSecondOrderRecurrence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Divisibility by a Fibonacci cube

The stride-`k` Fibonacci and Lucas numbers satisfy a common Lucas recurrence. Its
characteristic discriminant controls the change between consecutive odd companion terms, and
thus the linear combination in the divisibility statement.
-/

namespace MetaMathlibExt

private theorem oddCompanionStep (P : LucasSequenceParams) (n : ℕ) :
    P.p ^ 2 - 4 * P.q ∣ lucasV P (2 * (n + 1) + 1) - P.q * lucasV P (2 * n + 1) := by
  induction n with
  | zero =>
    refine ⟨P.p, ?_⟩
    change lucasV P 3 - P.q * lucasV P 1 = (P.p ^ 2 - 4 * P.q) * P.p
    simp only [lucasV]
    ring
  | succ n ih =>
    rcases ih with ⟨z, hz⟩
    have h := (subsequence_secondOrderRecurrence P (lucasV P) (fun _ => rfl) 2 1
      (by decide)).1 n
    have h₂ : lucasV P 2 = P.p ^ 2 - 2 * P.q := by
      simp only [lucasV]
      ring
    rw [h₂] at h
    refine ⟨lucasV P (2 * (n + 1) + 1) + P.q * z, ?_⟩
    linear_combination h + P.q * hz

private theorem linearOddCompanionDvd (P : LucasSequenceParams) (n : ℕ) :
    P.p ^ 2 - 4 * P.q ∣ (n : ℤ) * lucasV P (2 * n + 1) - P.q * lucasU P (2 * n) := by
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    rcases ih with ⟨x, hx⟩
    rcases oddCompanionStep P n with ⟨y, hy⟩
    have hv := lucasV_eq_lucasU_succ_sub P (n := 2 * n + 1) (by omega)
    rw [show 2 * n + 1 - 1 = 2 * n by omega,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega] at hv
    refine ⟨(n + 1 : ℤ) * y + P.q * x, ?_⟩
    rw [Nat.cast_succ]
    linear_combination (n + 1 : ℤ) * hy + P.q * hv + P.q * hx

/-- **Ten times a Fibonacci cube divides a Fibonacci–Lucas combination.** Let $F_m$ denote the
Fibonacci numbers and $L_m$ the Lucas numbers. For all natural numbers $k$ and $n$, the integer
$10 F_k^3$ divides $(2n+1) F_{2k} L_{(2n+1)k} - F_{(2n+1)k} L_k^2$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 6
(`jis-2024-24.6.2-prop-6`). -/
public theorem ten_mul_fib_cube_dvd (k n : ℕ) :
    10 * (Nat.fib k : ℤ) ^ 3 ∣
      (2 * n + 1) * (Nat.fib (2 * k) : ℤ) * (lucasNumber ((2 * n + 1) * k) : ℤ) -
        (Nat.fib ((2 * n + 1) * k) : ℤ) * (lucasNumber k : ℤ) ^ 2 := by
  by_cases hk : k = 0
  · subst k
    simp [lucasNumber]
  let A := fibonacciLucasParams
  let P : LucasSequenceParams := ⟨lucasV A k, A.q ^ k, pow_ne_zero _ A.q_ne_zero⟩
  have hF := subsequence_secondOrderRecurrence A (lucasU A) (lucasU_add_two A) k 0
    (Nat.pos_of_ne_zero hk)
  have hL := subsequence_secondOrderRecurrence A (lucasV A) (fun _ => rfl) k 0
    (Nat.pos_of_ne_zero hk)
  have hMulU (m : ℕ) : lucasU A (k * m) = lucasU A k * lucasU P m := by
    induction m using Nat.twoStepInduction with
    | zero => simp [lucasU]
    | one => simp [lucasU]
    | more m h₀ h₁ =>
      have h := hF.1 m
      simp only [Nat.add_zero] at h
      rw [h, h₁, h₀, lucasU_add_two]
      change P.p * (lucasU A k * lucasU P (m + 1)) - P.q * (lucasU A k * lucasU P m) = _
      ring
  have hMulV (m : ℕ) : lucasV A (k * m) = lucasV P m := by
    induction m using Nat.twoStepInduction with
    | zero => simp [lucasV]
    | one => simp [P, lucasV]
    | more m h₀ h₁ =>
      have h := hL.1 m
      simp only [Nat.add_zero] at h
      rw [h, h₁, h₀]
      rfl
  have hDisc : P.p ^ 2 - 4 * P.q = 5 * lucasU A k ^ 2 := by
    calc
      P.p ^ 2 - 4 * P.q = lucasU A k ^ 2 * (A.p ^ 2 - 4 * A.q) := hF.2
      _ = 5 * lucasU A k ^ 2 := by norm_num [A, fibonacciLucasParams]; ring
  have hv := lucasV_eq_lucasU_succ_sub P (n := 2 * n + 1) (by omega)
  rw [show 2 * n + 1 - 1 = 2 * n by omega] at hv
  have hComp : P.p * lucasU P (2 * n + 1) =
      lucasV P (2 * n + 1) + 2 * P.q * lucasU P (2 * n) := by
    rw [hv, show 2 * n + 1 + 1 = 2 * n + 2 by omega, lucasU_add_two]
    ring
  rcases linearOddCompanionDvd P n with ⟨z, hz⟩
  change 10 * (Nat.fib k : ℤ) ^ 3 ∣ _
  simp only [← lucasU_fibonacciLucasParams, ← lucasV_fibonacciLucasParams]
  rw [show 2 * k = k * 2 by omega, show (2 * n + 1) * k = k * (2 * n + 1) by ac_rfl,
    hMulU, hMulU, hMulV]
  rw [show lucasU P 2 = P.p by simp [lucasU]]
  change _ ∣ (2 * (n : ℤ) + 1) * (lucasU A k * P.p) * lucasV P (2 * n + 1) -
    (lucasU A k * lucasU P (2 * n + 1)) * P.p ^ 2
  refine ⟨P.p * z, ?_⟩
  linear_combination lucasU A k * P.p * (2 * hz - hComp) +
    2 * lucasU A k * P.p * z * hDisc

end MetaMathlibExt
