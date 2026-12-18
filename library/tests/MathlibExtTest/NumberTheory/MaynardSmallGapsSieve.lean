/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MaynardSieve.CoprimeRemoval
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Quadratic
import MathlibExt.NumberTheory.MaynardSieve.Parameters
import MathlibExt.NumberTheory.MaynardSieve.Profile.Marginal
import MathlibExt.NumberTheory.MaynardSieve.QuadraticFormS1
import MathlibExt.NumberTheory.MaynardSieve.ShiftDiscrepancy
import MathlibExt.NumberTheory.MaynardSieve.SieveSums
import MathlibExt.NumberTheory.MaynardSieve.Weights
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Tests for the definitions of Maynard's sieve
-/

namespace MathlibExtTest.NumberTheory.MaynardSmallGapsSieve

open Finset MathlibExt.NumberTheory.MaynardSieve

-- `sieveG` is the product over the distinct prime factors, so it agrees with Maynard's
-- completely multiplicative `g` on squarefree arguments; elsewhere the two may differ
-- (`g(25) = 9`) or agree (`g(9) = 1`).
example : sieveG 15 = 3 := by
  rw [sieveG, show (15 : ℕ) = 3 * 5 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  norm_num

example : sieveG 25 = 3 := by
  rw [sieveG, show (25 : ℕ) = 5 ^ 2 by rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_five]
  norm_num

example : sieveG 9 = 1 := by
  rw [sieveG, show (9 : ℕ) = 3 ^ 2 by rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  norm_num

-- Even arguments: `sieveG 2 = 0`, and Lean's `x / 0 = 0` makes even terms of the `sieveG` sums
-- vanish.
example : sieveG 2 = 0 := by
  rw [sieveG, Nat.prime_two.primeFactors]
  norm_num

example : sumInvGSq 2 = 1 := by
  rw [sumInvGSq, show Icc 1 2 = {1, 2} by decide]
  simp [sieveG, Nat.prime_two.primeFactors]

example : sumInvGSqTail 2 1 = 0 := by
  rw [sumInvGSqTail, Finset.sum_filter, show Icc 2 2 = {2} by decide]
  simp [sieveG, Nat.prime_two.primeFactors]

example : sumInvGCoprime 2 1 = 1 := by
  rw [sumInvGCoprime, show ({u ∈ Icc 1 2 | Nat.Coprime u 1} : Finset ℕ) = {1, 2} by decide]
  simp [sieveG, Nat.prime_two.primeFactors]

example : (sieveBox 2 3).card = 9 := by
  simp [sieveBox, Fintype.card_piFinset]

example : (pairBox 2 2).card = 16 := by
  simp [pairBox, Fintype.card_piFinset]

-- The zero family is supported, and Maynard's `λ_d` and `y_r^{(m)}` in one dimension.
example (M W : ℕ) : IsSieveSupported M W (fun _ : Fin 2 → ℕ => (0 : ℝ)) :=
  fun _ h => absurd rfl h

example : sieveLambda 1 (fun _ : Fin 1 → ℕ => 1) ![1] = 1 := by
  rw [sieveLambda, show ({r ∈ sieveBox 1 1 | ∀ i, (![1] : Fin 1 → ℕ) i ∣ r i} :
    Finset (Fin 1 → ℕ)) = {![1]} by decide]
  simp

example : sieveYm 1 0 (fun _ : Fin 1 → ℕ => 1) ![1] = 1 := by
  have hb : sieveBox 1 1 = {![1]} := by decide
  simp [sieveYm, sieveLambda, sieveG, hb, Finset.filter_singleton]

-- The one-dimensional sums of the diagonalisation.
example : sumInvTotient 2 = 2 := by
  rw [sumInvTotient, show Icc 1 2 = {1, 2} by decide]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two]
  norm_num

example : sumInvTotientCoprime 3 2 = 3 / 2 := by
  rw [sumInvTotientCoprime, show ({u ∈ Icc 1 3 | Nat.Coprime u 2} : Finset ℕ) = {1, 3} by
    decide]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_three, Nat.totient_prime Nat.prime_three]
  norm_num

example : sumInvGCoprime 3 2 = 2 := by
  rw [sumInvGCoprime, show ({u ∈ Icc 1 3 | Nat.Coprime u 2} : Finset ℕ) = {1, 3} by decide]
  simp [sieveG, Nat.prime_three.primeFactors,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

example : sumInvTotientSq 2 = 2 := by
  rw [sumInvTotientSq, show Icc 1 2 = {1, 2} by decide]
  simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_prime Nat.prime_two]
  norm_num

example : sumInvTotientSqTail 3 2 = 1 / 4 := by
  rw [sumInvTotientSqTail, Finset.sum_filter, show Icc 2 3 = {2, 3} by decide]
  simp [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three, Nat.totient_prime Nat.prime_three]
  norm_num

-- `g(2) = 0`, and Lean's `1 / 0 = 0` drops `s = 2` from the sum.
example : sumInvGSq 3 = 2 := by
  rw [sumInvGSq, show Icc 1 3 = {1, 2, 3} by decide]
  simp [sieveG, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

example : sumInvGSqTail 3 2 = 1 := by
  rw [sumInvGSqTail, Finset.sum_filter, show Icc 2 3 = {2, 3} by decide]
  simp [sieveG, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
    ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  norm_num

-- The auxiliary matrix of the quadratic forms.
example (h : ℕ → ℝ) : pairWeight (k := 2) h (0, 0) 6 = h 6 := by
  simp [pairWeight]

example (h : ℕ → ℝ) : pairWeight (k := 2) h (0, 1) 2 = -1 := by
  simp [pairWeight, ArithmeticFunction.moebius_apply_prime Nat.prime_two]

example : rowLcm (k := 2) (fun p => if p = (0, 1) then 4 else 6) 0 = 12 := by decide

example : colLcm (k := 2) (fun p => if p = (0, 1) then 4 else 6) 0 = 6 := by decide

-- The parameters: `D₀(1) = max(h₀, 2)` since `log log 1 = 0`, and `L(0) = (θ/2 - δ) log 3`.
example : sieveD 7 1 = 7 := by simp [sieveD]

example : sieveL 1 0 0 = Real.log 3 / 2 := by
  norm_num [sieveL]
  ring

example : sieveLevel 1 (1 / 2) 5 = 1 := by simp [sieveLevel, sieveL]

example (N : ℕ) : sieveNorm 0 1 0 0 N = N / primorial (sieveD 0 N) := by simp [sieveNorm]

example (k : ℕ) (θ δ : ℝ) (h₀ N : ℕ) : sieveCoeff k (fun _ => 0) θ δ h₀ N = fun _ => 0 := by
  funext d
  simp [sieveCoeff, sieveLambda, maynardY]

-- Inserting a coordinate and integrating it out.
example : insertCoord (k := 2) 0 (fun _ => 5) 7 = ![7, 5] := by
  funext i
  fin_cases i <;> simp [insertCoord]

example (m : Fin 3) (c : ℝ) (s : {i // i ≠ m} → ℝ) : maynardMarginal m (fun _ => c) s = c := by
  simp [maynardMarginal]

-- Maynard's `y_r = F(log r / L)` on its support, and `0` off it.
example (F : (Fin 1 → ℝ) → ℝ) (L : ℝ) :
    maynardY 1 F L 3 2 ![3] = F fun _ => Real.log 3 / L := by
  rw [maynardY, ite_eq_left ⟨by decide, by simpa using Nat.prime_three.squarefree,
    by norm_num, by simp⟩]
  simp

example (F : (Fin 1 → ℝ) → ℝ) (L : ℝ) : maynardY 1 F L 3 2 ![4] = 0 := by
  rw [maynardY, ite_eq_right fun h => absurd h.2.2.2 (by simp)]

-- The squarefree, coprime weight.
example : sfWeight 2 (fun _ => 1) 3 = 1 := by
  rw [sfWeight, ite_eq_left ⟨Nat.prime_three.squarefree, by norm_num⟩]

example : sfWeight 2 (fun _ => 1) 9 = 0 := by
  rw [sfWeight, ite_eq_right fun h => ?_]
  rw [show (9 : ℕ) = 3 ^ 2 by rfl, Nat.squarefree_pow_iff (by norm_num) (by norm_num)] at h
  exact absurd h.1.2 (by norm_num)

-- Shifted discrepancy: with `N = 2`, `h = 0`, `q = 3`, `a = 2`, the progression sum is
-- `Λ(2) = log 2` and the coprime-class average is `log 2 / φ(3)`, so they differ.
example : shiftDisc 2 0 3 2 = Real.log 2 / 2 := by
  rw [shiftDisc, show ({n ∈ Ico 2 (2 * 2) | (n + 0) % 3 = 2 % 3} : Finset ℕ) = {2} by decide,
    show ({n ∈ Ico 2 (2 * 2) | Nat.Coprime (n + 0) 3} : Finset ℕ) = {2} by decide]
  simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
    Nat.totient_prime Nat.prime_three]
  ring

example : Real.log 2 / 2 ≤ shiftDiscMax 2 0 3 := by
  have h : shiftDisc 2 0 3 2 = Real.log 2 / 2 := by
    rw [shiftDisc, show ({n ∈ Ico 2 (2 * 2) | (n + 0) % 3 = 2 % 3} : Finset ℕ) = {2} by decide,
      show ({n ∈ Ico 2 (2 * 2) | Nat.Coprime (n + 0) 3} : Finset ℕ) = {2} by decide]
    simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
      Nat.totient_prime Nat.prime_three]
    ring
  have hle := le_ciSup (Set.finite_range fun a : {a : Fin 3 // Nat.Coprime a 3} =>
    |shiftDisc 2 0 3 a|).bddAbove ⟨2, by decide⟩
  simp only at hle
  rw [show ((2 : Fin 3) : ℕ) = 2 from rfl, h,
    abs_of_nonneg (by positivity)] at hle
  exact hle

-- Maynard's sieve weight with one shift `h = 0`, `λ_{(1)} = 2` and `λ_{(2)} = 3` on the box
-- `[1, 2]`: at `n = 4 ≡ 0 (mod 2)` both divisors count, at `n = 5 ≡ 1 (mod 2)` only `d = 1`,
-- and at `n = 3 ≢ 0 (mod 2)` the weight vanishes.
example : sieveWeight 2 2 0 (fun _ : Fin 1 => 0) (fun d => if d 0 = 1 then 2 else 3) 4 = 25 := by
  rw [sieveWeight, ite_eq_left (by decide), sieveSum,
    show ({d ∈ sieveBox 1 2 | ∀ i, d i ∣ 4 + (fun _ : Fin 1 => 0) i} : Finset (Fin 1 → ℕ)) =
      {![1], ![2]} by decide, Finset.sum_pair (by decide)]
  norm_num

example : sieveWeight 2 2 1 (fun _ : Fin 1 => 0) (fun d => if d 0 = 1 then 2 else 3) 5 = 4 := by
  rw [sieveWeight, ite_eq_left (by decide), sieveSum,
    show ({d ∈ sieveBox 1 2 | ∀ i, d i ∣ 5 + (fun _ : Fin 1 => 0) i} : Finset (Fin 1 → ℕ)) =
      {![1]} by decide]
  norm_num

example : sieveWeight 2 2 0 (fun _ : Fin 1 => 0) (fun d => if d 0 = 1 then 2 else 3) 3 = 0 := by
  rw [sieveWeight, ite_eq_right (by decide)]

example (n : ℕ) :
    0 ≤ sieveWeight 2 2 0 (fun _ : Fin 1 => 0) (fun d => if d 0 = 1 then 2 else -3) n :=
  sieveWeight_nonneg _ _ _ _ _ _

-- The quadratic forms in one dimension, with `λ_{(1)} = 1`.
example : sieveQ₁ 1 1 (fun _ => 1) = 1 := by
  rw [sieveQ₁, show sieveBox 1 1 = {![1]} by decide]
  simp

example : sieveQ₂ 1 1 0 (fun _ => 1) = 1 := by
  have hb : sieveBox 1 1 = {![1]} := by decide
  simp [sieveQ₂, hb, Finset.filter_singleton]

end MathlibExtTest.NumberTheory.MaynardSmallGapsSieve
