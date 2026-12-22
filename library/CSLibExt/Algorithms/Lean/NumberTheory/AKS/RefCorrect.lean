/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.RefCorrect.Basic
public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.RefCorrect.Poly
public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.RefCorrect.Root
import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Modulus

/-!
# The arithmetic AKS test computes the AKS test

`aksRef`, which works with natural numbers only, agrees with `aksTest`: the perfect-power test,
the modulus search and the small-factor test agree branch by branch
(`RefCorrect/Root.lean`, `RefCorrect/Basic.lean`), and in the last branch each packed congruence
test decides the corresponding AKS congruence (`RefCorrect/Poly.lean`), since every
$a \le$ `congBound n r` satisfies $a + 1 < 2^w$ for the coefficient width $w$ = `width n r`.
-/

public section

namespace Cslib.Algorithms.Lean.AKS.Ref

private theorem width_bounds {n r a : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) (ha : a ≤ congBound n r) :
    r * ((n - 1) * (n - 1)) < 2 ^ width n r ∧ n ≤ 2 ^ width n r ∧ a + 1 < 2 ^ width n r := by
  have hA := Nat.lt_size_self n
  have hB := Nat.lt_size_self r
  have hL := Nat.lt_two_pow_self (n := Nat.size n)
  have hsq := Nat.sqrt_le_self (r * Nat.size n ^ 2)
  have hw : 2 ^ width n r = 2 ^ Nat.size n * 2 ^ Nat.size n * 2 ^ Nat.size r * 2 := by
    rw [width, pow_succ, pow_add, two_mul, pow_add]
  rw [congBound] at ha
  rw [hw]
  set A := 2 ^ Nat.size n
  set B := 2 ^ Nat.size r
  set L := Nat.size n
  have h1 : r * ((n - 1) * (n - 1)) < A * A * B := by
    have : (n - 1) * (n - 1) < A * A := Nat.mul_self_lt_mul_self (by omega)
    calc r * ((n - 1) * (n - 1)) ≤ r * (A * A) := Nat.mul_le_mul_left _ this.le
      _ < B * (A * A) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
      _ = A * A * B := by ring
  have h2 : r * L ^ 2 < A * A * B := by
    have : L ^ 2 < A * A := by rw [sq]; exact Nat.mul_self_lt_mul_self hL
    calc r * L ^ 2 ≤ r * (A * A) := Nat.mul_le_mul_left _ this.le
      _ < B * (A * A) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
      _ = A * A * B := by ring
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hAAB : 2 ≤ A * A * B := by nlinarith
  refine ⟨by omega, ?_, by omega⟩
  nlinarith

/-- **The arithmetic AKS test agrees with the AKS test.** For every natural number $n$, the AKS
primality test run in natural-number arithmetic, with packed polynomials, returns the same answer as
the AKS test stated with polynomials over $\mathbb{Z}/n\mathbb{Z}$.

Source: derived here, for the algorithm of [M. Agrawal, N. Kayal and N. Saxena, *PRIMES is in P*
(p. 784)][agrawal2004primes]. -/
theorem aksRef_eq_aksTest (n : ℕ) : aksRef n = aksTest n := by
  rw [Bool.eq_iff_iff, aksRef, aksTest, aksRRef_eq_aksR]
  by_cases h2 : n < 2
  · simp [h2]
  have hn : 2 ≤ n := by omega
  have : Fact (1 < n) := ⟨by omega⟩
  have hr : 2 ≤ aksR n := two_le_aksR n
  simp only [h2, ite_false, decide_eq_true hn, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs with h3 h4 h5
  · simp only [false_iff]
    exact fun h => h.1.1 ((perfectPowerRef_eq_true_iff n hn).1 h3)
  · simp only [false_iff]
    exact fun h => h.1.2 ((smallFactorRef_eq_true_iff _ _).1 h4)
  · simp only [true_iff]
    exact ⟨⟨fun h => h3 ((perfectPowerRef_eq_true_iff n hn).2 h),
      fun h => h4 ((smallFactorRef_eq_true_iff _ _).2 h)⟩, Or.inl h5⟩
  · simp only [List.all_eq_true, List.mem_range'_1, Finset.mem_Icc]
    have hpp : ¬IsPerfectPower n := fun h => h3 ((perfectPowerRef_eq_true_iff n hn).2 h)
    have hsf : ¬HasSmallFactor n (aksR n) := fun h => h4 ((smallFactorRef_eq_true_iff _ _).2 h)
    simp only [hpp, hsf, not_false_eq_true, and_self, h5, false_or, true_and]
    refine forall_congr' fun a => ⟨fun h ha => ?_, fun h ha => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := width_bounds hn hr ha.2
      exact (polyCheckRef_eq_true_iff hr b1 b2 b3).1 (h ⟨ha.1, by omega⟩)
    · obtain ⟨b1, b2, b3⟩ := width_bounds hn hr (show a ≤ congBound n (aksR n) by omega)
      exact (polyCheckRef_eq_true_iff hr b1 b2 b3).2 (h ⟨ha.1, by omega⟩)

end Cslib.Algorithms.Lean.AKS.Ref
