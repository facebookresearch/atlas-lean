/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from the following developments:
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Sequences.lean
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Asymptotics.lean
- FormalizedPapers/NumberTheory/Apery1978/ZetaThreeIrrationality/Recurrence.lean
-/
module

public import MathlibExt.NumberTheory.ArithmeticFunction.BinomialPowerRealizability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.HigherOrderHarmonic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Positivity.Finset

/-!
# The Apéry sequences

The construction follows [Apéry, *Irrationalité de ζ(2) et ζ(3)*][apery] and
[Mahboubi and Sibut-Pinote, *A Formal Proof of the Irrationality of ζ(3)*][msp].

[apery]: https://www.numdam.org/item/AST_1979__61__11_0/
[msp]: https://doi.org/10.23638/LMCS-17(1:16)2021
-/

@[expose] public section

namespace Nat

/-- The Apéry number `Aₙ = ∑_{k=0}^n (n choose k)² (n+k choose k)²` for ζ(3),
the binomial-power sequence with both exponents equal to two. -/
abbrev aperyNumber : ℕ → ℕ := MetaMathlibExt.binomialPowerSeq 2 2

end Nat

namespace Apery.Internal

/-- Apéry summand `λ_{n,k} = C(n,k)²C(n+k,k)²`. -/
private noncomputable def binomialSummand (n k : ℕ) : ℝ :=
  ((n.choose k : ℕ) : ℝ) ^ 2 * (((n + k).choose k : ℕ) : ℝ) ^ 2

/-- Partial sums `zₙ = ∑_{1≤m≤n} 1/m³`. -/
private noncomputable def cubicPartialSum (n : ℕ) : ℝ := (higherHarmonic n 3 : ℝ)

/-- Summand of the double sum in `bₙ`: `(−1)^{m+1}λₙₖ/(2m³C(n,m)C(n+m,m))`. -/
private noncomputable def companionSummand (n k m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * binomialSummand n k
    / (2 * (m : ℝ) ^ 3 * (n.choose m : ℝ) * (((n + m).choose m : ℕ) : ℝ))


/-- The real form of the third-order harmonic number. -/
private theorem cubicPartialSum_eq_sum (n : ℕ) :
    cubicPartialSum n = ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 3 := by
  simp only [cubicPartialSum, higherHarmonic, Rat.cast_sum, Rat.cast_div, Rat.cast_one,
    Rat.cast_pow, Rat.cast_natCast]

private theorem binomialSummand_nonneg (n k : ℕ) : 0 ≤ binomialSummand n k := by
  unfold binomialSummand
  positivity

private theorem binomialSummand_zero (n : ℕ) : binomialSummand n 0 = 1 := by
  simp [binomialSummand]

end Apery.Internal

namespace Apery

/-- The real-valued sequence of Apéry numbers for ζ(3). -/
noncomputable def a (n : ℕ) : ℝ := (Nat.aperyNumber n : ℝ)

/-- The first Apéry sequence is the natural Apéry number cast to `ℝ`. -/
theorem a_eq_natCast (n : ℕ) : a n = (Nat.aperyNumber n : ℝ) := rfl

namespace Internal

/-- The first sequence as a sum of real-valued binomial terms. -/
private theorem a_eq_sum (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), binomialSummand n k := by
  simp only [a, Nat.aperyNumber, MetaMathlibExt.binomialPowerSeq, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, binomialSummand]

end Internal

open Internal

/-- Middle coefficient `C(n) = 34n³+51n²+27n+5`. -/
noncomputable def recurrenceCoeff (n : ℕ) : ℝ :=
  34 * (n : ℝ) ^ 3 + 51 * (n : ℝ) ^ 2 + 27 * (n : ℝ) + 5

/-- Apéry’s companion sequence for ζ(3). The ratios `b n / a n` are its rational approximants. -/
noncomputable def b (n : ℕ) : ℝ :=
  a n * (higherHarmonic n 3 : ℝ) +
    ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
      (-1 : ℝ) ^ (m + 1) * ((n.choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2)
        / (((2 : ℕ) : ℝ) * (m : ℝ) ^ 3 * (n.choose m : ℝ) * ((n + m).choose m : ℝ))

private theorem Internal.b_def (n : ℕ) :
    b n = a n * cubicPartialSum n +
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, companionSummand n k m := rfl

/-- Every Apéry number is at least one. -/
theorem one_le_a (n : ℕ) : 1 ≤ a n := by
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have hnn : ∀ k ∈ Finset.range (n + 1), 0 ≤ binomialSummand n k := fun k _ => binomialSummand_nonneg n k
  have h := Finset.single_le_sum hnn h0
  rw [a_eq_sum n]
  rw [← binomialSummand_zero n]
  exact h

/-- The first Apéry sequence is positive. -/
theorem a_pos (n : ℕ) : 0 < a n := lt_of_lt_of_le zero_lt_one (one_le_a n)

/-- The first Apéry sequence starts at one. -/
theorem a_zero : a 0 = 1 := by
  rw [a_eq_natCast]
  exact_mod_cast (show Nat.aperyNumber 0 = 1 by decide)

/-- The value of the first Apéry sequence at one is five. -/
theorem a_one : a 1 = 5 := by
  rw [a_eq_natCast]
  exact_mod_cast (show Nat.aperyNumber 1 = 5 by decide)

/-- The companion Apéry sequence starts at zero. -/
theorem b_zero : b 0 = 0 := by
  rw [b_def]
  rw [cubicPartialSum_eq_sum]
  rw [show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by norm_num)]
  simp

/-- The value of the companion Apéry sequence at one is six. -/
theorem b_one : b 1 = 6 := by
  have e1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hz : cubicPartialSum 1 = 1 := by
    rw [cubicPartialSum_eq_sum]
    rw [e1]
    simp
  have hb : (∑ k ∈ Finset.Icc 1 1, ∑ m ∈ Finset.Icc 1 k, companionSummand 1 k m) = 1 := by
    rw [e1, Finset.sum_singleton, e1, Finset.sum_singleton]
    unfold companionSummand binomialSummand
    have c1 : (1 : ℕ).choose 1 = 1 := by decide
    have c2 : (1 + 1 : ℕ).choose 1 = 2 := by decide
    rw [c1, c2]
    norm_num
  rw [b_def]
  rw [a_one, hz, hb]
  norm_num


private theorem lam_mono {n k : ℕ} : binomialSummand n k ≤ binomialSummand (n + 1) k := by
  unfold binomialSummand
  have h1 : ((n.choose k : ℕ) : ℝ) ≤ ((((n + 1).choose k : ℕ)) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)
  have h2 : ((((n + k).choose k : ℕ)) : ℝ) ≤ ((((n + 1 + k).choose k : ℕ)) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose k (by omega : n + k ≤ n + 1 + k)
  have h1nn : (0 : ℝ) ≤ ((n.choose k : ℕ) : ℝ) := by positivity
  have h2nn : (0 : ℝ) ≤ ((((n + k).choose k : ℕ)) : ℝ) := by positivity
  exact mul_le_mul (pow_le_pow_left₀ h1nn h1 2) (pow_le_pow_left₀ h2nn h2 2)
    (by positivity) (by positivity)

private theorem a_step_mono (n : ℕ) : a n ≤ a (n + 1) := by
  have hsub : Finset.range (n + 1)
      ⊆ Finset.range (n + 1 + 1) := Finset.range_subset_range.mpr (by omega)
  calc a n = ∑ k ∈ Finset.range (n + 1), binomialSummand n k := a_eq_sum n
    _ ≤ ∑ k ∈ Finset.range (n + 1), binomialSummand (n + 1) k :=
        Finset.sum_le_sum (fun k _ => lam_mono)
    _ ≤ ∑ k ∈ Finset.range (n + 1 + 1), binomialSummand (n + 1) k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x _ _ => binomialSummand_nonneg (n + 1) x)
    _ = a (n + 1) := (a_eq_sum (n + 1)).symm

/-- The first Apéry sequence is monotone. -/
theorem a_mono : Monotone a := monotone_nat_of_le_succ a_step_mono

end Apery
