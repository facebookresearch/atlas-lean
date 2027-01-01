/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.CountingProductsOfPowers
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for counting products of powers

Compute the counts independently in finite integer boxes. The first example attains the real
bound; the second includes the endpoint $2^2 3^2=36$.
-/

namespace MathlibExtTest.QuasiMonteCarlo

open Finset _root_.QuasiMonteCarlo

-- A product bounds each factor, so integer logarithms give finite, computable search ranges.
private lemma count_in_box {k : ℕ} (b : Fin k → ℕ) (hb : ∀ i, 2 ≤ b i) (n : ℕ) :
    {j : Fin k → ℕ | (∀ i, 1 ≤ j i) ∧ ∏ i, b i ^ j i ≤ n}.ncard =
      ((Fintype.piFinset fun i ↦ Icc 1 (Nat.log (b i) n)).filter
        fun j ↦ ∏ i, b i ^ j i ≤ n).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, Fintype.mem_piFinset, mem_Icc]
  refine ⟨fun ⟨hj, hprod⟩ ↦ ⟨fun i ↦ ⟨hj i, ?_⟩, hprod⟩, fun ⟨hbox, hprod⟩ ↦
    ⟨fun i ↦ (hbox i).1, hprod⟩⟩
  exact Nat.le_log_of_pow_le (hb i) ((single_le_prod (f := fun t ↦ b t ^ j t)
    (fun t _ ↦ Nat.one_le_pow _ _ (by have hpos := hb t; omega)) (mem_univ i)).trans hprod)

/-- **Counting products of powers below a bound.** The single-base estimate is sharp for
$b_1=2$ and $n=8$: both sides are $3$. -/
public theorem binary_sharp :
    ({j : Fin 1 → ℕ | (∀ i, 1 ≤ j i) ∧ ∏ i, 2 ^ j i ≤ (8 : ℕ)}.ncard : ℝ) =
      Real.log 8 / Real.log 2 := by
  let b : Fin 1 → ℕ := fun _ ↦ 2
  have hb (i : Fin 1) : 2 ≤ b i := le_rfl
  apply le_antisymm
  · simpa [b] using ncard_prod_pow_le (k := 1) (by decide) b hb 8 (by decide)
  · change _ ≤ ({j : Fin 1 → ℕ | (∀ i, 1 ≤ j i) ∧ ∏ i, b i ^ j i ≤ 8}.ncard : ℝ)
    rw [count_in_box b hb]
    have hcount : ((Fintype.piFinset fun i ↦ Icc 1 (Nat.log (b i) 8)).filter
        fun j ↦ ∏ i, b i ^ j i ≤ 8).card = 3 := by decide +revert
    rw [hcount, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

example : (5 : ℝ) ≤ 1 / 2 * (Real.log 36 / Real.log 2) * (Real.log 36 / Real.log 3) := by
  have h := ncard_prod_pow_le (k := 2) (by decide) ![2, 3] (by decide) 36 (by decide)
  rw [count_in_box ![2, 3] (by decide)] at h
  have hcount : ((Fintype.piFinset fun i ↦ Icc 1 (Nat.log (![2, 3] i) 36)).filter
      fun j ↦ ∏ i, ![2, 3] i ^ j i ≤ 36).card = 5 := by decide
  rw [hcount, Fin.prod_univ_two] at h
  simpa [Nat.factorial, mul_assoc] using h

end MathlibExtTest.QuasiMonteCarlo
