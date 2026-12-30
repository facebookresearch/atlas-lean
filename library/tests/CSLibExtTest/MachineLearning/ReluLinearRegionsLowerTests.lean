/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ReluLinearRegionsLower

/-!
# Tests for the ReLU linear region lower bound

With two inputs, check a width-three single hidden layer, then hidden widths `5, 3, 4`.
For positive input dimension and at least one hidden layer, check the exponential estimate
when each width is at least twice the input dimension, and the exact real quotient when
all hidden widths are equal and divisible by the input dimension as well.
-/

namespace CSLibExtTest.MachineLearning.ReluLinearRegionsLower

open Cslib.MachineLearning.Backpropagation
open Cslib.MachineLearning.DepthSeparationPieces

-- The empty product leaves exactly the sharp one-layer bound: 1 + 3 + 3.
example : let d : ℕ → ℕ := fun l => if l = 0 then 2 else 3
    ∃ N : Net d, IsReluNetUpTo d N 1 ∧ {S | IsLinearRegion d N 1 S}.ncard = 7 := by
  intro d
  obtain ⟨⟨N, _, _, _, hN, _, _, hlo⟩, _, _, hhi, _⟩ :=
    exists_relu_linear_regions_ge d 1 (by decide) le_rfl (by simp [d])
  refine ⟨N, hN, le_antisymm ((hhi d N rfl hN).trans_eq ?_) (le_trans ?_ hlo)⟩ <;> decide

-- Floor division gives two branches per coordinate, then one. The last layer has
-- 1 + 4 + 6 sign patterns in the construction, so the bound is 4 * 1 * 11.
example : let d : ℕ → ℕ := fun l => if l = 0 then 2 else if l = 1 then 5 else if l = 2 then 3 else 4
    ∃ (N : Net d) (f : EuclideanSpace ℝ (Fin (d 0)) → ℝ) (a : Fin (d 3) → ℝ) (b : ℝ),
      IsReluNetUpTo d N 3 ∧ (∀ x, f x = (∑ j, a j * N.forward 3 x j) + b) ∧
      44 ≤ {S | IsLinearRegion d N 3 S}.ncard := by
  intro d
  have hw : ∀ l ∈ Finset.Icc 1 3, d 0 ≤ d l := by
    intro l _
    simp only [d]
    split_ifs <;> decide
  obtain ⟨N, f, a, b, hN, he, _, h⟩ :=
    (exists_relu_linear_regions_ge d 3 (by decide) (by decide) hw).1
  exact ⟨N, f, a, b, hN, he, le_trans (by decide) h⟩

example (d : ℕ → ℕ) (L : ℕ) (h0 : 1 ≤ d 0) (hL : 1 ≤ L)
    (hw : ∀ l ∈ Finset.Icc 1 L, 2 * d 0 ≤ d l) :
    ∃ N : Net d, IsReluNetUpTo d N L ∧ 2 ^ ((L - 1) * d 0) ≤
      {S | IsLinearRegion d N L S}.ncard := by
  obtain ⟨⟨N, _, _, _, hN, _, _, hlo⟩, hexp, _⟩ :=
    exists_relu_linear_regions_ge d L h0 hL fun l hl => le_trans (by omega) (hw l hl)
  exact ⟨N, hN, (hexp hw).trans hlo⟩

example (d : ℕ → ℕ) (L n : ℕ) (h0 : 1 ≤ d 0) (hL : 1 ≤ L) (hn : 2 * d 0 ≤ n)
    (hw : ∀ l ∈ Finset.Icc 1 L, d l = n) (hd : d 0 ∣ n) :
    ∃ N : Net d, IsReluNetUpTo d N L ∧
      ((n : ℝ) / d 0) ^ ((L - 1) * d 0) * ↑(∑ j ∈ Finset.range (d 0 + 1), n.choose j) ≤
        ({S | IsLinearRegion d N L S}.ncard : ℝ) := by
  have h := exists_relu_linear_regions_ge d L h0 hL fun l hl => by rw [hw l hl]; omega
  obtain ⟨N, _, _, _, hN, _, _, hlo⟩ := h.1
  refine ⟨N, hN, ?_⟩
  rw [← (h.2.2.1 n hn hw).2 hd]
  exact_mod_cast hlo

end CSLibExtTest.MachineLearning.ReluLinearRegionsLower
