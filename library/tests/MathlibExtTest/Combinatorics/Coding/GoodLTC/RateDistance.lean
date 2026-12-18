/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance
public import MathlibExtTest.Combinatorics.Coding.GoodLTC.Basic

import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the rate and distance of the left-right Cayley expander code

On the family `cyc3` (`±1` in the cyclic group of order `3`, with a repeated label) and the
repetition code of length `4`: re-rooting, the count of squares, the adjacency matrix of the
Cayley graph with a repeated label, and `squareCode_rate_distance` applied to a concrete instance.
-/

open Finset MathlibExt.Combinatorics.GoodLTC MathlibExtTest.Combinatorics.Coding.GoodLTC.Basic

namespace MathlibExtTest.Combinatorics.Coding.GoodLTC.RateDistance

/-- Re-rooting at the left neighbor `gen 0 * 1 = +1`, with label `invLabel 0 = 1`, gives the same
square. -/
example : cyc3.mkSquare (.ofAdd 1) 1 0 = cyc3.mkSquare 1 0 0 :=
  cyc3.mkSquare_gen_mul_inv 1 0 0

open Classical in
/-- Every square has exactly four rooted representatives. -/
example : #{s : Multiplicative (ZMod 3) × Fin 4 × Fin 4 |
    cyc3.mkSquare s.1 s.2.1 s.2.2 = cyc3.mkSquare 1 0 0} = 4 :=
  cyc3.card_filter_mkSquare_eq 1 0 0

/-- There are `|G| r² / 4 = 3 · 16 / 4 = 12` squares. -/
theorem card_square_cyc3 : Fintype.card cyc3.Square = 12 := by
  have h := cyc3.card_mul_sq_eq_four_mul_card_square
  rw [Fintype.card_multiplicative, ZMod.card] at h
  omega

/-- The repeated label is counted in the adjacency matrix: two labels move `1` to `+1`. -/
example : cyc3.cayleyMatrix 1 (.ofAdd 1) = 2 := by
  have : #{i : Fin 4 | cyc3.gen i * 1 = .ofAdd 1} = 2 := by decide
  rw [SymmGen.cayleyMatrix, this, Nat.cast_ofNat]

/-- The all-ones word on squares has weight `12`, the number of squares. -/
example : hammingNorm (fun _ => 1 : cyc3.Square → ZMod 2) = 12 := by
  rw [← card_square_cyc3]
  simp [hammingNorm]

/-- `squareCode_rate_distance` for `cyc3` (a `1 / 2`-expander) and the repetition code (relative
distance `1`): some `δ₂ > 0` bounds the weight of every nonzero word of the square code below by
`12 δ₂`, and the square code is nonzero. -/
example : ∃ δ₂ : ℝ, 0 < δ₂ ∧
    (∀ f ∈ cyc3.squareCode rep4, f ≠ 0 → δ₂ * 12 ≤ hammingNorm f) ∧ cyc3.squareCode rep4 ≠ ⊥ := by
  obtain ⟨δ₂, hδ₂, h⟩ := squareCode_rate_distance 1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨-, hdist, -⟩ := h _ 4 cyc3 cyc3_isExpander rep4 rep4_relDistAtLeast
  refine ⟨δ₂, hδ₂, fun f hf hf0 => ?_, fun hbot => one_ne_zero_squareCode ?_⟩
  · have := hdist f hf hf0
    rwa [card_square_cyc3] at this
  · have := one_mem_squareCode_rep4
    rwa [hbot, Submodule.mem_bot] at this

/-- The rate bound is not vacuous: for the whole space of length `4`, of dimension `4`, the square
code of `cyc3` has dimension at least `(4 · 4 / 4 - 3) · 12 = 12`. -/
example : 12 ≤ Module.finrank (ZMod 2) (cyc3.squareCode ⊤) := by
  have h := cyc3.rate_le_finrank_squareCode (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2))
  rw [finrank_top, Module.finrank_fin_fun, card_square_cyc3] at h
  norm_num at h
  exact_mod_cast h

/-- The distance bound with the explicit constant `δ² (δ - λ) = 1 / 2` for the all-ones word. -/
example : (1 : ℝ) ^ 2 * (1 - 1 / 2) * Fintype.card cyc3.Square ≤
    hammingNorm (fun _ => 1 : cyc3.Square → ZMod 2) :=
  cyc3_isExpander.le_hammingNorm_of_mem_squareCode (by norm_num) zero_le_one rep4_relDistAtLeast
    one_mem_squareCode_rep4 one_ne_zero_squareCode

end MathlibExtTest.Combinatorics.Coding.GoodLTC.RateDistance

end
