/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KmerSizeSelection
import Mathlib.Tactic.NormNum

/-!
# Tests for the k-mer size selection score
-/

open Domains.Biology.ComputationalBiology.KmerSizeSelection

/-- Non-vacuity: among `k = 21` (`50` contigs, no dead end, score `1 / 50`), `k = 55` (`20`
contigs, `2` dead ends, score `1 / 180`) and `k = 77` (`10` contigs, `6` dead ends, score
`1 / 490`), a graph of highest score exists, and every one is that of `k = 21`. -/
example :
    let c : ℕ → ℕ := fun k ↦ if k = 21 then 50 else if k = 55 then 20 else 10
    let d : ℕ → ℕ := fun k ↦ if k = 21 then 0 else if k = 55 then 2 else 6
    ∃ k₀ ∈ ({21, 55, 77} : Finset ℕ), k₀ = 21 ∧
      ∀ k ∈ ({21, 55, 77} : Finset ℕ), graphScore (c k) (d k) ≤ graphScore (c k₀) (d k₀) := by
  intro c d
  obtain ⟨k₀, hk₀, hmax⟩ := graphScore_spec.1 {21, 55, 77} c d
    (fun k _ ↦ by simp only [c]; split_ifs <;> norm_num) ⟨21, by simp⟩
  refine ⟨k₀, hk₀, ?_, hmax⟩
  have h21 := hmax 21 (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk₀
  rcases hk₀ with rfl | rfl | rfl
  · rfl
  · norm_num [c, d, graphScore] at h21
  · norm_num [c, d, graphScore] at h21

/-- More contigs lower the score: `score(3, 2) < score(2, 2)`. -/
example : graphScore 3 2 < graphScore 2 2 :=
  graphScore_spec.2.1.1 2 3 2 (by norm_num) (by norm_num)

/-- More dead ends lower the score: `score(2, 3) < score(2, 2)`. -/
example : graphScore 2 3 < graphScore 2 2 :=
  graphScore_spec.2.1.2 2 2 3 (by norm_num) (by norm_num)

/-- The hypothesis `c ≥ 1` is needed: with Lean's `x / 0 = 0`, `score(0, 0) = 0` is below
`score(1, 0) = 1`. -/
example : graphScore 0 0 < graphScore 1 0 := by
  norm_num [graphScore]

/-- From one to two dead ends the factor is `(2 / 3) ^ 2 = 4 / 9`: `score(4, 2) = score(9, 1)`. -/
example : graphScore 4 2 = graphScore 9 1 :=
  ((graphScore_spec.2.2.1 9 4 1 (by norm_num) (by norm_num)).2).2 (by norm_num)

/-- No dead end against one: with `8` contigs against `3 > 8 / 4`, the graph without dead ends
scores higher, `1 / 12 < 1 / 8`; with `1 < 8 / 4` contig, the other one does. -/
example : graphScore 3 1 < graphScore 8 0 ∧ graphScore 8 0 < graphScore 1 1 :=
  ⟨(graphScore_spec.2.2.2.1 8 3 (by norm_num) (by norm_num)).1 (by norm_num),
    (graphScore_spec.2.2.2.1 8 1 (by norm_num) (by norm_num)).2.2 (by norm_num)⟩

/-- The page's example: `score(4, 0) = score(1, 1) = 1 / 4`. -/
example : graphScore 4 0 = graphScore 1 1 := by
  rw [graphScore_spec.2.2.2.2.1, graphScore_spec.2.2.2.2.2]
