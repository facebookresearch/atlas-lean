/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RubiksCubeDiameter

/-!
# Tests for the number of moves between a configuration and the solved cube

The bound gives one number of moves that solves every reachable configuration of the `3 × 3 × 3`
cube, and a quadratic number of moves between any two reachable configurations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RubiksCube

/-- One number of moves solves every reachable configuration of the `3 × 3 × 3` cube. -/
example : ∃ N : ℕ, ∀ moves : List (Fin 3 × Fin 3 × Fin 3),
    ∃ moves' : List (Fin 3 × Fin 3 × Fin 3), moves'.length ≤ N ∧
      Solved (applyMoves moves' (applyMoves moves (solvedConfig 3))) := by
  obtain ⟨c, hc⟩ := exists_short_moves_solvedConfig
  refine ⟨c * (3 + 1) ^ 2, fun moves => ?_⟩
  obtain ⟨-, moves', hlen, h⟩ := hc 3 moves
  refine ⟨moves', hlen, ?_⟩
  rw [h]
  exact ⟨fun a s => 2 * (a : ℕ) + if s then 0 else 1, by decide, fun _ _ _ _ => rfl⟩

/-- Any two reachable configurations are at most `2 c (n + 1)²` moves apart. -/
example : ∃ c : ℕ, ∀ (n : ℕ) (moves₁ moves₂ : List (Fin 3 × Fin n × Fin 3)),
    ∃ moves : List (Fin 3 × Fin n × Fin 3), moves.length ≤ 2 * (c * (n + 1) ^ 2) ∧
      applyMoves moves (applyMoves moves₁ (solvedConfig n)) =
        applyMoves moves₂ (solvedConfig n) := by
  obtain ⟨c, hc⟩ := exists_short_moves_solvedConfig
  refine ⟨c, fun n moves₁ moves₂ => ?_⟩
  obtain ⟨-, l₁, hl₁, h₁⟩ := hc n moves₁
  obtain ⟨⟨l₂, hl₂, h₂⟩, -⟩ := hc n moves₂
  refine ⟨l₁ ++ l₂, by rw [List.length_append]; omega, ?_⟩
  rw [applyMoves, List.foldl_append, ← applyMoves, ← applyMoves, h₁, h₂]

end MetaMathlibExt.Complexity.NPComplete.RubiksCube
