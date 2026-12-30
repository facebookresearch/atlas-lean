/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RubiksCubeMemNP

/-!
# RUBIK'S CUBE (n × n × n, Slice Turn Metric) NP membership tests

The tests decide a `2 × 2 × 2` cube two slice turns away from the solved cube, with move budgets
`2` and `1`. They extract the verifier that NP membership provides: it accepts a short certificate
for the budget `2` and rejects every short certificate for the budget `1`.
-/

namespace CSLibExtTest.Complexity.NPComplete.RubiksCubeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RubiksCube

-- The solved cube after the moves `(2, 1, 0)` and `(0, 1, 0)`.
private def twoTurned : List (List (List ℕ)) :=
  [[[0, 0], [2, 2]], [[1, 3], [1, 3]], [[2, 4], [1, 4]], [[3, 5], [0, 5]], [[4, 4], [3, 0]],
    [[5, 5], [2, 1]]]

private theorem turns_eq : applyMoves [(2, 1, 0), (0, 1, 0)] (solvedConfig 2) =
    config (2, twoTurned, 0) := by
  funext a s u v
  revert a s u v
  decide

private theorem turns_back : applyMoves [(0, 1, 2), (2, 1, 2)] (config (2, twoTurned, 0)) =
    solvedConfig 2 := by
  funext a s u v
  revert a s u v
  decide

private theorem two_accepted :
    rubiksCubeDec (bitEncode ((2, twoTurned, 2) : RubiksCubeInstance)) = true := by
  simp only [rubiksCubeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, by decide, _, turns_eq⟩, [(0, 1, 2), (2, 1, 2)], by decide, ?_⟩
  change Solved (applyMoves [(0, 1, 2), (2, 1, 2)] (config (2, twoTurned, 0)))
  rw [turns_back]
  exact ⟨fun a s => 2 * (a : ℕ) + if s then 0 else 1, by decide, fun _ _ _ _ => rfl⟩

-- With no move and after any one move, some face has two colours.
private theorem one_rejected :
    rubiksCubeDec (bitEncode ((2, twoTurned, 1) : RubiksCubeInstance)) = false := by
  have h₀ : ∃ (a : Fin 3) (s : Bool) (u v : Fin 2),
      config (2, twoTurned, 1) a s u v ≠ config (2, twoTurned, 1) a s (0 : Fin 2) (0 : Fin 2) := by
    decide
  have h₁ : ∀ m : Fin 3 × Fin 2 × Fin 3, ∃ (a : Fin 3) (s : Bool) (u v : Fin 2),
      applyMove m (config (2, twoTurned, 1)) a s u v ≠
        applyMove m (config (2, twoTurned, 1)) a s (0 : Fin 2) (0 : Fin 2) := by
    decide
  have hf : ¬ RubiksCubeFeasible ((2, twoTurned, 1) : RubiksCubeInstance) := by
    rintro ⟨moves, hk, col, -, hcol⟩
    match moves, hk with
    | [], _ =>
      obtain ⟨a, s, u, v, h⟩ := h₀
      exact h ((hcol a s u v).trans (hcol a s (0 : Fin 2) (0 : Fin 2)).symm)
    | [m], _ =>
      obtain ⟨a, s, u, v, h⟩ := h₁ m
      exact h ((hcol a s u v).trans (hcol a s (0 : Fin 2) (0 : Fin 2)).symm)
  simp [rubiksCubeDec, hf]

/-- The verifier that NP membership provides accepts a certificate within the bound for the move
budget `2` and none for the move budget `1`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode ((2, twoTurned, 2) : RubiksCubeInstance)).length ∧
        R (bitEncode ((2, twoTurned, 2) : RubiksCubeInstance), w) = true) ∧
    (∀ w : List Bool,
      w.length ≤ p.eval (bitEncode ((2, twoTurned, 1) : RubiksCubeInstance)).length →
        R (bitEncode ((2, twoTurned, 1) : RubiksCubeInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := rubiksCube_mem_NP
  refine ⟨p, R, hR, (h _).1 two_accepted, fun w hw => Bool.eq_false_iff.2 fun hr => ?_⟩
  have := (h (bitEncode ((2, twoTurned, 1) : RubiksCubeInstance))).2 ⟨w, hw, hr⟩
  rw [one_rejected] at this
  exact Bool.false_ne_true this

end CSLibExtTest.Complexity.NPComplete.RubiksCubeMemNP
