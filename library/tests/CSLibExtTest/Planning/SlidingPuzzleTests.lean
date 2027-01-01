/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Planning.SlidingPuzzle
import CSLibExt.Complexity.NPComplete.NPuzzleShortestSolutionNPuzzleShortestSolutionMemNP
import Mathlib.Tactic.NormNum

/-!
# Tests for the sliding puzzle

* Loyd's $4 \times 4$ configuration with the tiles $14$ and $15$ exchanged: parity $-1$, Manhattan
  distance $2$, no solution.
* The $2 \times 2$ puzzle with the home of the blank fixed at a corner: exactly $12$ of its $24$
  configurations can be solved; the $12$ configurations reached by moving the blank around the board
  are solvable and distinct, and at most half of the configurations are solvable.
* On an $n \times n$ board, a move of the blank is a move of the sliding-puzzle problem in the form
  used for its shortest solutions, for every labelling of the cells by tile numbers with $0$ for the
  blank.

Assumed hypotheses: the legality of the move and the label $0$ of the blank in the last example. All
other hypotheses are proved.
-/

namespace CSLibExtTest.SlidingPuzzle

open Finset Cslib.Planning.SlidingPuzzle Cslib.Planning.DeterministicSearch

/-- Loyd's configuration on the `4 × 4` board, the blank at home in the corner `(3, 3)` and the
tiles `14` and `15`, at home on `(3, 1)` and `(3, 2)`, exchanged: its parity is `-1`, its Manhattan
distance is `2`, and it has no solution. -/
example (σ₀ : Equiv.Perm (Fin 4 × Fin 4)) :
    puzzleParity (3, 3) (Equiv.swap ((3 : Fin 4), (1 : Fin 4)) (3, 2)) = -1 ∧
    manhattan (3, 3) (Equiv.swap ((3 : Fin 4), (1 : Fin 4)) (3, 2)) = 2 ∧
    IsEmpty ((puzzleProblem (3, 3) σ₀).Solution
      (Equiv.swap ((3 : Fin 4), (1 : Fin 4)) (3, 2))) := by
  have hne : ((3 : Fin 4), (1 : Fin 4)) ≠ (3, 2) := by decide
  have hb : (Equiv.swap ((3 : Fin 4), (1 : Fin 4)) (3, 2)).symm (3, 3) = (3, 3) := by decide
  have hp : puzzleParity (3, 3) (Equiv.swap ((3 : Fin 4), (1 : Fin 4)) (3, 2)) = -1 := by
    simp only [puzzleParity, hb, Equiv.Perm.sign_swap hne]
    decide
  exact ⟨hp, by decide, not_solvable hp⟩

/-! ### The `2 × 2` puzzle -/

-- The blank after a move stands on the cell it moved to.
private theorem symm_move_blank {m n : ℕ} (b c : Fin m × Fin n) (σ : Equiv.Perm (Fin m × Fin n)) :
    (move b σ c).symm b = c := by
  simp [move, Equiv.Perm.mul_def]

-- Moving the blank back undoes a move.
private theorem move_move {m n : ℕ} (b c : Fin m × Fin n) (σ : Equiv.Perm (Fin m × Fin n)) :
    move b (move b σ c) (σ.symm b) = σ := by
  rw [move, symm_move_blank, move, mul_assoc, Equiv.swap_comm c, Equiv.swap_mul_self, mul_one]

-- The cells around the `2 × 2` board, starting at the home `(1, 1)` of the blank.
private def around (k : ℕ) : Fin 2 × Fin 2 :=
  match k % 4 with
  | 0 => (1, 1)
  | 1 => (1, 0)
  | 2 => (0, 0)
  | _ => (0, 1)

-- The configurations reached by moving the blank around the board.
private def walk : ℕ → Equiv.Perm (Fin 2 × Fin 2)
  | 0 => 1
  | k + 1 => move (1, 1) (walk k) (around (k + 1))

-- Along the walk the blank stands on `around k`.
private theorem walk_blank : ∀ k, (walk k).symm (1, 1) = around k
  | 0 => by simp only [walk, around]; rfl
  | k + 1 => symm_move_blank _ _ _

-- Consecutive cells around the board are adjacent.
private theorem taxi_around (k : ℕ) : taxi (around k) (around (k + 1)) = 1 := by
  have h : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  unfold around
  rw [h1]
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h4 with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

-- A plan from a configuration is also a plan from an equal one, with the same last state.
private theorem plan_cast {m n : ℕ} {b : Fin m × Fin n} {σ₀ σ τ : Equiv.Perm (Fin m × Fin n)}
    (h : τ = σ) (p : (puzzleProblem b σ₀).Plan σ) :
    ∃ q : (puzzleProblem b σ₀).Plan τ, q.endState = p.endState := by
  subst h
  exact ⟨p, rfl⟩

-- A configuration one move away from a solvable one is solvable.
private theorem solvable_move {m n : ℕ} {b c : Fin m × Fin n} {σ₀ σ : Equiv.Perm (Fin m × Fin n)}
    (hc : taxi (σ.symm b) c = 1) (h : Nonempty ((puzzleProblem b σ₀).Solution σ)) :
    Nonempty ((puzzleProblem b σ₀).Solution (move b σ c)) := by
  obtain ⟨p⟩ := h
  have hback : taxi ((move b σ c).symm b) (σ.symm b) = 1 := by
    rw [symm_move_blank]
    unfold taxi at hc ⊢
    omega
  obtain ⟨q, hq⟩ := plan_cast (move_move b c σ) p.1
  exact ⟨⟨.cons ⟨σ.symm b, hback⟩ q, by
    change (puzzleProblem b σ₀).goal q.endState
    rw [hq]
    exact p.2⟩⟩

-- Every configuration of the walk is solvable.
private theorem walk_solvable (σ₀ : Equiv.Perm (Fin 2 × Fin 2)) :
    ∀ k, Nonempty ((puzzleProblem (1, 1) σ₀).Solution (walk k))
  | 0 => ⟨⟨.nil _, rfl⟩⟩
  | k + 1 => solvable_move (by rw [walk_blank]; exact taxi_around k) (walk_solvable σ₀ k)

-- The first twelve configurations of the walk are distinct.
private theorem walk_injective : Function.Injective fun k : Fin 12 ↦ walk k := by
  decide +kernel

open scoped Classical in
/-- The `2 × 2` puzzle with the home of the blank fixed at the corner `(1, 1)`: exactly `12` of its
`24` configurations can be solved. -/
example :
    #{σ : Equiv.Perm (Fin 2 × Fin 2) | Nonempty ((puzzleProblem (1, 1) σ).Solution σ)} = 12 ∧
    Fintype.card (Equiv.Perm (Fin 2 × Fin 2)) = 24 := by
  have h24 : (2 * 2).factorial = 24 := by decide
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  rotate_left 2
  · simp only [Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]
    exact h24
  · have := (card_parity (m := 2) (n := 2) (1, 1) (by norm_num)).2
    rw [h24] at this
    omega
  · have himg : (univ.image fun k : Fin 12 ↦ walk k) ⊆
        univ.filter fun σ : Equiv.Perm (Fin 2 × Fin 2) ↦
          Nonempty ((puzzleProblem (1, 1) σ).Solution σ) := by
      intro σ hσ
      obtain ⟨k, -, rfl⟩ := mem_image.mp hσ
      simp only [mem_filter, mem_univ, true_and]
      exact walk_solvable _ k
    have := card_le_card himg
    rwa [card_image_of_injective _ walk_injective, card_univ, Fintype.card_fin] at this

/-! ### One move of the puzzle as a move of the shortest-solution problem -/

/-- On an `n × n` board, labelling each cell by a number of the tile on it, with `0` for the
blank, turns a move of the blank into a move of the sliding-puzzle problem in the form used for
its shortest solutions. -/
example (n : ℕ) (b c : Fin n × Fin n) (σ : Equiv.Perm (Fin n × Fin n)) (L : Fin n × Fin n → ℕ)
    (hL : L b = 0) (hc : taxi (σ.symm b) c = 1) :
    MetaMathlibExt.Complexity.NPComplete.NPuzzleShortestSolution.Move n (L ∘ σ)
      (L ∘ move b σ c) := by
  refine ⟨σ.symm b, c, ?_, by simp [hL], ?_⟩
  · rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
    unfold taxi at hc
    by_cases h1 : (σ.symm b).1 = c.1
    · right
      refine ⟨?_, h1⟩
      have : ((σ.symm b).1 : ℤ) = c.1 := by rw [h1]
      omega
    · left
      have h2 : ((σ.symm b).1 : ℤ) ≠ c.1 := fun h ↦ h1 (Fin.ext (by exact_mod_cast h))
      refine ⟨by omega, Fin.ext (by omega)⟩
  · funext x
    simp [move]

end CSLibExtTest.SlidingPuzzle
