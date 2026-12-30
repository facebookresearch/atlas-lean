/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.AStarTreeSearch
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.FinEnum
import Mathlib.Tactic

/-!
# The sliding puzzle: parity and the Manhattan distance

Can every scrambled 15-puzzle be solved? And what exactly does the Manhattan distance tell a search
about the number of moves that are left? Every move keeps the sign of the configuration times $(-1)$
to the distance of the blank from home, and changes the Manhattan distance by exactly one.

**Setting.** A board has the cells of $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$, at taxicab
distance $d(c, c') = |c_1 - c'_1| + |c_2 - c'_2|$. A configuration is a permutation $\sigma$ of the
cells, $\sigma(c)$ being the tile on the cell $c$, each tile named by its home cell. The blank is
the tile $b$, for any cell $b$, and stands on $\sigma^{-1}(b)$. A move exchanges the blank with the
tile on a cell at distance $1$ from it; the solved configuration is the identity.

* `taxi`, `move`, `puzzleProblem`: the taxicab distance, the exchange of the blank with the tile on
  a cell, and the puzzle as a deterministic search problem with unit step costs.
* `puzzleParity`, `manhattan`: the parity $\operatorname{sign}(\sigma)(-1)^{d(\sigma^{-1}(b), b)}$,
  and the Manhattan distance $h(\sigma) = \sum_{c : \sigma(c) \ne b} d(c, \sigma(c))$.
* `parity_move`, `not_solvable`: every move keeps the parity, so no configuration of parity $-1$ can
  be solved.
* `manhattan_move`, `solution_moves`: every move changes $h$ by exactly $1$, so every solution from
  $\sigma$ has at least $h(\sigma)$ moves, and a number of moves of the parity of $h(\sigma)$.
* `aStar_manhattan`: $h$ is admissible, and A\* tree search with $h$ returns a shortest solution
  from every configuration that has one, after enough removals.
* `card_parity`: on a board of $mn \ge 3$ cells exactly half of the $(mn)!$ configurations have
  parity $1$, so at most half are solvable.
* `instFinEnumAction`: the legal moves at a configuration, listed.

**Reading.** Loyd's configuration, the solved $4 \times 4$ puzzle with the tiles $14$ and $15$
exchanged, has Manhattan distance $2$ and no solution: its parity is $-1$. With the home of the
blank fixed at a corner, exactly $12$ of the $24$ configurations of the $2 \times 2$ puzzle can be
solved (see the tests). Every solution has at least as many moves as the Manhattan distance of its
start, and a number of moves of the same parity.

## References

* W. W. Johnson and W. E. Story, *Notes on the "15" puzzle*, American Journal of Mathematics 2
  (1879).
* R. E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*, Artificial
  Intelligence 27 (1985).
* P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for the heuristic determination of
  minimum cost paths*, IEEE Transactions on Systems Science and Cybernetics 4 (1968).
-/

@[expose] public section

open Finset

open scoped NNReal ENNReal

namespace Cslib.Planning.SlidingPuzzle

open Cslib.Planning.DeterministicSearch

variable {m n : ℕ}

/-- **Taxicab distance of two cells.** For cells $c = (c_1, c_2)$ and $c' = (c'_1, c'_2)$ of an $m
\times n$ board, the number $|c_1 - c'_1| + |c_2 - c'_2|$.

Source: introduced here as notation. -/
def taxi (c c' : Fin m × Fin n) : ℕ :=
  ((c.1 : ℤ) - c'.1).natAbs + ((c.2 : ℤ) - c'.2).natAbs

/-- **Exchange of the blank with the tile on a cell.** For the home $b$ of the blank, a
configuration $\sigma$, a permutation of the cells with $\sigma(c)$ the tile on the cell $c$, and a
cell $c$, the configuration $\sigma \circ (p\ c)$ in which the blank, on the cell $p =
\sigma^{-1}(b)$, and the tile on $c$ have exchanged places; for $c = p$ nothing changes. It is a
legal move exactly when $c$ is at taxicab distance $1$ from $p$.

Source: in substance, the moves of the 15-puzzle of W. W. Johnson and W. E. Story, *Notes on the
"15" puzzle*, American Journal of Mathematics 2 (1879); written here for any board and any home of
the blank. -/
def move (b : Fin m × Fin n) (σ : Equiv.Perm (Fin m × Fin n)) (c : Fin m × Fin n) :
    Equiv.Perm (Fin m × Fin n) :=
  σ * Equiv.swap (σ.symm b) c

/-- **The sliding puzzle as a deterministic search problem.** For the home $b$ of the blank and a
start configuration $\sigma_0$, the problem whose states are the configurations, permutations of the
cells of an $m \times n$ board, whose actions at $\sigma$ are the cells at taxicab distance $1$ from
the blank $\sigma^{-1}(b)$, whose step is the move of the blank to that cell, whose goal is the
solved configuration, the identity, and whose steps cost $1$ each.

Source: introduced here as notation. -/
def puzzleProblem (b : Fin m × Fin n) (σ₀ : Equiv.Perm (Fin m × Fin n)) :
    Problem (Equiv.Perm (Fin m × Fin n)) where
  initial := σ₀
  Action σ := {c // taxi (σ.symm b) c = 1}
  step σ c := move b σ c
  goal σ := σ = 1
  goalDecidable := inferInstance
  stepCost _ _ := 1

/-- **The legal moves at a configuration, listed.** For the home $b$ of the blank, a start
$\sigma_0$ and a configuration $\sigma$, the finite enumeration of the cells at taxicab distance $1$
from the blank $\sigma^{-1}(b)$, inherited from the cells of the board.

Source: introduced here as notation. -/
instance instFinEnumAction (b : Fin m × Fin n) (σ₀ σ : Equiv.Perm (Fin m × Fin n)) :
    FinEnum ((puzzleProblem b σ₀).Action σ) :=
  inferInstanceAs (FinEnum {c // taxi (σ.symm b) c = 1})

/-- **Parity of a configuration.** For the home $b$ of the blank and a configuration $\sigma$, the
number $\operatorname{sign}(\sigma) \cdot (-1)^{d(\sigma^{-1}(b), b)}$, where
$\operatorname{sign}(\sigma) = \pm 1$ is the sign of the permutation $\sigma$ and $d$ the taxicab
distance. It is $1$ for the solved configuration; no configuration of parity $-1$ can be solved.

Source: in substance, the invariant of W. W. Johnson and W. E. Story, *Notes on the "15" puzzle*,
American Journal of Mathematics 2 (1879) (Johnson); written here for any board and any home of the
blank. -/
def puzzleParity (b : Fin m × Fin n) (σ : Equiv.Perm (Fin m × Fin n)) : ℤˣ :=
  Equiv.Perm.sign σ * (-1) ^ taxi (σ.symm b) b

/-- **Manhattan distance of a configuration.** For the home $b$ of the blank and a configuration
$\sigma$, the sum $h(\sigma) = \sum_{c : \sigma(c) \ne b} d(c, \sigma(c))$ of the taxicab distances
of the tiles other than the blank from their home cells.

Source: the Manhattan distance heuristic of the sliding puzzle in R. E. Korf, *Depth-first
iterative-deepening: an optimal admissible tree search*, Artificial Intelligence 27 (1985); written
here for any board and any home of the blank. -/
def manhattan (b : Fin m × Fin n) (σ : Equiv.Perm (Fin m × Fin n)) : ℕ :=
  ∑ c ∈ univ.filter (σ · ≠ b), taxi c (σ c)

/-! ### The taxicab distance -/

-- The distance is symmetric.
private theorem taxi_comm (c c' : Fin m × Fin n) : taxi c c' = taxi c' c := by
  unfold taxi
  rw [← Int.natAbs_neg, neg_sub, ← Int.natAbs_neg ((c.2 : ℤ) - c'.2), neg_sub]

-- The distance from a cell to itself is zero.
private theorem taxi_self (c : Fin m × Fin n) : taxi c c = 0 := by
  simp [taxi]

-- Two cells at distance one are distinct.
private theorem ne_of_taxi_eq_one {c c' : Fin m × Fin n} (h : taxi c c' = 1) : c ≠ c' := by
  rintro rfl
  rw [taxi_self] at h
  omega

-- Moving one cell away changes the distance to a third cell by exactly one.
private theorem taxi_sub_eq {p c t : Fin m × Fin n} (h : taxi p c = 1) :
    (taxi p t : ℤ) = taxi c t + 1 ∨ (taxi p t : ℤ) = taxi c t - 1 := by
  unfold taxi at *
  omega

/-! ### The parity of a configuration -/

-- `(-1)` to two numbers of different parity are opposite.
private theorem neg_one_pow_of_succ {k l : ℕ} (h : (k : ℤ) = l + 1 ∨ (k : ℤ) = l - 1) :
    ((-1 : ℤˣ) ^ k) = -(-1) ^ l := by
  rcases h with h | h
  · have : k = l + 1 := by omega
    rw [this, pow_succ, mul_neg_one]
  · have : l = k + 1 := by omega
    rw [this, pow_succ, mul_neg_one, neg_neg]

/-- **Every legal move of the sliding puzzle keeps the sign of the configuration times $(-1)$ to the
distance of the blank from home.**

A board has the cells of $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$, at taxicab distance $d(c,
c') = |c_1 - c'_1| + |c_2 - c'_2|$. A configuration is a permutation $\sigma$ of the cells,
$\sigma(c)$ being the tile on the cell $c$, each tile named by its home cell; the blank is the tile
$b$, for any cell $b$, and stands on $\sigma^{-1}(b)$. A move exchanges the blank with the tile on a
cell at distance $1$ from it. For every configuration $\sigma$ and every cell $c$ at distance $1$
from $\sigma^{-1}(b)$, the configuration $\sigma'$ after moving the blank to $c$ satisfies
$\operatorname{sign}(\sigma') (-1)^{d(\sigma'^{-1}(b), b)} = \operatorname{sign}(\sigma)
(-1)^{d(\sigma^{-1}(b), b)}$.

Source: in substance, the invariant of W. W. Johnson and W. E. Story, *Notes on the "15" puzzle*,
American Journal of Mathematics 2 (1879) (Johnson). Derived here: this form for any board and any
home of the blank, with its proof. -/
theorem parity_move {b c : Fin m × Fin n} {σ : Equiv.Perm (Fin m × Fin n)}
    (hc : taxi (σ.symm b) c = 1) : puzzleParity b (move b σ c) = puzzleParity b σ := by
  have hne := ne_of_taxi_eq_one hc
  have hblank : (move b σ c).symm b = c := by
    simp [move, Equiv.Perm.mul_def, Equiv.swap_apply_left]
  unfold puzzleParity
  rw [hblank]
  simp only [move, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
  have hd := taxi_sub_eq (t := b) hc
  rw [neg_one_pow_of_succ (k := taxi c b) (l := taxi (σ.symm b) b) (by omega)]
  simp only [neg_mul, mul_neg, neg_neg, mul_one]

-- The identity has parity `1`.
private theorem puzzleParity_one (b : Fin m × Fin n) : puzzleParity b 1 = 1 := by
  have : (1 : Equiv.Perm (Fin m × Fin n)).symm b = b := rfl
  simp [puzzleParity, this, taxi_self]

-- Plans keep the parity.
private theorem parity_endState (b : Fin m × Fin n) (σ₀ : Equiv.Perm (Fin m × Fin n)) :
    ∀ {σ : Equiv.Perm (Fin m × Fin n)} (p : (puzzleProblem b σ₀).Plan σ),
      puzzleParity b p.endState = puzzleParity b σ
  | _, .nil _ => rfl
  | σ, .cons c tail => by
    rw [Problem.Plan.endState, parity_endState b σ₀ tail]
    exact parity_move c.2

/-- **No configuration of the sliding puzzle of parity $-1$ can be solved.**

A board has the cells of $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$, at taxicab distance $d(c,
c') = |c_1 - c'_1| + |c_2 - c'_2|$. A configuration is a permutation $\sigma$ of the cells,
$\sigma(c)$ being the tile on the cell $c$, each tile named by its home cell; the blank is the tile
$b$, for any cell $b$, and stands on $\sigma^{-1}(b)$. A move exchanges the blank with the tile on a
cell at distance $1$ from it. If $\operatorname{sign}(\sigma) (-1)^{d(\sigma^{-1}(b), b)} = -1$,
then no finite sequence of legal moves leads from $\sigma$ to the solved configuration, the
identity.

Source: in substance, W. W. Johnson and W. E. Story, *Notes on the "15" puzzle*, American Journal of
Mathematics 2 (1879) (Johnson). Derived here: this form, with its proof. -/
theorem not_solvable {b : Fin m × Fin n} {σ₀ σ : Equiv.Perm (Fin m × Fin n)}
    (h : puzzleParity b σ = -1) : IsEmpty ((puzzleProblem b σ₀).Solution σ) := by
  refine ⟨fun p ↦ ?_⟩
  have h1 := parity_endState b σ₀ p.1
  have hg : p.1.endState = 1 := p.2
  rw [hg, puzzleParity_one, h] at h1
  exact absurd h1 (by decide)

/-! ### The Manhattan distance -/

-- The Manhattan distance as a sum over all cells.
private theorem manhattan_eq (b : Fin m × Fin n) (σ : Equiv.Perm (Fin m × Fin n)) :
    manhattan b σ = ∑ c, if σ c = b then 0 else taxi c (σ c) := by
  rw [manhattan, sum_filter]
  exact sum_congr rfl fun c _ ↦ by split_ifs <;> simp_all

/-- **Every legal move of the sliding puzzle changes the Manhattan distance by exactly $1$.**

A board has the cells of $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$, at taxicab distance $d(c,
c') = |c_1 - c'_1| + |c_2 - c'_2|$. A configuration is a permutation $\sigma$ of the cells,
$\sigma(c)$ being the tile on the cell $c$, each tile named by its home cell; the blank is the tile
$b$, for any cell $b$, and stands on $\sigma^{-1}(b)$. A move exchanges the blank with the tile on a
cell at distance $1$ from it. Let $h(\sigma) = \sum_{c : \sigma(c) \ne b} d(c, \sigma(c))$. For
every configuration $\sigma$ and every cell $c$ at distance $1$ from $\sigma^{-1}(b)$, the
configuration $\sigma'$ after moving the blank to $c$ satisfies $h(\sigma') = h(\sigma) + 1$ or
$h(\sigma') = h(\sigma) - 1$.

Source: derived here, with its proof. -/
theorem manhattan_move {b c : Fin m × Fin n} {σ : Equiv.Perm (Fin m × Fin n)}
    (hc : taxi (σ.symm b) c = 1) :
    (manhattan b (move b σ c) : ℤ) = manhattan b σ + 1 ∨
      (manhattan b (move b σ c) : ℤ) = manhattan b σ - 1 := by
  classical
  have hne := ne_of_taxi_eq_one hc
  have hσp : σ (σ.symm b) = b := by simp
  have hσc : σ c ≠ b := fun h ↦ hne (by rw [← h, Equiv.symm_apply_apply])
  have hmc : move b σ c c = b := by
    simp only [move, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hσp]
  have hmp : move b σ c (σ.symm b) = σ c := by
    simp only [move, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hmo : ∀ x, x ≠ σ.symm b → x ≠ c → move b σ c x = σ x := fun x h1 h2 ↦ by
    simp only [move, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- the terms of the two sums agree off `p` and `c`
  have hsplit : ∀ τ : Equiv.Perm (Fin m × Fin n), (∑ x, if τ x = b then 0 else taxi x (τ x)) =
      (if τ (σ.symm b) = b then 0 else taxi (σ.symm b) (τ (σ.symm b))) +
        (if τ c = b then 0 else taxi c (τ c)) +
        ∑ x ∈ (univ.erase (σ.symm b)).erase c, if τ x = b then 0 else taxi x (τ x) := by
    intro τ
    rw [← add_sum_erase _ _ (mem_univ (σ.symm b)),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm, mem_univ c⟩)]
    ring
  have hrest : ∑ x ∈ (univ.erase (σ.symm b)).erase c,
      (if move b σ c x = b then 0 else taxi x (move b σ c x)) =
      ∑ x ∈ (univ.erase (σ.symm b)).erase c, if σ x = b then 0 else taxi x (σ x) :=
    sum_congr rfl fun x hx ↦ by
      rw [mem_erase, mem_erase] at hx
      rw [hmo x hx.2.1 hx.1]
  rw [manhattan_eq, manhattan_eq, hsplit (move b σ c), hsplit σ, hrest, hmc, hmp, hσp]
  simp only [hσc, ↓reduceIte, zero_add, add_zero]
  have := taxi_sub_eq (t := σ c) hc
  push_cast
  omega

-- The solved configuration has Manhattan distance `0`.
private theorem manhattan_one (b : Fin m × Fin n) : manhattan b 1 = 0 := by
  simp [manhattan, taxi_self]

-- Along a plan of `k` moves the Manhattan distance falls by at most `k`, with the parity of `k`.
private theorem plan_moves (b : Fin m × Fin n) (σ₀ : Equiv.Perm (Fin m × Fin n)) :
    ∀ {σ : Equiv.Perm (Fin m × Fin n)} (p : (puzzleProblem b σ₀).Plan σ), ∃ k : ℕ,
      p.cost = k ∧ (manhattan b σ : ℤ) ≤ manhattan b p.endState + k ∧
        ((k : ℤ) + manhattan b σ + manhattan b p.endState) % 2 = 0
  | _, .nil _ => ⟨0, by simp [Problem.Plan.cost], by simp [Problem.Plan.endState], by
      simp only [Problem.Plan.endState, Nat.cast_zero, zero_add]; omega⟩
  | σ, .cons c tail => by
    obtain ⟨k, hk, hle, hpar⟩ := plan_moves b σ₀ tail
    have hm := manhattan_move c.2
    refine ⟨k + 1, ?_, ?_, ?_⟩
    · rw [Problem.Plan.cost, hk]
      change (1 : ℝ≥0) + k = ((k + 1 : ℕ) : ℝ≥0)
      push_cast
      ring
    · rw [Problem.Plan.endState]
      change (manhattan b (move b σ c.1) : ℤ) ≤ manhattan b tail.endState + k at hle
      push_cast
      omega
    · rw [Problem.Plan.endState]
      change ((k : ℤ) + manhattan b (move b σ c.1) + manhattan b tail.endState) % 2 = 0 at hpar
      push_cast
      omega

/-- **Every solution of the sliding puzzle from a configuration has at least as many moves as its
Manhattan distance, and a number of moves of the same parity.**

A board has the cells of $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$, at taxicab distance $d(c,
c') = |c_1 - c'_1| + |c_2 - c'_2|$. A configuration is a permutation $\sigma$ of the cells,
$\sigma(c)$ being the tile on the cell $c$, each tile named by its home cell; the blank is the tile
$b$, for any cell $b$, and stands on $\sigma^{-1}(b)$. A move exchanges the blank with the tile on a
cell at distance $1$ from it. Let $h(\sigma) = \sum_{c : \sigma(c) \ne b} d(c, \sigma(c))$. Every
finite sequence of $k$ legal moves from $\sigma$ to the solved configuration, the identity, costs
$k$ in the search problem with unit costs, and $h(\sigma) \le k$ and $k \equiv h(\sigma) \pmod 2$.

Source: in substance, that the Manhattan distance never exceeds the number of moves left is in R. E.
Korf, *Depth-first iterative-deepening: an optimal admissible tree search*, Artificial Intelligence
27 (1985). Derived here: the parity of the number of moves, and this form, with the proof. -/
theorem solution_moves {b : Fin m × Fin n} {σ₀ σ : Equiv.Perm (Fin m × Fin n)}
    (p : (puzzleProblem b σ₀).Solution σ) :
    ∃ k : ℕ, p.1.cost = k ∧ manhattan b σ ≤ k ∧ k % 2 = manhattan b σ % 2 := by
  obtain ⟨k, hk, hle, hpar⟩ := plan_moves b σ₀ p.1
  have hg : p.1.endState = 1 := p.2
  rw [hg, manhattan_one] at hle hpar
  refine ⟨k, hk, by omega, by omega⟩

/-! ### A* with the Manhattan distance -/

/-- **The Manhattan distance is an admissible heuristic for the sliding puzzle, and A\* tree search
with it returns a shortest solution from every configuration that has one, after enough removals.**

A board has the cells of $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$, at taxicab distance $d(c,
c') = |c_1 - c'_1| + |c_2 - c'_2|$. A configuration is a permutation $\sigma$ of the cells,
$\sigma(c)$ being the tile on the cell $c$, each tile named by its home cell; the blank is the tile
$b$, for any cell $b$, and stands on $\sigma^{-1}(b)$. A move exchanges the blank with the tile on a
cell at distance $1$ from it. Let $h(\sigma) = \sum_{c : \sigma(c) \ne b} d(c, \sigma(c))$, and
consider the puzzle as a deterministic search problem with unit step costs and start $\sigma_0$.
Then

1. $h(\sigma)$ is at most the optimal cost from every configuration $\sigma$, which is $+\infty$
   when $\sigma$ has no solution;
2. if $\sigma_0$ has a solution, there are a solution from $\sigma_0$ of optimal cost and a number
   $N$ such that A\* tree search with the heuristic $h$ returns that solution with its cost whenever
   it may perform at least $N$ removals.

If $\sigma_0$ has no solution, item 2 says nothing about the search.

Source: item 2 is the optimality of A\* under an admissible heuristic of P. E. Hart, N. J. Nilsson
and B. Raphael, *A formal basis for the heuristic determination of minimum cost paths*, IEEE
Transactions on Systems Science and Cybernetics 4 (1968), in its form for tree search with a bounded
number of removals, applied with item 1; in substance, the Manhattan distance as an admissible
heuristic of the sliding puzzle is in R. E. Korf, *Depth-first iterative-deepening: an optimal
admissible tree search*, Artificial Intelligence 27 (1985). Derived here: item 1 in this form, with
its proof. -/
theorem aStar_manhattan (b : Fin m × Fin n) (σ₀ : Equiv.Perm (Fin m × Fin n)) :
    (∀ σ, (manhattan b σ : ℝ≥0∞) ≤ (puzzleProblem b σ₀).optimalCost σ) ∧
    (Nonempty ((puzzleProblem b σ₀).Solution σ₀) →
      ∃ sol : (puzzleProblem b σ₀).Solution σ₀,
        (sol.1.cost : ℝ≥0∞) = (puzzleProblem b σ₀).optimalCost σ₀ ∧
        ∃ N : ℕ, ∀ fuel ≥ N, aStarTree (puzzleProblem b σ₀) (fun σ ↦ (manhattan b σ : ℝ≥0)) fuel =
          BestFirst.Outcome.success sol.1 sol.1.cost) := by
  have hadm : ∀ σ, (manhattan b σ : ℝ≥0∞) ≤ (puzzleProblem b σ₀).optimalCost σ := by
    intro σ
    refine le_iInf fun p ↦ ?_
    obtain ⟨k, hk, hle, -⟩ := solution_moves p
    rw [hk]
    exact_mod_cast hle
  refine ⟨hadm, fun hsol ↦ ?_⟩
  have h := (aStarTree_optimal (puzzleProblem b σ₀) (ε := 1) one_pos (fun _ _ ↦ le_rfl) hsol
    (fun σ ↦ (manhattan b σ : ℝ≥0)) (fun σ ↦ by exact_mod_cast hadm σ)).1
  exact h

/-! ### Counting configurations -/

-- Exchanging two tiles other than the blank flips the parity.
private theorem puzzleParity_swap_mul {b t t' : Fin m × Fin n} (ht : t ≠ b) (ht' : t' ≠ b)
    (htt : t ≠ t') (σ : Equiv.Perm (Fin m × Fin n)) :
    puzzleParity b (Equiv.swap t t' * σ) = -puzzleParity b σ := by
  have hb : (Equiv.swap t t' * σ).symm b = σ.symm b := by
    simp [Equiv.Perm.mul_def, Equiv.swap_apply_of_ne_of_ne ht.symm ht'.symm]
  simp only [puzzleParity, hb, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap htt, neg_mul, one_mul]

open scoped Classical in
/-- **On a board of $mn \ge 3$ cells exactly half of the $(mn)!$ configurations of the sliding
puzzle have parity $1$, so at most half of the configurations are solvable.**

A board has the cells of $\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$, at taxicab distance $d(c,
c') = |c_1 - c'_1| + |c_2 - c'_2|$. A configuration is a permutation $\sigma$ of the cells,
$\sigma(c)$ being the tile on the cell $c$, each tile named by its home cell; the blank is the tile
$b$, for any cell $b$, and stands on $\sigma^{-1}(b)$. A move exchanges the blank with the tile on a
cell at distance $1$ from it. Assume $mn \ge 3$. Then

1. exactly $(mn)!/2$ configurations $\sigma$ satisfy
   $\operatorname{sign}(\sigma)(-1)^{d(\sigma^{-1}(b), b)} = 1$;
2. at most $(mn)!/2$ configurations are solvable, that is, lead to the solved configuration by
   finitely many legal moves.

Source: in substance, for the 15-puzzle, the split of the configurations into two halves, one of
which cannot be solved, is in W. W. Johnson and W. E. Story, *Notes on the "15" puzzle*, American
Journal of Mathematics 2 (1879). Derived here: this form for every board with $mn \ge 3$ and any
home of the blank, with its proof. -/
theorem card_parity (b : Fin m × Fin n) (h3 : 3 ≤ m * n) :
    #{σ : Equiv.Perm (Fin m × Fin n) | puzzleParity b σ = 1} * 2 = (m * n).factorial ∧
    #{σ : Equiv.Perm (Fin m × Fin n) | Nonempty ((puzzleProblem b σ).Solution σ)} * 2 ≤
      (m * n).factorial := by
  classical
  -- two tiles other than the blank
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  obtain ⟨t, t', htt, ht, ht'⟩ : ∃ t t' : Fin m × Fin n, t ≠ t' ∧ t ≠ b ∧ t' ≠ b := by
    have h2 : 2 ≤ #(univ.erase b) := by rw [card_erase_of_mem (mem_univ b), card_univ, hcard]; omega
    obtain ⟨t, ht, t', ht', htt⟩ := one_lt_card.mp h2
    exact ⟨t, t', htt, ne_of_mem_erase ht, ne_of_mem_erase ht'⟩
  have hunits : ∀ u : ℤˣ, u = 1 ∨ u = -1 := Int.units_eq_one_or
  -- the two parity classes have the same size
  have hbij : #{σ : Equiv.Perm (Fin m × Fin n) | puzzleParity b σ = 1} =
      #{σ : Equiv.Perm (Fin m × Fin n) | puzzleParity b σ = -1} := by
    refine card_bij (fun σ _ ↦ Equiv.swap t t' * σ) (fun σ hσ ↦ ?_) (fun σ _ τ _ h ↦ ?_)
      (fun τ hτ ↦ ⟨Equiv.swap t t' * τ, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [puzzleParity_swap_mul ht ht' htt, hσ]
    · exact mul_left_cancel h
    · simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      rw [puzzleParity_swap_mul ht ht' htt, hτ, neg_neg]
    · simp [← mul_assoc]
  have htotal : #{σ : Equiv.Perm (Fin m × Fin n) | puzzleParity b σ = 1} +
      #{σ : Equiv.Perm (Fin m × Fin n) | puzzleParity b σ = -1} = (m * n).factorial := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun σ _ h1 h2 ↦ by
      rw [h1] at h2; exact absurd h2 (by decide))]
    rw [show (univ.filter fun σ : Equiv.Perm (Fin m × Fin n) ↦ puzzleParity b σ = 1) ∪
        univ.filter (fun σ ↦ puzzleParity b σ = -1) = univ by
      ext σ; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact hunits _]
    rw [card_univ, Fintype.card_perm, hcard]
  refine ⟨by omega, ?_⟩
  have hsub : (univ.filter fun σ : Equiv.Perm (Fin m × Fin n) ↦
      Nonempty ((puzzleProblem b σ).Solution σ)) ⊆
      univ.filter fun σ ↦ puzzleParity b σ = 1 := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rcases hunits (puzzleParity b σ) with h | h
    · exact h
    · obtain ⟨p⟩ := hσ
      exact ((not_solvable (σ₀ := σ) h).false p).elim
  have := card_le_card hsub
  omega

end Cslib.Planning.SlidingPuzzle
