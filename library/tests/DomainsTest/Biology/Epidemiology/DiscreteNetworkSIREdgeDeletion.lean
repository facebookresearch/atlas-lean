/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DiscreteNetworkSIREdgeDeletion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the discrete-time networked SIR model under edge deletion, on two-node networks
with asymmetric rates. Direct unfolding checks: deleting the edge `(0, 1)` removes the rate
`B 1 0`, not `B 0 1`; one step and two steps of the dynamics from an initial state with both
infected and removed mass; the transition matrix (and not its transpose); the infection bound
`3 / 8` of a one-edge network, where `(1 - M)⁻¹` is computed exactly; the number of new
infections `3 / 8` of a network whose infection dies out after two steps, where the initial
removed mass `1 / 4` enters `m(0)`; and feasibility with one negative example per failing
condition. The combined theorem is applied to a network satisfying the row-sum condition with
`ε = 1 / 8` for every set of deleted edges. -/

@[expose] public section

open Matrix MetaMathlibExt.SetFunction Domains.Biology.Epidemiology.DiscreteNetworkSIREdgeDeletion
open scoped Matrix.Norms.Operator

namespace DomainsTest.Biology.Epidemiology.DiscreteNetworkSIREdgeDeletion

-- Deleting the edge `(0, 1)` (from node `0` to node `1`) removes the rate `B 1 0 = 1 / 4`.
example : deleteEdges (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ)
    {((0 : Fin 2), (1 : Fin 2))} = !![0, 1 / 2; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deleteEdges, deleteEntries]

example : deleteEdges (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ)
    {((0 : Fin 2), (1 : Fin 2))} ≠ !![0, 0; 1 / 4, 0] := by
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num [deleteEdges, deleteEntries] at this

-- One step: `x' = (1 / 4, 3 / 32)`, `r' = (1 / 4, 1 / 4)`; the susceptible factor of node `1`
-- is `1 - 0 - 1 / 4`, so ignoring `r` would give `x' 1 = 1 / 8`.
example : step (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    (![1 / 2, 0], ![0, 1 / 4]) = (![1 / 4, 3 / 32], ![1 / 4, 1 / 4]) := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    norm_num [step, mulVec, dotProduct, Fin.sum_univ_two]

example : step (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    (![1 / 2, 0], ![0, 1 / 4]) ≠ (![1 / 4, 1 / 8], ![1 / 4, 1 / 4]) := by
  intro h
  have := congrFun (congrArg Prod.fst h) 1
  norm_num [step, mulVec, dotProduct, Fin.sum_univ_two] at this

-- Two steps of the same dynamics.
example : trajectory (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] 2 = (![19 / 128, 57 / 512], ![3 / 8, 35 / 128]) := by
  simp only [trajectory, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
    id_eq]
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    norm_num [step, mulVec, dotProduct, Fin.sum_univ_two]

example : trajectory (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] 0 = (![1 / 2, 0], ![0, 1 / 4]) := rfl

-- The transition matrix `1 - D + (1 - x₀ - r₀) B`, which is not symmetric.
example : transitionMatrix (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] = !![1 / 2, 1 / 4; 3 / 16, 3 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionMatrix, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
      Matrix.one_apply]

example : transitionMatrix (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] ≠ !![1 / 2, 3 / 16; 1 / 4, 3 / 4] := by
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num [transitionMatrix, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
    Matrix.one_apply] at this

-- Infection bound of the one-edge network `0 → 1` with rate `1 / 2`:
-- `M = !![1/2, 0; 3/8, 1/2]`, `(1 - M)⁻¹ = !![2, 0; 3/2, 2]`, `M + D - I = !![0, 0; 3/8, 0]`.
example : infectionBound (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 2]
    ![1 / 2, 0] ![0, 1 / 4] = 3 / 8 := by
  have hM : transitionMatrix (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 2]
      ![1 / 2, 0] ![0, 1 / 4] = !![1 / 2, 0; 3 / 8, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transitionMatrix, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
        Matrix.one_apply]
  have hinv : (1 - !![1 / 2, 0; 3 / 8, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![2, 0; 3 / 2, 2] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [infectionBound, hM, hinv]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, diagonal_apply,
    Matrix.one_apply]

-- New infections of the same network with every healing rate `1` and initial state
-- `x₀ = (1, 0)`, `r₀ = (0, 1 / 4)`: `m₁` takes the values `1 / 4, 5 / 8, 5 / 8, …` and `m₀ ≡ 1`.
example : newInfections (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1, 1] ![1, 0]
    ![0, 1 / 4] = 3 / 8 := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1 / 2, 0] with hB
  have h1 : trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] 1 = (![0, 3 / 8], ![1, 1 / 4]) := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
      norm_num [trajectory, step, hB, mulVec, dotProduct, Fin.sum_univ_two]
  have hfix : step B ![1, 1] (![0, 0], ![1, 5 / 8]) = (![0, 0], ![1, 5 / 8]) := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
      norm_num [step, hB, mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : ∀ t, trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] (t + 2) = (![0, 0], ![1, 5 / 8]) := by
    intro t
    induction t with
    | zero =>
      change step B ![1, 1] (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] 1) = _
      rw [h1]
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        norm_num [step, hB, mulVec, dotProduct, Fin.sum_univ_two]
    | succ t ih =>
      simp only [trajectory] at ih ⊢
      rw [show t + 1 + 2 = (t + 2) + 1 by ring, Function.iterate_succ_apply', ih, hfix]
  have hm0 : ∀ t, (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).1 0 +
      (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).2 0 = 1 := by
    intro t
    rcases t with _ | _ | t
    · norm_num [trajectory]
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hm1 : ∀ t, (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).1 1 +
      (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).2 1 ≤ 5 / 8 := by
    intro t
    rcases t with _ | _ | t
    · norm_num [trajectory]
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hs0 : (⨆ t, (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).1 0 +
      (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).2 0) = 1 := by
    simp only [hm0, ciSup_const]
  have hs1 : (⨆ t, (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).1 1 +
      (trajectory B ![1, 1] ![1, 0] ![0, 1 / 4] t).2 1) = 5 / 8 := by
    refine le_antisymm (ciSup_le hm1) ?_
    refine le_ciSup_of_le ⟨5 / 8, ?_⟩ 1 ?_
    · rintro _ ⟨t, rfl⟩
      exact hm1 t
    · rw [h1]; norm_num
  rw [newInfections, Fin.sum_univ_two, hs0, hs1]
  norm_num

-- Feasibility of the first example and one negative example per failing condition.
example : IsFeasible (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;> norm_num [Fin.sum_univ_two]

example : ¬ IsFeasible (!![0, -1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] := fun h => by
  have := h.rate_nonneg 0 1
  norm_num at this

example : ¬ IsFeasible (!![1, 1 / 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] := fun h => by
  have := h.rate_sum_le 0
  norm_num [Fin.sum_univ_two] at this

example : ¬ IsFeasible (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![3 / 2, 0]
    ![1 / 2, 0] ![0, 1 / 4] := fun h => by
  have := h.heal_le 0
  norm_num at this

example : ¬ IsFeasible (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![-1 / 2, 1 / 4]
    ![1 / 2, 0] ![0, 1 / 4] := fun h => by
  have := h.heal_nonneg 0
  norm_num at this

example : ¬ IsFeasible (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![-1 / 4, 0] ![0, 1 / 4] := fun h => by
  have := h.infected_nonneg 0
  norm_num at this

example : ¬ IsFeasible (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1 / 2, 0] ![-1 / 4, 0] := fun h => by
  have := h.removed_nonneg 0
  norm_num at this

example : ¬ IsFeasible (!![0, 1 / 2; 1 / 4, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1 / 4]
    ![1, 0] ![1 / 2, 0] := fun h => by
  have := h.total_le 0
  norm_num at this

-- The combined theorem for the one-edge network with every candidate edge (`Q = univ`): the
-- row-sum condition holds with `ε = 1 / 8` after any deletion, so every `‖M₋ₚ‖ ≤ 7 / 8`.
example : ∀ P : Set (Fin 2 × Fin 2),
    newInfections (deleteEdges (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) P)
      ![1 / 2, 1 / 2] ![1 / 2, 0] ![0, 1 / 4] ≤
    infectionBound (deleteEdges (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) P)
      ![1 / 2, 1 / 2] ![1 / 2, 0] ![0, 1 / 4] := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1 / 2, 0] with hB
  have hf : IsFeasible B ![1 / 2, 1 / 2] ![1 / 2, 0] ![0, 1 / 4] := by
    refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
      fun i => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;> norm_num [hB, Fin.sum_univ_two]
  have hrow : ∀ (P : Set (Fin 2 × Fin 2)) (i : Fin 2),
      (1 - ![1 / 2, 0] i - ![0, 1 / 4] i) * ∑ j, deleteEdges B P i j ≤
        ![1 / 2, 1 / 2] i - 1 / 8 := by
    intro P i
    fin_cases i <;> by_cases hP : ((0 : Fin 2), (1 : Fin 2)) ∈ P <;>
      norm_num [hB, deleteEdges, deleteEntries, Fin.sum_univ_two, Set.indicator_apply, hP]
  have hQ : ∀ P ⊆ (Set.univ : Set (Fin 2 × Fin 2)),
      ‖transitionMatrix (deleteEdges B P) ![1 / 2, 1 / 2] ![1 / 2, 0] ![0, 1 / 4]‖ < 1 :=
    fun P _ => (norm_transitionMatrix_le (hf.deleteEdges P) (hrow P)).trans_lt (by norm_num)
  exact fun P => ((supermodular_upper_bound hf Set.univ).1 hQ).1 P (Set.subset_univ P)

-- Its exponential-decay clause with `ε = 1 / 8`, which needs only the row-sum condition, after
-- deleting any set of edges.
example (P : Set (Fin 2 × Fin 2)) (t : ℕ) :
    ‖(trajectory (deleteEdges (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) P)
      ![1 / 2, 1 / 2] ![1 / 2, 0] ![0, 1 / 4] t).1‖ ≤
      (7 / 8) ^ t * ‖(![1 / 2, 0] : Fin 2 → ℝ)‖ := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1 / 2, 0] with hB
  have hf : IsFeasible B ![1 / 2, 1 / 2] ![1 / 2, 0] ![0, 1 / 4] := by
    refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
      fun i => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;> norm_num [hB, Fin.sum_univ_two]
  have hc : ∀ i, (1 - ![1 / 2, 0] i - ![0, 1 / 4] i) * ∑ j, B i j ≤ ![1 / 2, 1 / 2] i - 1 / 8 := by
    intro i
    fin_cases i <;> norm_num [hB, Fin.sum_univ_two]
  have := ((supermodular_upper_bound hf ∅).2 (1 / 8) (by norm_num) hc).2.2 P t
  norm_num at this ⊢
  exact this

-- Feasibility at the boundary: a row sum `1`, healing rates `0` and `1`, and `x₀ + r₀ = 1`.
example : IsFeasible (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![0, 1] ![1, 0] ![0, 1] := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩ <;> fin_cases i <;> (try fin_cases j) <;> norm_num [Fin.sum_univ_two]

-- Infection bound with removed mass on the infected node and unequal healing rates:
-- `M = !![1/2, 0; 1/2, 0]`, `(1 - M)⁻¹ = !![2, 0; 1, 1]` and `M + D - I = !![0, 0; 1/2, 0]`, so
-- the bound is `1 / 2`; applying the product to `x₀ + r₀` would give `3 / 4`, and the reversed
-- product `(1 - M)⁻¹ (M + D - I)` would give `1 / 4`.
example : infectionBound (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1]
    ![1 / 2, 0] ![1 / 4, 0] = 1 / 2 := by
  have hM : transitionMatrix (!![0, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 1]
      ![1 / 2, 0] ![1 / 4, 0] = !![1 / 2, 0; 1 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [transitionMatrix, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
        Matrix.one_apply]
  have hinv : (1 - !![1 / 2, 0; 1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![2, 0; 1, 1] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [infectionBound, hM, hinv]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, diagonal_apply,
    Matrix.one_apply]

-- New infections on the path `0 → 1 → 2` with healing rates `1, 1, 0` from `x₀ = (1, 0, 0)`:
-- `m` takes the values `(1, 0, 0)`, `(1, 1/2, 0)` and then `(1, 1/2, 1/4)` forever, so the number
-- of new infections is `3 / 4`; the value after one step, the largest single node and the
-- removed mass alone all give `1 / 2`.
example : newInfections (!![0, 0, 0; 1 / 2, 0, 0; 0, 1 / 2, 0] : Matrix (Fin 3) (Fin 3) ℝ)
    ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] = 3 / 4 := by
  set B : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1 / 2, 0, 0; 0, 1 / 2, 0] with hB
  have h1 : trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] 1 = (![0, 1 / 2, 0], ![1, 0, 0]) := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
      norm_num [trajectory, step, hB, mulVec, dotProduct, Fin.sum_univ_three]
  have hfix : step B ![1, 1, 0] (![0, 0, 1 / 4], ![1, 1 / 2, 0]) =
      (![0, 0, 1 / 4], ![1, 1 / 2, 0]) := by
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
      norm_num [step, hB, mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : ∀ t, trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] (t + 2) =
      (![0, 0, 1 / 4], ![1, 1 / 2, 0]) := by
    intro t
    induction t with
    | zero =>
      change step B ![1, 1, 0] (trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] 1) = _
      rw [h1]
      refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
        norm_num [step, hB, mulVec, dotProduct, Fin.sum_univ_three]
    | succ t ih =>
      simp only [trajectory] at ih ⊢
      rw [show t + 1 + 2 = (t + 2) + 1 by ring, Function.iterate_succ_apply', ih, hfix]
  have hm : ∀ i t, (trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] t).1 i +
      (trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] t).2 i ≤ ![1, 1 / 2, 1 / 4] i := by
    intro i t
    rcases t with _ | _ | t
    · fin_cases i <;> norm_num [trajectory]
    · rw [h1]; fin_cases i <;> norm_num
    · rw [h2]; fin_cases i <;> norm_num
  have hsup : ∀ (i : Fin 3) (t₀ : ℕ),
      (trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] t₀).1 i +
        (trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] t₀).2 i = ![1, 1 / 2, 1 / 4] i →
      (⨆ t, (trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] t).1 i +
        (trajectory B ![1, 1, 0] ![1, 0, 0] ![0, 0, 0] t).2 i) = ![1, 1 / 2, 1 / 4] i := by
    intro i t₀ ht₀
    refine le_antisymm (ciSup_le (hm i)) (le_ciSup_of_le ⟨![1, 1 / 2, 1 / 4] i, ?_⟩ t₀ ht₀.ge)
    rintro _ ⟨t, rfl⟩
    exact hm i t
  have hs0 := hsup 0 0 (by norm_num [trajectory])
  have hs1 := hsup 1 1 (by rw [h1]; norm_num)
  have hs2 := hsup 2 2 (by rw [h2 0]; norm_num)
  rw [newInfections, Fin.sum_univ_three, hs0, hs1, hs2]
  norm_num

end DomainsTest.Biology.Epidemiology.DiscreteNetworkSIREdgeDeletion
