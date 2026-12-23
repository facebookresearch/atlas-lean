/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.SelectionProcessSymmetry
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Fixation probabilities without mutation

For a selection process without mutation, the probabilities of occupying the all-one state
converge. The limits are invariant under site symmetries.
-/

public section

namespace Domains.Biology.PopulationGenetics.SelectionProcessSymmetry.SelectionProcess

open Filter Topology

variable {G : Type*} [Fintype G] [DecidableEq G] (P : SelectionProcess G)

/-- **Symmetry of fixation probabilities without mutation.** Suppose the selection process `P`
assigns probability zero to every parentage map paired with a nonempty mutation set in every
state. There is a function `ρ` on states such that the probability of the all-one state after
`m` steps from `x` tends to `ρ x` as `m` tends to infinity. For every site symmetry `σ`,
`ρ x = ρ (x ∘ σ)`. States with a single `1` at equivalent sites also have equal limits.

Source: [B. Allen, *Symmetry in models of natural selection* (numbering of arXiv:2307.06495v1
(the version read): Section 4, pp. 9–10)][allen2023symmetry] for single mutants at equivalent
sites. Convergence and invariance for arbitrary initial states are proved here. -/
theorem exists_symmetric_fixation_probabilities
    (hμ : ∀ x α U, U ≠ ∅ → P.prob x α U = 0) :
    ∃ ρ : (G → Fin 2) → ℝ,
      (∀ x, Tendsto (fun m : ℕ => (P.transitionMatrix ^ m) x fun _ => 1) atTop (𝓝 (ρ x))) ∧
      (∀ σ ∈ P.symmetryGroup, ∀ x, ρ x = ρ (x ∘ σ)) ∧
      ∀ g h, P.Equivalent g h →
        ρ (fun l => if l = g then 1 else 0) = ρ (fun l => if l = h then 1 else 0) := by
  refine ⟨P.allOneOccupancyLim, ?_, fun σ hσ x => (P.allOneOccupancyLim_comp_perm hσ x).1.symm,
    fun _ _ hgh => P.allOneOccupancyLim_single_eq_of_equivalent hgh⟩
  intro x
  have hP : P.transitionMatrix ∈ Matrix.rowStochastic ℝ (G → Fin 2) := by
    refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
    · intro y z
      exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun U _ =>
        ite_nonneg (P.prob_nonneg y α U) le_rfl
    · intro y
      simp only [transitionMatrix, Matrix.of_apply, transition]
      rw [← P.sum_prob y, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      simp
  let a : G → Fin 2 := fun _ => 1
  have ha : P.transitionMatrix a a = 1 := by
    change P.transition a a = 1
    rw [transition, ← P.sum_prob a]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : U = ∅
    · subst U
      apply ite_eq_left
      funext g
      simp [next, a]
    · simp [hμ a α U hU]
  have hp (m : ℕ) := (Matrix.rowStochastic ℝ (G → Fin 2)).pow_mem hP m
  have hmono : Monotone fun m : ℕ => (P.transitionMatrix ^ m) x a := by
    refine monotone_nat_of_le_succ fun m => ?_
    rw [pow_succ, Matrix.mul_apply]
    simpa only [ha, mul_one] using
      Finset.single_le_sum (f := fun y => (P.transitionMatrix ^ m) x y * P.transitionMatrix y a)
        (fun y _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (hp m))
          (Matrix.nonneg_of_mem_rowStochastic hP)) (Finset.mem_univ a)
  refine tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup hmono ?_⟩
  exact ⟨1, Set.forall_mem_range.mpr fun m => Matrix.le_one_of_mem_rowStochastic (hp m)⟩

end Domains.Biology.PopulationGenetics.SelectionProcessSymmetry.SelectionProcess
