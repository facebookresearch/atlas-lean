/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GraphicalModels.PoissonMarkovNetwork
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the Poisson Markov network.

* on three nodes, `CondIndepGivenRest` unfolds to Mathlib's `CondIndepFun` given the other
  coordinate.

The rest is on two nodes, `0 < 1`:

* the empty configuration has weight `1`;
* only the entry `Θ 0 1` above the diagonal enters the weight: `!![0, -1; 5, 0]` is summable,
  though its entry `5` below the diagonal is positive, and `!![0, 1; 0, 0]` is not;
* with no interaction (`Θ = 0`) the two counts are conditionally independent and each node
  conditional is Poisson with mean `e^{θ_s}`; with the symmetric interaction `-1` they are not
  independent, and the nodes are adjacent in the Markov graph;
* the node mean at `x = (0, 2)` with `θ = (1, 0)` and interaction `-1` is `e^{1 - 2}`;
* a law with the Poisson node conditionals exists for the interaction `-1`, not for `+1`. -/

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.GraphicalModels
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork

example (θ : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) : weight θ Θ 0 = 1 := by
  simp [weight]

example : Summable (weight (0 : Fin 2 → ℝ) !![0, -1; 5, 0]) := by
  rw [summable_weight_iff]
  intro s t hst
  fin_cases s <;> fin_cases t <;> simp_all

example : ¬ Summable (weight (0 : Fin 2 → ℝ) !![0, 1; 0, 0]) := by
  rw [summable_weight_iff]
  intro h
  have := h 0 1 (by decide)
  norm_num at this

-- `CondIndepGivenRest` is Mathlib's conditional independence given the other coordinates.
example (μ : Measure (Fin 3 → ℕ)) [IsFiniteMeasure μ] :
    CondIndepGivenRest μ 0 1 ↔
      CondIndepFun (MeasurableSpace.comap
          (({v | v ≠ 0 ∧ v ≠ 1} : Set (Fin 3)).domRestrict (π := fun _ => ℕ)) inferInstance)
        (Set.measurable_restrict _).comap_le (fun y : Fin 3 → ℕ => y 0) (fun y => y 1) μ :=
  Iff.rfl

-- The independent model: no interaction.
private lemma isSymm_zero_two : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := Matrix.isSymm_zero

private lemma summable_zero_two (θ : Fin 2 → ℝ) :
    Summable (weight θ (0 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  (summable_weight_iff θ 0).2 fun _ _ _ => le_rfl

example (θ : Fin 2 → ℝ) :
    CondIndepGivenRest (joint θ 0 (summable_zero_two θ)).toMeasure 0 1 :=
  (condIndepGivenRest_joint_iff θ isSymm_zero_two (summable_zero_two θ) (by decide)).2 rfl

example (θ : Fin 2 → ℝ) (x : Fin 2 → ℕ) :
    ((joint θ 0 (summable_zero_two θ)).toMeasure[|{y | ∀ t, t ≠ 0 → y t = x t}]).map
        (fun y => y 0) = poissonMeasure ⟨Real.exp (θ 0), (Real.exp_pos _).le⟩ := by
  rw [cond_map_eval_joint θ isSymm_zero_two]
  congr 1
  ext
  simp [coe_condMean]
  rfl

-- The symmetric interaction `-1`.
private def negTwo : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]

private lemma isSymm_negTwo : negTwo.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma summable_negTwo (θ : Fin 2 → ℝ) : Summable (weight θ negTwo) := by
  rw [summable_weight_iff]
  intro s t hst
  fin_cases s <;> fin_cases t <;> simp_all [negTwo]

example (θ : Fin 2 → ℝ) :
    ¬ CondIndepGivenRest (joint θ negTwo (summable_negTwo θ)).toMeasure 0 1 := by
  rw [condIndepGivenRest_joint_iff θ isSymm_negTwo (summable_negTwo θ) (by decide)]
  simp [negTwo]

example : (markovGraph negTwo).Adj 0 1 := by
  rw [markovGraph_adj isSymm_negTwo]
  simp [negTwo]

example : (condMean ![1, 0] negTwo 0 ![0, 2] : ℝ) = Real.exp (1 - 2) := by
  rw [coe_condMean]
  congr 1
  simp [negTwo, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
  norm_num

example (θ : Fin 2 → ℝ) :
    ∃ P : PMF (Fin 2 → ℕ), ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
      (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
        poissonMeasure (condMean θ negTwo s x) := by
  rw [exists_cond_eq_poissonMeasure_iff θ isSymm_negTwo]
  intro s t hst
  fin_cases s <;> fin_cases t <;> simp_all [negTwo]

example (θ : Fin 2 → ℝ) :
    ¬ ∃ P : PMF (Fin 2 → ℕ), ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
      (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
        poissonMeasure (condMean θ (-negTwo) s x) := by
  rw [exists_cond_eq_poissonMeasure_iff θ (by
    rw [Matrix.IsSymm, Matrix.transpose_neg, isSymm_negTwo.eq])]
  intro h
  have := h 0 1 (by decide)
  norm_num [negTwo] at this
