/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.LatentFactorPoissonNetwork
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the latent-factor Poisson neighbourhood model.

Two genes and one latent component (`r = 1`):

* `U = (1 2)`, `W = (3)`: the edge weights are `u_sᵀ Wᵀ W u_t = 9 u_s u_t`, so `θ_01 = 18` and the
  diagonal entries are `9` and `36`; gene `1` is the one neighbour of gene `0`;
* `U = (1 -1)`, `W = (1)`: `θ_01 = -1 ≤ 0`, so a joint law exists, and the two genes are
  adjacent in its Markov graph;
* `U = (1 1)`, `W = (1)`: `θ_01 = 1`, and no joint law exists; three genes may all have weight `1`;
* with no observations (`n = 0`) the objective is the penalty alone. -/

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.GraphicalModels
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork
open MathlibExt.Probability.Statistics.ElasticNet
open Domains.Biology.Omics.LatentFactorPoissonNetwork

private def factorsA : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]

private def interactionA : Matrix (Fin 1) (Fin 1) ℝ := !![3]

example : edgeWeights factorsA interactionA 0 1 = 18 := by
  rw [edgeWeights_apply]
  simp [factorsA, interactionA, dotProduct, mulVec, Matrix.mul_apply]
  norm_num

example :
    edgeWeights factorsA interactionA 0 0 = 9 ∧ edgeWeights factorsA interactionA 1 1 = 36 := by
  simp [edgeWeights_apply, factorsA, interactionA, dotProduct, mulVec, Matrix.mul_apply]
  norm_num

example : (edgeWeights factorsA interactionA).rank ≤ 1 :=
  (edgeWeights_gram factorsA interactionA).2.2.2

example : neighbourhood factorsA interactionA 0 = {1} := by
  ext t
  fin_cases t <;>
    simp [neighbourhood, edgeWeights_apply, factorsA, interactionA, dotProduct, mulVec,
      Matrix.mul_apply]

-- A negative edge weight: the joint law exists and its Markov graph joins the two genes.
private def factorsB : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

private lemma edgeWeights_factorsB (s t : Fin 2) :
    edgeWeights factorsB 1 s t = if s = t then 1 else -1 := by
  fin_cases s <;> fin_cases t <;> simp [edgeWeights_apply, factorsB, dotProduct, mulVec]

private lemma nonpos_factorsB : ∀ s t : Fin 2, s ≠ t → edgeWeights factorsB 1 s t ≤ 0 := by
  intro s t hst
  simp [edgeWeights_factorsB, hst]

example (θ : Fin 2 → ℝ) :
    ∃ P : PMF (Fin 2 → ℕ), ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
      (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
        nodeLaw θ factorsB 1 s x :=
  ((latentPoisson_joint θ factorsB 1).2.1).2 nonpos_factorsB

example (θ : Fin 2 → ℝ) : (markovGraph (edgeWeights factorsB 1)).Adj 0 1 := by
  rw [((latentPoisson_markovGraph θ factorsB 1 nonpos_factorsB).2.2 0 1), edgeWeights_factorsB]
  simp

-- A positive edge weight: no joint law.
private def factorsC : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

example (θ : Fin 2 → ℝ) :
    ¬ ∃ P : PMF (Fin 2 → ℕ), ∀ s x, P.toMeasure {y | ∀ t, t ≠ s → y t = x t} ≠ 0 →
      (P.toMeasure[|{y | ∀ t, t ≠ s → y t = x t}]).map (fun y => y s) =
        nodeLaw θ factorsC 1 s x := by
  rw [(latentPoisson_joint θ factorsC 1).2.1]
  intro h
  have := h 0 1 (by decide)
  simp [edgeWeights_apply, factorsC, dotProduct, mulVec] at this
  norm_num at this

example : ¬ Summable (weight 0 (edgeWeights factorsC 1)) :=
  ((latentPoisson_positive_weights (Fin 2)).2 factorsC 1 (by
    simp [edgeWeights_apply, factorsC, dotProduct, mulVec])).2.2

-- The factorization allows the weight `1` between every pair of three genes.
example : ∃ (U : Matrix (Fin 1) (Fin 3) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ),
    ∀ s t, edgeWeights U W s t = 1 :=
  (latentPoisson_positive_weights (Fin 3)).1 1 one_pos

-- No observations: the objective is the penalty.
example (θ : Fin 2 → ℝ) (α lam : ℝ) (x : Fin 0 → Fin 2 → ℕ) :
    objective θ α lam x factorsA interactionA =
      α * (∑ s, elasticNetPenalty lam (factorsAᵀ s) +
        ∑ j, elasticNetPenalty lam (interactionAᵀ j)) := by
  simp [objective, nodeLoss]
