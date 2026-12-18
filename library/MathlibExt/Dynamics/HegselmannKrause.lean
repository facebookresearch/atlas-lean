/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Networks.DeGroot
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Synchronous Hegselmann–Krause bounded-confidence opinion dynamics

The opinion trajectory of the synchronous Hegselmann–Krause model: at each step every agent
moves to the uniform average of the current opinions within a fixed Euclidean distance of its
own, written as one DeGroot step with a state-dependent weight matrix.

## Main definitions

- `WantedExt.Dynamics.HegselmannKrause.hegselmann_krause_opinion` : the trajectory from a given
  initial profile.

The declarations keep the full names under which they were stated with the wanted definition, so
their pages stay linked.

## References

- R. Hegselmann and U. Krause, *Opinion dynamics and bounded confidence: models, analysis and
  simulation* (2002).
- V. D. Blondel, J. M. Hendrickx and J. N. Tsitsiklis, *On Krause's multi-agent consensus model
  with state-dependent connectivity* (2009), Section II.
-/

@[expose] public section

namespace WantedExt.Dynamics.HegselmannKrause

open MathlibExt.Probability.Networks

/-- Confidence neighbourhood of agent `i` in opinion profile `x`: the agents whose
opinions lie within Euclidean distance `ε` of `x i`. -/
noncomputable def confidenceNeighbors {n d : ℕ} (ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => ‖x j - x i‖ ≤ ε)

/-- Hegselmann–Krause weight matrix of opinion profile `x`: row `i` puts uniform weight
`1 / |N i|` on the agents in the confidence neighbourhood `N i` of `i` and `0`
elsewhere. -/
noncomputable def confidenceWeights {n d : ℕ} (ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j =>
    if j ∈ confidenceNeighbors ε x i then
      ((confidenceNeighbors ε x i).card : ℝ)⁻¹
    else 0

/-- **Synchronous Hegselmann–Krause bounded-confidence opinion dynamics.** For `n ≥ 1`
agents with opinions in `ℝ^d` (`d ≥ 1`) and confidence radius `ε > 0`, the opinion
trajectory starting from `x₀`: `x 0 = x₀`, and each agent's next opinion is the uniform
average of the current opinions within Euclidean distance `ε` of its own — stated
coordinate-wise as one DeGroot step (`degrootOpinion · · 1`) with the state-dependent
weight matrix `confidenceWeights ε (x t)`.

Sources: R. Hegselmann and U. Krause, "Opinion dynamics and bounded confidence: models,
analysis and simulation", Journal of Artificial Societies and Social Simulation 5 (2002),
no. 3, paper 2, https://www.jasss.org/5/3/2.html; V. D. Blondel, J. M. Hendrickx and
J. N. Tsitsiklis, "On Krause's multi-agent consensus model with state-dependent
connectivity", IEEE Transactions on Automatic Control 54 (2009), no. 11, 2586–2597,
Section II, https://doi.org/10.1109/TAC.2009.2024564. -/
@[nolint unusedArguments defsWithUnderscore]
public noncomputable def hegselmann_krause_opinion {n d : ℕ} [NeZero n] [NeZero d]
    (ε : ℝ) (hε : 0 < ε) (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    {x : ℕ → Fin n → EuclideanSpace ℝ (Fin d) //
      x 0 = x₀ ∧
      ∀ (t : ℕ) (i : Fin n) (k : Fin d), x (t + 1) i k =
        degrootOpinion (confidenceWeights ε (x t)) (fun j => x t j k) 1 i} :=
  let step := fun (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) =>
    (WithLp.toLp 2 (fun k : Fin d =>
      degrootOpinion (confidenceWeights ε y) (fun j => y j k) 1 i) :
        EuclideanSpace ℝ (Fin d))
  ⟨fun t => Nat.rec x₀ (fun _ y => step y) t, rfl, fun _ _ _ => rfl⟩

end WantedExt.Dynamics.HegselmannKrause
