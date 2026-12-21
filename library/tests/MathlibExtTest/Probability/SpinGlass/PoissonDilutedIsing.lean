/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SpinGlass.PoissonDilutedIsing

/-! # Tests for the Poisson-diluted Ising model -/

open MeasureTheory MathlibExt.Probability.PoissonDilutedIsing
open MathlibExt.Probability.SherringtonKirkpatrick (spin)

variable {N p : ℕ+} (α : ℝ) (hα : 0 < α) (ν : Measure (Interaction p))
  [IsProbabilityMeasure ν] (h : Fin N → ℝ)

-- No edges: even the first table has no effect.
example (edges : ℕ → Interaction p × (Fin p → Fin N)) (σ : Fin N → Bool) :
    (model α hα ν h).logWeight (0, edges) σ = ∑ i, h i * spin (σ i) := by
  simp [model]

-- All inputs of a single edge may refer to the same site.
example (θ : Interaction p) (i : Fin N) (σ : Fin N → Bool) :
    (model α hα ν h).logWeight (1, fun _ => (θ, fun _ => i)) σ =
      θ (fun _ => σ i) + ∑ j, h j * spin (σ j) := by
  simp [model, Function.comp_def]

example (b : Bool) : (model α hα ν h).cavityMass 0 b = 1 / 2 := by
  simp [model]

-- At arity one there is no input left to average over, even for a nonzero trial field.
example (μ : Measure (Interaction 1)) [IsProbabilityMeasure μ] (θ : Interaction 1)
    (x : Fin 1 → ℝ) (b : Bool) :
    (model α hα μ h).message θ x 0 b = Real.exp (θ (fun _ => b)) := by
  have : Subsingleton (Fin (1 : ℕ+)) := inferInstanceAs (Subsingleton (Fin 1))
  have hs : Finset.univ.filter (fun s : Fin (1 : ℕ+) → Bool => s 0 = b) = {fun _ => b} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun e => funext fun i => (congrArg s (Subsingleton.elim i 0)).trans e,
      fun e => congrFun e 0⟩
  have he : (Finset.univ : Finset (Fin (1 : ℕ+))).erase 0 = ∅ := by
    exact Finset.eq_empty_of_forall_notMem fun i hi =>
      (Finset.mem_erase.mp hi).1 (Subsingleton.elim i 0)
  simp only [model, hs, he, Finset.prod_empty, mul_one, Finset.sum_singleton]
