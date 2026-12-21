/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.DiscriminatorySigmoidal
import Mathlib.Analysis.SpecialFunctions.Sigmoid

namespace Cslib.MachineLearning.Cybenko

open MeasureTheory Filter Topology CSLibExt.MachineLearning.NeuralNetworks

-- The logistic function `t ↦ 1 / (1 + exp (-t))` is sigmoidal.
example : IsSigmoidal Real.sigmoid :=
  ⟨Real.tendsto_sigmoid_atTop, Real.tendsto_sigmoid_atBot⟩

-- No constant function is sigmoidal: its limits at `+∞` and `-∞` agree.
example (c : ℝ) : ¬ IsSigmoidal fun _ => c := fun h =>
  zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds h.2).symm.trans
    (tendsto_nhds_unique tendsto_const_nhds h.1))

-- For `1 ≤ n`, the bundled notions are the general ones.
example (n : ℕ) (hn : 1 ≤ n) :
    (discriminatorySigmoidalDefs n hn).1 =
      ⟨IsSigmoidal, IsDiscriminatory n, singleHiddenLayerSuperpositions n⟩ :=
  rfl

-- A single ridge function is a superposition with one term.
example (n : ℕ) (σ : ℝ → ℝ) (y : Fin n → ℝ) (θ : ℝ) :
    ridgeFunction σ n y θ ∈ singleHiddenLayerSuperpositions n σ :=
  ⟨1, le_rfl, fun _ => 1, fun _ => θ, fun _ => y, fun x => by simp⟩

-- The zero function is discriminatory in no dimension: the Dirac mass at the origin of the cube
-- is a nonzero measure that annihilates each of its ridge functions.
example (n : ℕ) : ¬ IsDiscriminatory n 0 := by
  intro h
  let x₀ : ↥(unitCube n) := ⟨0, Set.mem_univ_pi.2 fun _ => by simp⟩
  have h0 : ∀ y θ, ridgeFunction 0 n y θ = 0 := fun _ _ => rfl
  have hμ := h (Measure.dirac x₀).toSignedMeasure
    (fun y θ => by simp [h0, VectorMeasure.Integrable])
    (fun y θ => by simp [h0])
  have := congrArg (fun μ : SignedMeasure ↥(unitCube n) => μ Set.univ) hμ
  simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at this

-- In dimension `0`, which the bundled definition excludes, the cube is a single point and the
-- constant function `1` is discriminatory.
example : IsDiscriminatory 0 fun _ => 1 := by
  intro μ _ h
  have hu : μ Set.univ = 0 := by simpa [ridgeFunction] using h 0 0
  ext s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hs' : s = Set.univ := Set.eq_univ_of_forall fun z => Subsingleton.elim x z ▸ hx
    simp [hs', hu]

end Cslib.MachineLearning.Cybenko
