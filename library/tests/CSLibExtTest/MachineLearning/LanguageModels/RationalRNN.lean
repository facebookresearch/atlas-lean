/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.RationalRNN
import Mathlib.Tactic.NormNum

/-! # Tests for rational single-layer recurrent neural networks -/

open Matrix Cslib.MachineLearning.LanguageModels

-- The boundary symbol pads both ends of a word: `s₀ = s₃ = ⊣` for `s = s₁s₂`.
example : paddedSymbol [true, false] 0 = none ∧ paddedSymbol [true, false] 1 = some true ∧
    paddedSymbol [true, false] 2 = some false ∧ paddedSymbol [true, false] 3 = none := by
  simp [paddedSymbol]

/-- A one-neuron network over a one-letter alphabet: `h₋₁ = 0`, `W = 1`, `b_⊣ = 1` and `b_a = -2`
for the letter `a`. -/
private def oneNeuron : RationalRNN Unit (Fin 1) where
  init := fun _ => 0
  W := fun _ _ => 1
  bias := fun a _ => a.elim 1 fun _ => -2
  E := 0
  d := 0

-- On the word `a`, the ReLU states are `h₋₁ = 0`, `h₀ = relu (0 + 1) = 1` and
-- `h₁ = relu (1 - 2) = 0`.
example : oneNeuron.reluHiddenState [()] 0 0 = 0 ∧ oneNeuron.reluHiddenState [()] 1 0 = 1 ∧
    oneNeuron.reluHiddenState [()] 2 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [oneNeuron, RationalRNN.reluHiddenState, RationalRNN.hiddenState, paddedSymbol,
      Cslib.MachineLearning.DepthSeparation.relu, mulVec, dotProduct, Matrix.map, Matrix.of_apply]

-- The saturated linear activation clips to `[0, 1]`.
example : saturatedLinear 2 = 1 ∧ saturatedLinear (-1) = 0 ∧ saturatedLinear (1 / 2) = 1 / 2 := by
  norm_num [saturatedLinear]

-- With saturation, the second state on the word `a` is again `0`, and the first is `1`.
example : oneNeuron.saturatedHiddenState [()] 1 0 = 1 ∧
    oneNeuron.saturatedHiddenState [()] 2 0 = 0 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [oneNeuron, RationalRNN.saturatedHiddenState, RationalRNN.hiddenState, paddedSymbol,
      saturatedLinear, mulVec, dotProduct, Matrix.map, Matrix.of_apply]

-- A network may have no hidden neurons; its hidden states are then the empty vector.
example (R : RationalRNN Bool (Fin 0)) (s : List Bool) (t : ℕ) :
    R.reluHiddenState s t = fun i => i.elim0 := by
  funext i
  exact i.elim0
