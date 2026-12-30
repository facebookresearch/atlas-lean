/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.NeuralNetworks.SobolevUnitBall

/-!
# Tests for the Sobolev unit ball on the cube

The zero function lies in every Sobolev unit ball.
-/

public section

namespace CSLibExtTest.MachineLearning.NeuralNetworks.SobolevUnitBall

open Cslib.MachineLearning MathlibExt.Analysis.PDE.CylinderSobolev

example (n d : ℕ) : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ sobolevUnitBall n d :=
  mem_sobolevUnitBall.2
    ⟨memSobolevOn_zero _ _ _, fun α _ => by rw [weakDerivNorm_zero]; exact zero_le_one⟩

end CSLibExtTest.MachineLearning.NeuralNetworks.SobolevUnitBall
