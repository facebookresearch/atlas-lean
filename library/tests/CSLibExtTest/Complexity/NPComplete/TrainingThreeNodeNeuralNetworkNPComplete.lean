/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkNPComplete
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the NP-completeness of TRAINING A 3-NODE NEURAL NETWORK -/

namespace CSLibExtTest.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkNPComplete

open MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork

example :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete trainingThreeNodeNeuralNetworkDec :=
  trainingThreeNodeNeuralNetwork_npComplete

-- The same as NP-completeness in the sense of `Cslib.Complexity.NPComplete`.
example : Cslib.Complexity.NPComplete trainingThreeNodeNeuralNetworkDec :=
  trainingThreeNodeNeuralNetwork_npComplete

-- Membership in NP and NP-hardness.
example : trainingThreeNodeNeuralNetworkDec ∈ Cslib.Complexity.NP :=
  trainingThreeNodeNeuralNetwork_npComplete.1

example : Cslib.Complexity.NPHard trainingThreeNodeNeuralNetworkDec :=
  trainingThreeNodeNeuralNetwork_npComplete.2

-- SAT reduces to TRAINING A 3-NODE NEURAL NETWORK through NP-hardness.
example :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec trainingThreeNodeNeuralNetworkDec :=
  trainingThreeNodeNeuralNetwork_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end CSLibExtTest.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkNPComplete
