/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkDefs
import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkTrainingThreeNodeNeuralNetworkMemNP
import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TRAINING A 3-NODE NEURAL NETWORK is NP-complete

This module proves `trainingThreeNodeNeuralNetwork_npComplete`: TRAINING A 3-NODE NEURAL NETWORK
is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork

/-- **TRAINING A 3-NODE NEURAL NETWORK is NP-complete.** The decision problem TRAINING A 3-NODE
NEURAL NETWORK belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one
reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/satisfiability/`
`training-a-3-node-neural-network/training-three-node-neural-network-np-co.md`,
which gives no full reference (no DOI or public link) for its conference version and credits
[A. L. Blum and R. L. Rivest, *Training a 3-node neural network is NP-complete*][blum1992training]
(not read; unverified), and its conference version in *Advances in Neural Information
Processing Systems 1* (NIPS 1988), 494–501 (problem TRAINING A 3-NODE NEURAL NETWORK and its
Theorem) (not read; unverified). -/
public theorem trainingThreeNodeNeuralNetwork_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete trainingThreeNodeNeuralNetworkDec :=
  ⟨trainingThreeNodeNeuralNetwork_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_trainingThreeNodeNeuralNetwork⟩

end MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork
