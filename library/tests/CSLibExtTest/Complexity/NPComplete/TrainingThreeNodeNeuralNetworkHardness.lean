/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction from SAT to TRAINING A 3-NODE NEURAL NETWORK -/

namespace CSLibExtTest.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkHardness

open MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.PolyManyOneRed satDec trainingThreeNodeNeuralNetworkDec :=
  satDec_polyManyOneRed_trainingThreeNodeNeuralNetwork

-- The empty family leaves the zero vector, the three unit vectors and the gadget, which some
-- network fits.
example : trainingSet [] = (3, [([false, false, false], true), ([true, false, true], true),
    ([false, true, true], true), ([true, true, true], false), ([true, false, false], false),
    ([false, true, false], false), ([false, false, true], false)]) := by decide

example : TrainingThreeNodeNeuralNetworkFeasible (trainingSet []) :=
  (feasible_iff (by simp)).mpr ⟨fun _ => false, by simp [Splits]⟩

-- An edge asks for an available color at each end and forbids a common one.
example : family [(7, 5)] = [[(7, 0), (7, 1), (7, 2)], [(5, 0), (5, 1), (5, 2)],
    [(7, 0), (5, 0), (0, 3)], [(7, 1), (5, 1), (0, 3)], [(7, 2), (5, 2), (0, 3)]] := by decide

-- A triangle has a proper 3-coloring, and the complete graph on four vertices has none.
example : TrainingThreeNodeNeuralNetworkFeasible
    (trainingSet (family [(0, 1), (0, 2), (1, 2)])) := by
  rw [feasible_iff fun S => isTriple_family (by decide), splits_family_iff]
  exact ⟨fun i => Fin.ofNat 3 i, by unfold Cslib.Complexity.Karp.ColProper; decide⟩

example : ¬ TrainingThreeNodeNeuralNetworkFeasible
    (trainingSet (family [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])) := by
  rw [feasible_iff fun S => isTriple_family (by decide), splits_family_iff]
  rintro ⟨f, hf⟩
  have key : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c = d := by decide
  exact hf (2, 3) (by simp) (key _ _ _ _ (hf (0, 1) (by simp)) (hf (0, 2) (by simp))
    (hf (0, 3) (by simp)) (hf (1, 2) (by simp)) (hf (1, 3) (by simp)))

-- One and the same map handles the empty conjunction, an empty clause, and a decoding failure.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    trainingThreeNodeNeuralNetworkDec (f (encodeCNF [])) = true ∧
    trainingThreeNodeNeuralNetworkDec (f (encodeCNF [[]])) = false ∧
    trainingThreeNodeNeuralNetworkDec (f []) = false := by
  obtain ⟨f, ht, h⟩ := satDec_polyManyOneRed_trainingThreeNodeNeuralNetwork
  refine ⟨f, ht, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkHardness
