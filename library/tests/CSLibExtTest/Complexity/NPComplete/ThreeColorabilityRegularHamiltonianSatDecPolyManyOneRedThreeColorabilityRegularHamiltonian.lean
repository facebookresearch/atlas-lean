/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianSatDecPolyManyOneRedThreeColorabilityRegularHamiltonian
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to regular Hamiltonian 3-colorability

The tests specialize the reduction at degrees four and six. Each specialization accepts a
satisfiable two-variable formula and rejects a contradictory formula and a truncated encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianSatDecPolyManyOneRedThreeColorabilityRegularHamiltonian

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian

private def satisfiableInput : List Bool :=
  encodeCNF [[(0, true), (1, false)], [(1, true)]]

private def contradictoryInput : List Bool :=
  encodeCNF [[(0, true)], [(0, false)], [(1, true)]]

private theorem acceptance (k : ℕ) (hk : 4 ≤ k) : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      threeColorabilityRegularHamiltonianDec k (f satisfiableInput) = true ∧
      threeColorabilityRegularHamiltonianDec k (f contradictoryInput) = false ∧
      threeColorabilityRegularHamiltonianDec k (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_threeColorabilityRegularHamiltonian k hk
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satisfiableInput, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, contradictoryInput]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    have ht : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have hf : v 0 = false := by simpa using hv [(0, false)] (by simp)
    exact Bool.noConfusion (ht.symm.trans hf)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      threeColorabilityRegularHamiltonianDec 4 (f satisfiableInput) = true ∧
      threeColorabilityRegularHamiltonianDec 4 (f contradictoryInput) = false ∧
      threeColorabilityRegularHamiltonianDec 4 (f [true]) = false :=
  acceptance 4 (by decide)

example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      threeColorabilityRegularHamiltonianDec 6 (f satisfiableInput) = true ∧
      threeColorabilityRegularHamiltonianDec 6 (f contradictoryInput) = false ∧
      threeColorabilityRegularHamiltonianDec 6 (f [true]) = false :=
  acceptance 6 (by decide)

end CSLibExtTest.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianSatDecPolyManyOneRedThreeColorabilityRegularHamiltonian
