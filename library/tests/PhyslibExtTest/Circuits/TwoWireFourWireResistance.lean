/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.TwoWireFourWireResistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-wire and four-wire resistance readings

A circuit with a unit current, a specimen of resistance `2` and force leads of resistances `-3` and
`3` satisfies the branch equations. The general readings apply to it, although a lead resistance is
negative: the two leads cancel, so the two-wire reading equals the specimen resistance and shows no
excess. A circuit with nonnegative leads `1` and `3` satisfies the wanted statement's hypotheses.
-/

open PhyslibExt.Circuits.LinearMNAStamping
open WantedExt.Physics

namespace PhyslibExtTest.Circuits.TwoWireFourWireResistance

/-- Node potentials for the unit current, specimen `2` and force leads `-3` and `3`: node `3` is
grounded, and the sense nodes `4` and `5` sit at the specimen terminals `1` and `2`. -/
private def testV : Fin 6 → ℝ := ![2, 5, 3, 0, 5, 3]

/-- Branch voltages for the same circuit: the three force drops, and none on the sense leads. -/
private def testVb : Fin 5 → ℝ := ![-3, 2, 3, 0, 0]

/-- The circuit with the unit current, specimen `2`, force leads `-3` and `3` and sense leads `7`
and `8` satisfies the branch equations. -/
private theorem testCircuit : satisfiesBranchEquations
    (physicalIncidence
      (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
      (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
    Finset.univ ∅ ∅ ∅ ![-3, 2, 3, 7, 8] 0 0 0 3
    (fun _ => ![1, 0, 0, -1, 0, 0])
    (fun _ => testV) (fun _ => testVb) (fun _ => ![1, 1, 1, 0, 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    norm_num [testV]
  · intro t
    ext e
    fin_cases e <;> norm_num [testV, testVb, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_succ, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t
    ext n
    fin_cases n <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t e he
    fin_cases e <;> norm_num [testVb]
  · intro t e he
    simp at he
  · intro t e he
    simp at he
  · intro t e he
    simp at he

/-- With force leads `-3` and `3`, outside the wanted statement's hypotheses, the two-wire reading
equals the specimen resistance `2`, and the four-wire reading is `2` too. -/
example : (testV 0 - testV 3) / 1 = 2 ∧ (testV 4 - testV 5) / 1 = 2 := by
  obtain ⟨-, -, -, h₂, h₄, -, -⟩ :=
    twoWireFourWire_readings 1 2 (-3) 3 7 8 one_ne_zero (fun _ => testV) (fun _ => testVb)
      testCircuit 0
  exact ⟨by rw [h₂]; norm_num, h₄⟩

/-- With force leads `-3` and `3` the two-wire reading shows no excess over the specimen
resistance, since the lead resistances sum to `0`. -/
example : ¬ (2 : ℝ) < (testV 0 - testV 3) / 1 := by
  obtain ⟨-, -, -, -, -, hex, -⟩ :=
    twoWireFourWire_readings 1 2 (-3) 3 7 8 one_ne_zero (fun _ => testV) (fun _ => testVb)
      testCircuit 0
  rw [hex]
  norm_num

/-- Node potentials for the unit current, specimen `2` and force leads `1` and `3`. -/
private def testVpos : Fin 6 → ℝ := ![6, 5, 3, 0, 5, 3]

/-- Branch voltages for the circuit with force leads `1` and `3`. -/
private def testVbpos : Fin 5 → ℝ := ![1, 2, 3, 0, 0]

/-- The circuit with the unit current, specimen `2`, force leads `1` and `3` and sense leads `7`
and `8` satisfies the branch equations. -/
private theorem testCircuitPos : satisfiesBranchEquations
    (physicalIncidence
      (![0, 1, 2, 4, 2] : Fin 5 → Fin 6)
      (![1, 2, 3, 1, 5] : Fin 5 → Fin 6))
    Finset.univ ∅ ∅ ∅ ![1, 2, 3, 7, 8] 0 0 0 3
    (fun _ => ![1, 0, 0, -1, 0, 0])
    (fun _ => testVpos) (fun _ => testVbpos) (fun _ => ![1, 1, 1, 0, 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    norm_num [testVpos]
  · intro t
    ext e
    fin_cases e <;> norm_num [testVpos, testVbpos, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fin.sum_univ_succ, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t
    ext n
    fin_cases n <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, physicalIncidence,
      MathlibExt.Combinatorics.Graph.ArcNetwork.incidenceMatrix]
  · intro t e he
    fin_cases e <;> norm_num [testVbpos]
  · intro t e he
    simp at he
  · intro t e he
    simp at he
  · intro t e he
    simp at he

/-- With nonnegative force leads `1` and `3`, the wanted statement gives a two-wire reading of
`6`, an excess of `4` over the four-wire reading `2`. -/
example : (testVpos 0 - testVpos 3) / 1 = 6 ∧ (testVpos 4 - testVpos 5) / 1 = 2 := by
  obtain ⟨-, -, -, h₂, h₄, -, -⟩ :=
    twoWireFourWire_resistance 1 2 1 3 7 8 one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (fun _ => testVpos) (fun _ => testVbpos) testCircuitPos 0
  exact ⟨by rw [h₂]; norm_num, h₄⟩

end PhyslibExtTest.Circuits.TwoWireFourWireResistance
