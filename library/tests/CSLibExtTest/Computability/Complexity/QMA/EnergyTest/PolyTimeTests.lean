/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTime

/-!
# Tests: polynomial-time generation of the energy test circuit
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.EnergyTest.PolyTimeTests

set_option autoImplicit false

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open Cslib.Complexity.Classes.QMA.EnergyTest

-- Pauli tests carry the canonical encoding of their tuple type.
example : BitstringEncoding PauliTest := inferInstance

-- The unary form with unary lengths given as lists of Booleans.
example : IsPolyTime (fun p : ℕ × List Bool × List Bool × ℕ × ℕ × List ℕ × List PauliTest =>
    energyTestCircuit p.1 p.2.1.length p.2.2.1.length p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2) :=
  isPolyTime_energyTestCircuit_unary

-- A caller that reads every size parameter off a unary length `n`: here
-- `m = K = R = n`, the answer and flag qubits are `1, 2` and the pool is `3, ..., n + 2`.
example : IsPolyTime (fun p : List Bool × List PauliTest =>
    energyTestCircuit p.1.length p.1.length p.1.length 1 2
      ((List.range p.1.length).map (fun k => 3 + k)) p.2) := by
  have hn : PolyRaw (fun p : List Bool × List PauliTest => p.1.length) :=
    PolyTime.length PolyRaw.fst
  have hr := PolyRaw.comp (PolyRaw.fst (α := List Bool) (β := List PauliTest))
    (PolyRaw.rangeLength (α := Bool))
  have hpool : PolyRaw (fun p : List Bool × List PauliTest =>
      (List.range p.1.length).map (fun k => 3 + k)) :=
    PolyRaw.listMap (f := fun _ k => 3 + k) hr (PolyTime.add (PolyRaw.const 3) PolyRaw.snd)
  exact (polyRaw_energyTestCircuit hn hn hn (PolyRaw.const 1) (PolyRaw.const 2) hpool
    PolyRaw.snd hr hr).isPolyTime

-- The multiply-controlled NOT ladder agrees with its list expression.
example : mcnotGates [1, 2, 3, 4] 5 [6, 7] = mcnotList [1, 2, 3, 4] 5 [6, 7] :=
  mcnotGates_eq_mcnotList _ _ _

-- Too few ancillas: both forms keep the outer Toffoli pair and drop the final Toffoli list.
example : mcnotList [1, 2, 3, 4] 5 [6] =
    toffoliGates 1 2 6 ++ toffoliGates 1 2 6 := by
  simp [mcnotList, ladderTriples, ladderPairs, ladderBlock]

#print axioms polyRaw_energyTestCircuit
#print axioms polyRaw_energyTestCircuit_of_le
#print axioms isPolyTime_energyTestCircuit_unary
#print axioms not_isPolyTime_energyTestCircuit_binary
#print axioms mcnotGates_eq_mcnotList
#print axioms ctrlCore_eq_ctrlCoreList
#print axioms polyRaw_pcnotGates
#print axioms polyRaw_selectGates

end Cslib.Complexity.Classes.QMA.EnergyTest.PolyTimeTests
