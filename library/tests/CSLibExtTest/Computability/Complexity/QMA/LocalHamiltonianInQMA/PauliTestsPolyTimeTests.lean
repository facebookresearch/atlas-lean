/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.PauliTestsPolyTime

/-! Regression tests for the polynomial-time preprocessing of the 2-local Hamiltonian verifier. -/

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.LocalHamiltonian
open Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess
open MetaMathlibExt.ComplexityTheory

-- Deduplication by a fold keeps first occurrences, and ranks count smaller entries.
example : dedupList [3, 1, 3, 2, 1] = [3, 1, 2] := rfl
example : rankOf [3, 1, 2] 3 = 2 := rfl
example : touchedList [(4, 2, []), (2, 7, [])] = [4, 2, 7] := rfl

-- The ranks agree with the ranks in the touched qubits.
example (terms : List LocalTerm) (k : ℕ) :
    rankOf (touchedList terms) k = qubitRank (touchedQubits terms) k := by
  rw [rankOf_eq, qubitRank_touchedList]

-- Encoded halves and quarters only scale the denominator.
example : halfEnc (true, 3, 5) = (true, 3, 10) := rfl
example : quarterEnc (false, 1, 2) = (false, 1, 8) := rfl

-- Signs and weights of an encoded coefficient: $-3/4$ at precision $2^3$.
example : coeffTestEnc 8 1 2 ((false, true), (true, false)) (true, 3, 4) =
    ((1, 2), ((false, true), (true, false)), true, 6) := rfl
-- A zero numerator is not negative, and weights are capped at $P$.
example : coeffTestEnc 8 1 2 ((false, false), (false, false)) (true, 0, 4) =
    ((1, 2), ((false, false), (false, false)), false, 0) := rfl
example : coeffTestEnc 8 1 2 ((false, false), (false, false)) (false, 5, 2) =
    ((1, 2), ((false, false), (false, false)), false, 8) := rfl

-- A term on one qubit has no tests; there are sixteen labels.
example : termTestsEnc 3 8 [0, 1] (1, 1, []) = [] := rfl
example : labData.length = 16 := rfl

-- The encoded lists of tests are the lists of tests of the verifier.
example (n : ℕ) (terms : List LocalTerm) (a b : RatEnc) :
    lhTestsEnc n (2 ^ weightBits n) terms a b = lhTests n terms a b :=
  lhTestsEnc_eq n terms a b

-- Polynomial time of the preprocessing and the layout.
example : IsPolyTime lhPreTotal := isPolyTime_lhPreTotal
example : IsPolyTime lhData := isPolyTime_lhData
example : IsPolyTime (fun x : List Bool => lhLayout x.length) := isPolyTime_lhLayout
example : IsPolyTime indexBits := isPolyTime_indexBits
example : IsPolyTime weightBits := isPolyTime_weightBits
example : IsPolyTime ancQubit := isPolyTime_ancQubit
example : IsPolyTime flagQubit := isPolyTime_flagQubit
example : IsPolyTime (fun n : ℕ => n + witnessCount n + extraCount n) := isPolyTime_regSize
example : IsPolyTime (fun x : List Bool => poolQubits x.length) := isPolyTime_poolQubits

-- An input that does not decode gives no data and the empty circuit.
example : lhPre [] = none := rfl
example : lhPreTotal [] = (false, 0, []) := rfl
example : lhGates [] = [] := by rw [lhGates_eq_lhPre]; rfl
