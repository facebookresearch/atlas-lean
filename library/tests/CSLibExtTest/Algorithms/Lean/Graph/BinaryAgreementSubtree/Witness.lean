/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree.Witness
meta import CSLibExt.Algorithms.Lean.Graph.BinaryAgreementSubtree.Witness

/-! Pruning contracts unary chains; invalid duplicate labels are not empty agreement. -/

namespace Cslib.Algorithms.Lean.BinaryAgreementSubtree.WitnessTests

open Finset MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

private abbrev x (i : Fin 4) := FreeMagma.of i
private abbrev A := ((x 0 * x 1) * x 2) * x 3
private abbrev B := (x 2 * x 3) * (x 1 * x 0)

example (k : ℕ) : MaximumAgreementSubtreeThreeTreesFeasible (decisionInstance A B k) ↔
    k ≤ (solve A B).card := (decision_iff (A := A) (B := B) (by simp [Unique,leaves])
      (by simp [Unique,leaves]) (by decide) (by decide) k).2

private def check : IO Unit := do
  unless prune {0,3} A == some (x 0 * x 3) && prune {1} A == some (x 1) do
    throw (IO.userError "unary paths did not contract")
  unless (checked (x 0 * x 0) B).isNone && checked (x 0) (x 2) == some (∅,none) do
    throw (IO.userError "malformed versus disjoint inputs")
  let some (Y,some R) := checked A B | throw (IO.userError "valid compatible input rejected")
  unless Y.card == 3 && leaves R == Y && (prune Y B).map family == some (family R) do
    throw (IO.userError "reconstructed tree is not an attaining agreement witness")

#eval check

end Cslib.Algorithms.Lean.BinaryAgreementSubtree.WitnessTests
