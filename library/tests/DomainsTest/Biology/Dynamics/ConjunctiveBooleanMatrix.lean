/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ConjunctiveBooleanMatrix

/-! Small networks distinguishing universal and existential inputs, including their orientation. -/

namespace ConjunctiveBooleanNetworkTest

open ConjunctiveBooleanNetwork Set

-- The complete dependency graph has no empty row. An inactive input forces both outputs off.
example : (rowInputs (Matrix.of fun _ _ : Bool => (1 : ℕ))).core {false} = ∅ := by
  ext i
  simp [SetRel.mem_core, rowInputs, Bool.forall_bool]

-- An empty AND is true; the ordinary matrix action on the same row is false.
example (X : Set Unit) :
    (rowInputs (0 : Matrix Unit Unit ℕ)).core X = univ ∧
      (rowInputs (0 : Matrix Unit Unit ℕ)).preimage X = ∅ := by
  constructor <;> ext i <;> simp [rowInputs]

-- Only false feeds true. The row for false is empty and hence turns on regardless of input.
example :
    let A : Matrix Bool Bool ℕ := Matrix.of fun i j => if i && !j then 1 else 0
    (rowInputs A).core {true} = {false} ∧ (rowInputs A).preimage {false} = {true} := by
  constructor <;> ext i <;> cases i <;>
    simp [rowInputs, Bool.forall_bool]

-- The swap network really has a period-two orbit, not merely a period bound.
example :
    let A : Matrix Bool Bool ℕ := Matrix.of fun i j => if i = j then 0 else 1
    let f := (rowInputs A).core
    f {true} = {false} ∧ f {false} = {true} := by
  constructor <;> ext i <;> cases i <;> simp [SetRel.mem_core, rowInputs, Bool.forall_bool]

-- Primitivity holds already at the first power of this concrete matrix.
example :
    let A : Matrix Bool Bool ℕ := Matrix.of fun _ _ => 1
    Function.periodicPts (rowInputs A).core = {∅, univ} := by
  dsimp only
  exact (periodicPts_of_positive_power _ (k := 1) Nat.one_pos (by simp)).1

end ConjunctiveBooleanNetworkTest
