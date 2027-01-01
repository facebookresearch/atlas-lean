/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.LocalTest

/-!
# Tests for local test identities

The two queries read the same bit. The identity proof passes only on the true seed.
-/

namespace LocalTestWanted

private def repeated : LocalTest Bool Bool Bool (Fin 2) where
  query ri := ri.1
  decision _ a := a 0 && a 1

example (r : Bool) : repeated.passes id r ↔ r = true := by
  rw [(local_test_wanted.1 repeated id).1]
  simp [repeated]

example : repeated.acceptanceProb id = 1 / 2 := by
  rw [(local_test_wanted.1 repeated id).2.1]
  rw [Fintype.sum_bool]
  simp [repeated]

example (r : Bool) : (repeated.queryTrace r).length = 2 := by
  simpa using (local_test_wanted.1 repeated id).2.2.1 r

example : uniformSeedInformation Bool = 1 := by
  rw [(local_test_wanted.1 repeated id).2.2.2]
  simp

example (n : ℕ) : (blrLocalTest n).acceptanceProb (fun _ => true) = 1 := by
  rw [local_test_wanted.{0, 0, 0, 0}.2]
  simp [BooleanCube.blrAcceptProb, BooleanCube.cubeVal]

end LocalTestWanted
