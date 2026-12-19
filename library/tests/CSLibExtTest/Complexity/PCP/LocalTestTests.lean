/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.PCP.LocalTest

/-!
# Tests of nonadaptive local tests

A test passes on a seed exactly when its decision accepts the answers it reads, and the query
trace of a seed lists one position per query index.
-/

namespace CSLibExtTest.Complexity.PCP.LocalTest

open LocalTestWanted

example {P Γ R Q : Type*} (T : LocalTest P Γ R Q) (π : P → Γ) (r : R) :
    T.passes π r ↔ T.decision r (fun i => π (T.query (r, i))) = true :=
  Iff.rfl

example {P Γ R Q : Type*} [Fintype Q] (T : LocalTest P Γ R Q) (r : R) :
    (T.queryTrace r).length = Fintype.card Q := by
  simp [LocalTest.queryTrace]

/-- The test on one-bit proofs that reads position `()` twice and accepts when the two reads agree
passes on every seed. -/
example (π : Unit → Bool) (r : Unit) :
    (LocalTest.mk (Q := Fin 2) (fun _ => ()) (fun _ a => a 0 == a 1)).passes π r := by
  simp [LocalTest.passes]

end CSLibExtTest.Complexity.PCP.LocalTest
