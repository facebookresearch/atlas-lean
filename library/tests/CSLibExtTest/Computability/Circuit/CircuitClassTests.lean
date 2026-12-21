/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.CircuitClass

/-!
# Tests of circuit classes

The class of all circuits and the empty class are circuit classes.
-/

namespace CSLibExtTest.Computability.Circuit.CircuitClass

open Cslib.Circuits Cslib.RangeAvoidanceWanted

example (σ : Signature.{0}) : CircuitClass σ := fun _ _ => Set.univ

example (σ : Signature.{0}) (n m : ℕ) (C : Circuit σ n m) :
    C ∈ (fun _ _ => Set.univ : CircuitClass σ) n m :=
  Set.mem_univ C

end CSLibExtTest.Computability.Circuit.CircuitClass
