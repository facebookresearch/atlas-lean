/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic

/-!
# Circuit classes

A circuit class over a signature: for all numbers of inputs and outputs, a set of circuits with that
many inputs and outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits

/-- A circuit class, indexed by the numbers of inputs and outputs. -/
abbrev CircuitClass (σ : Signature.{0}) := ∀ n m : ℕ, Set (Circuit σ n m)

end Cslib.RangeAvoidanceWanted
