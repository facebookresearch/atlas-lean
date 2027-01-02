/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.AvoidInstance

/-!
# Tests of range avoidance instances

An instance records the lengths of its circuit. The output coordinates of every circuit are
computed in the class of all circuits, those of a circuit with an output are computed in no
circuit of the empty class, and a circuit without outputs satisfies the condition for every class.
-/

namespace CSLibExtTest.Computability.Circuit.AvoidInstance

open Cslib.Circuits Cslib.RangeAvoidanceWanted

example (σ : Signature.{0}) (n m : ℕ) (C : Circuit σ n m) :
    (AvoidInstance.mk n m C).n = n ∧ (AvoidInstance.mk n m C).m = m :=
  ⟨rfl, rfl⟩

-- Output `j` alone is computed by the circuit that keeps only that output.
example (σ : Signature.{0}) (ι : Interpretation σ Bool) {n m : ℕ} (C : Circuit σ n m) :
    OutputsIn ι (fun _ _ => Set.univ) C := fun j =>
  ⟨C.comapOutputs (fun _ => j), Set.mem_univ _, fun _ => rfl⟩

example (σ : Signature.{0}) (ι : Interpretation σ Bool) {n m : ℕ} (C : Circuit σ n (m + 1)) :
    ¬ OutputsIn ι (fun _ _ => ∅) C := fun h => by
  obtain ⟨D, hD, -⟩ := h 0
  exact hD

example (σ : Signature.{0}) (ι : Interpretation σ Bool) (𝒞 : CircuitClass σ) {n : ℕ}
    (C : Circuit σ n 0) : OutputsIn ι 𝒞 C :=
  fun j => j.elim0

end CSLibExtTest.Computability.Circuit.AvoidInstance
