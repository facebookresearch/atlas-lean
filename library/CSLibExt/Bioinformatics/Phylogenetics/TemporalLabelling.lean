/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic

/-!
# Temporal labellings of phylogenetic networks

Time constraints for a directed network with designated reticulation vertices.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics

/-- **Time consistency.** A network with vertex set $V$, arc relation $A$ and designated
reticulations $H$ is time-consistent if its vertices admit natural number times such that each
arc into $H$ has equal times at its ends and time increases strictly along every other arc.
This tests the time constraints alone, without imposing any degree conditions. -/
def AdmitsTemporalLabelling {V : Type*} (adj : V → V → Prop) (hybrid : V → Prop) : Prop :=
  ∃ t : V → ℕ, ∀ u v, adj u v → (hybrid v → t u = t v) ∧ (¬ hybrid v → t u < t v)

end Cslib.Bioinformatics.Phylogenetics
