/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.InclusionDependencyImplication

/-!
# Tests for unrestricted implication of inclusion dependencies via the chase

The seed has the single atom of distinct variables on the left-hand relation, and over the
natural numbers implication is read off the result of any chase sequence of the seed.
-/

open Cslib.Databases Cslib.Databases.INDChase

namespace CSLibExtTest.Databases.InclusionDependencyImplicationTests

variable {S : RelationalSchema}

example (σ : IND S) : (fun a => Sum.inr a) ∈ (seed σ).val σ.source := by
  rw [seed_val_source]
  rfl

example (deps : Set (IND S)) (σ : IND S) (s : FiniteChaseSequence deps (seed σ)) :
    Dependency.Implies ℕ (Dependency.inclusion '' deps) (.inclusion σ) ↔ HoldsIn σ s.result :=
  (implies_iff_holdsIn_chase_result ⟨Equiv.refl ℕ⟩ deps σ).1 s

example (deps : Set (IND S)) (σ : IND S) (s : InfiniteChaseSequence deps (seed σ))
    (h : HoldsIn σ s.result) :
    Dependency.Implies ℕ (Dependency.inclusion '' deps) (.inclusion σ) :=
  ((implies_iff_holdsIn_chase_result ⟨Equiv.refl ℕ⟩ deps σ).2 s).2 h

end CSLibExtTest.Databases.InclusionDependencyImplicationTests
