/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.NormalizerLift

/-!
# The degree-five case for a kernel of order prime to five
-/

open DistinguishingSet

example {E : Type} [Group E] [Finite E] (π : E →* Equiv.Perm (Fin 5))
    (hs : Function.Surjective π)
    (hc : ∀ c : E, (∀ x ∈ π.ker, x * c = c * x) → c = 1)
    (hk : ¬5 ∣ Nat.card π.ker) : 16 ≤ Nat.card π.ker := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (symmetric_kernel_bound π hs hc (r := 5) (by simp)).resolve_left hk
