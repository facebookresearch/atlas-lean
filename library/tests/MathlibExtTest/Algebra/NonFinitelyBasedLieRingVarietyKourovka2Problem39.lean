/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.NonFinitelyBasedLieRingVarietyKourovka2Problem39

/-! # Tests for the variety of Lie rings without a finite basis of identities -/

namespace MathlibExtTest.Algebra.NonFinitelyBasedLieRingVarietyKourovka2Problem39

open MathlibExt.Algebra.VarietyIdentitiesShared
open MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39Wanted

-- The theorem written out: every finite set of identities of `L` holds in some Lie ring in which
-- another identity of `L` fails.
example : ∃ (L : Type) (_ : LieRing L), ∀ B : Finset (FreeLieAlgebra ℤ ℕ),
    (∀ w ∈ B, IsLieIdentity L w) → ∃ (M : Type) (_ : LieRing M),
      (∀ w ∈ B, IsLieIdentity M w) ∧ ∃ w, IsLieIdentity L w ∧ ¬ IsLieIdentity M w := by
  obtain ⟨L, _, h⟩ := nonFinitelyBasedLieRingVarietyExists_holds
  refine ⟨L, inferInstance, fun B hB => ?_⟩
  by_contra! H
  exact h ⟨B, hB, fun M _ hM => H M _ hM⟩

-- Not every Lie ring has this property: `x₀` alone implies all identities of a trivial Lie ring.
example (L : Type) [LieRing L] [Subsingleton L] : LieIdentitiesFinitelyBased L :=
  ⟨{FreeLieAlgebra.of ℤ 0}, fun _ _ _ => Subsingleton.elim _ _, fun M _ hM w _ a => by
    simpa using hM _ (Finset.mem_singleton_self _) fun _ => FreeLieAlgebra.lift ℤ a w⟩

end MathlibExtTest.Algebra.NonFinitelyBasedLieRingVarietyKourovka2Problem39
