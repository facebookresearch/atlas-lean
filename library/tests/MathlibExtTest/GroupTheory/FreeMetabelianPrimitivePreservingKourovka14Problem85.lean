/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeMetabelianPrimitivePreservingKourovka14Problem85

/-!
# Tests for primitivity-preserving endomorphisms of free metabelian groups

The theorem is used in both directions: a primitivity-preserving endomorphism is an automorphism,
and an endomorphism that is not injective moves some primitive element to a nonprimitive one.
-/

namespace MathlibExt.GroupTheory.FreeMetabelianPrimitivePreservingKourovka14Problem85Wanted

variable {n : ℕ}

/-- The images of the free generators are primitive. -/
example (i : Fin n) : IsPrimitive (n := n) (QuotientGroup.mk (FreeGroup.of i)) :=
  ⟨MulEquiv.refl _, i, rfl⟩

/-- There are no primitive elements in rank zero. -/
example (y : FreeMetabelianGroup 0) : ¬ IsPrimitive y := fun ⟨_, i, _⟩ => i.elim0

/-- An endomorphism preserves primitivity exactly when it is the underlying homomorphism of an
automorphism. -/
example (φ : FreeMetabelianGroup n →* FreeMetabelianGroup n) :
    (∀ y, IsPrimitive y → IsPrimitive (φ y)) ↔
      ∃ e : FreeMetabelianGroup n ≃* FreeMetabelianGroup n, e.toMonoidHom = φ := by
  refine ⟨fun h => ⟨MulEquiv.ofBijective φ
    (primitivePreservingEndomorphismIsAutomorphism_holds n φ h), rfl⟩, ?_⟩
  rintro ⟨e, rfl⟩ _ ⟨σ, i, rfl⟩
  exact ⟨σ.trans e, i, rfl⟩

/-- An endomorphism with a nontrivial kernel element fails to preserve primitivity. -/
example (φ : FreeMetabelianGroup n →* FreeMetabelianGroup n) {g : FreeMetabelianGroup n}
    (hg : g ≠ 1) (hφ : φ g = 1) : ∃ y, IsPrimitive y ∧ ¬ IsPrimitive (φ y) := by
  by_contra! h
  exact hg ((primitivePreservingEndomorphismIsAutomorphism_holds n φ h).injective
    (hφ.trans (map_one φ).symm))

end MathlibExt.GroupTheory.FreeMetabelianPrimitivePreservingKourovka14Problem85Wanted
