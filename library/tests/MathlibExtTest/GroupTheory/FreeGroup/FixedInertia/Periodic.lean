/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Periodic

namespace FreeGroup.FixedInertia.Tests

-- The empty family admits a positive common period, even in rank zero.
example (φ : FreeGroup Empty ≃* FreeGroup Empty) :
    ∃ M : ℕ, 0 < M ∧ ∀ k : ℕ, ∀ i : Empty,
      (φ ^ (M * k)) (i.elim : periodic φ).val = (i.elim : periodic φ).val := by
  exact common_period φ (fun i : Empty => i.elim)

-- A generator swap gives periodicity without pointwise fixedness.
example (x : FreeGroup Bool) :
    x ∈ periodic (FreeGroup.freeGroupCongr (Equiv.swap true false)) := by
  let φ := FreeGroup.freeGroupCongr (Equiv.swap true false)
  have h : φ ^ 2 = 1 := by
    rw [sq]
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro j
    change φ (φ (FreeGroup.of j)) = FreeGroup.of j
    simp [φ]
  refine ⟨2, by decide, ?_⟩
  change (φ ^ 2) x = x
  rw [h]
  rfl

-- The bound applies to a singleton in a possibly infinite basis.
example {K : Type} (φ : FreeGroup Bool ≃* FreeGroup Bool)
    (b : FreeGroupBasis K (periodic φ)) (j : K) :
    SmallDefect (fun _ : Unit => (b j).val) :=
  periodic_smallDefect (FreeGroupBasis.ofFreeGroup Bool) φ b
    ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩

end FreeGroup.FixedInertia.Tests
