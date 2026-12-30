/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlmostInvariant.FreeFactor

/-!
# Tests for almost invariant retractions
-/

open AlmostInvariant

variable {G : Type*} [Group G]

/-- The identity is an almost invariant retraction onto the whole group. -/
example : IsAlmostInvariantRetraction (⊤ : Subgroup G) id :=
  ⟨rfl, fun _ => trivial, fun _ _ _ => rfl, fun _ _ _ h => absurd trivial h,
    fun _ => (Set.finite_singleton 1).subset fun _ h => h.1⟩

/-- The constant map is an almost invariant retraction onto the trivial subgroup. -/
example : IsAlmostInvariantRetraction (⊥ : Subgroup G) 1 :=
  ⟨rfl, fun _ => one_mem _, fun h hh g => by simp [Subgroup.mem_bot.1 hh], fun _ _ _ _ => rfl,
    fun s => by simp⟩

/-- The identity is not an almost invariant retraction onto a proper subgroup. -/
example (H : Subgroup G) (hH : H ≠ ⊤) : ¬ IsAlmostInvariantRetraction H id := fun h =>
  hH ((Subgroup.eq_top_iff' H).2 h.mem)

/-- The constant map is not an almost invariant retraction onto a nontrivial subgroup. -/
example (H : Subgroup G) (hH : H ≠ ⊥) : ¬ IsAlmostInvariantRetraction H 1 := fun h =>
  hH ((Subgroup.eq_bot_iff_forall H).2 fun x hx => by simpa using (h.mul_left x hx 1).symm)

/-- A torsion-free subgroup with an almost invariant retraction is a free factor. -/
example (H : Subgroup G) (hH : ∀ h ∈ H, h ≠ 1 → ¬ IsOfFinOrder h)
    (h : ∃ α, IsAlmostInvariantRetraction H α) :
    ∃ K : Subgroup G, Nonempty (Monoid.Coprod H K ≃* G) := by
  obtain ⟨α, hα⟩ := h
  obtain ⟨K, hK⟩ := exists_bijective_lift hH hα
  exact ⟨K, ⟨MulEquiv.ofBijective _ hK⟩⟩
