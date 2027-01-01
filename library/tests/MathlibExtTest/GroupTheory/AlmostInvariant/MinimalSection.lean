/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Action.Option
import MathlibExt.GroupTheory.AlmostInvariant.MinimalSection

/-!
# Tests for sections of least cost
-/

open MulAction AlmostInvariant

section

variable {G V : Type*} [Group G] [MulAction G V] {x₀ : V}

/-- If the stabiliser is trivial, the constant map is a section. -/
example (h : stabilizer G x₀ = ⊥) : IsSection x₀ (1 : V → G) :=
  ⟨fun _ _ => one_mem _, fun k hk _ _ => by
    rw [h, Subgroup.mem_bot] at hk
    simp [hk]⟩

/-- If the stabiliser is not trivial and `x₀` is not the only element, the constant map is not a
section. -/
example (h : stabilizer G x₀ ≠ ⊥) {v : V} (hv : v ≠ x₀) : ¬ IsSection x₀ (1 : V → G) := fun hs =>
  h ((Subgroup.eq_bot_iff_forall _).2 fun k hk => by simpa using (hs.smul k hk v hv).symm)

/-- The cost of a constant map is `0`. -/
example (T : Finset (V × V)) (m : V × V → ℕ) : sectionCost T m x₀ (1 : V → G) = 0 := by
  simp [sectionCost, separators]

end

/-! The action of a group on itself with a fixed point added. -/

section

variable {G : Type*} [Group G]

/-- The identity is a section. -/
example : IsSection (none : Option G) fun v => v.getD (1 : G) := by
  refine ⟨fun _ _ => rfl, fun h _ v hv => ?_⟩
  obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 hv
  rfl

/-- One element separates two different points. -/
private theorem separators_getD {u v : G} (h : u ≠ v) :
    separators (none : Option G) (fun v => v.getD (1 : G)) (some u) (some v) = {u⁻¹} := by
  ext a
  change (_ ∧ _ ∧ a * u = 1 ∧ a * v ≠ 1) ↔ a = u⁻¹
  refine ⟨fun ha => eq_inv_of_mul_eq_one_left ha.2.2.1, ?_⟩
  rintro rfl
  exact ⟨Option.some_ne_none _, Option.some_ne_none _, inv_mul_cancel u,
    fun h' => h (inv_mul_eq_one.1 h')⟩

/-- The cost for one pair of different points is its weight. -/
example {u v : G} (h : u ≠ v) (m : Option G × Option G → ℕ) :
    sectionCost {(some u, some v)} m none (fun v => v.getD (1 : G)) = m (some u, some v) := by
  simp [sectionCost, separators_getD h]

end
