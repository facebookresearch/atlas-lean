/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Essential extensions of modules

An injective linear map is essential when its image meets every nonzero submodule of the
target nontrivially. This can be tested on the cyclic submodules. The scalar multiple in the
intersection must itself be nonzero, even when a nonzero scalar can annihilate a vector.

## Main declarations

* `MathlibExt.Algebra.Module.EssentialMap.essential` tests an injective linear map.
* `MathlibExt.Algebra.Module.EssentialMap.extension` applies this to a submodule inclusion.
* `MathlibExt.Algebra.Module.EssentialMap.rules` gives the two elementwise tests and the
  intersection criterion for inclusions.
-/

@[expose] public section

namespace MathlibExt.Algebra.Module.EssentialMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- An injective linear map `u` of modules over a ring is essential if every nonzero submodule
of its target meets `LinearMap.range u` nontrivially. The argument `_hu` restricts the definition
to injections, although the intersection test itself only uses the range. For a submodule, the
map in this definition is its inclusion, as in `extension`.

Source: [The Stacks Project (version a04446e, 28 July 2026, Section 47.2, Essential surjections
and injections, Definition 47.2.1, module case,
Tag 08XI)][StacksProject-a04446e5] (not read; unverified). -/
def essential (u : M →ₗ[R] N) (_hu : Function.Injective u) : Prop :=
  ∀ L : Submodule R N, L ≠ ⊥ → L ⊓ LinearMap.range u ≠ ⊥

/-- The module `N` is an essential extension of its submodule `S` when the canonical inclusion
`Submodule.subtype` is `essential`. -/
def extension (S : Submodule R N) : Prop := essential S.subtype S.subtype_injective

/-- Let `u` be an injection of modules over any ring. It is essential exactly when each
nonzero target submodule contains the image of a nonzero source vector. Equivalently, for each
nonzero target vector `y`, some multiple `r • y` lies in the range and is itself nonzero.
For a submodule `S` of the target, the target is an essential extension of `S` exactly when
every nonzero submodule meets `S` nontrivially. These tests use `Submodule.ne_bot_iff`,
`LinearMap.map_eq_zero_iff`, `Submodule.mem_span_singleton` and `Submodule.range_subtype`. -/
theorem rules (u : M →ₗ[R] N) (hu : Function.Injective u) :
    (essential u hu ↔ ∀ L : Submodule R N, L ≠ ⊥ → ∃ x : M, x ≠ 0 ∧ u x ∈ L) ∧
    (essential u hu ↔ ∀ y : N, y ≠ 0 → ∃ r : R, r • y ≠ 0 ∧ r • y ∈ LinearMap.range u) ∧
    (∀ S : Submodule R N, extension S ↔ ∀ L : Submodule R N, L ≠ ⊥ → L ⊓ S ≠ ⊥) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h L hL
    obtain ⟨_, ⟨hmem, x, rfl⟩, hne⟩ := (Submodule.ne_bot_iff _).mp (h L hL)
    exact ⟨x, (u.map_eq_zero_iff hu).not.mp hne, hmem⟩
  · intro h L hL
    obtain ⟨x, hx, hmem⟩ := h L hL
    exact (Submodule.ne_bot_iff _).mpr
      ⟨u x, ⟨hmem, LinearMap.mem_range_self u x⟩, (u.map_eq_zero_iff hu).not.mpr hx⟩
  · intro h y hy
    have hspan : Submodule.span R {y} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hy
    obtain ⟨z, ⟨hz, hr⟩, hn⟩ := (Submodule.ne_bot_iff _).mp (h _ hspan)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨r, hn, hr⟩
  · intro h L hL
    obtain ⟨y, hy, hne⟩ := (Submodule.ne_bot_iff L).mp hL
    obtain ⟨r, hn, hr⟩ := h y hne
    exact (Submodule.ne_bot_iff _).mpr ⟨r • y, ⟨L.smul_mem r hy, hr⟩, hn⟩
  · intro S
    simp only [extension, essential, Submodule.range_subtype]

end MathlibExt.Algebra.Module.EssentialMap
