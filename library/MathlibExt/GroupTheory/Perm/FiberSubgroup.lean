/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Permutations preserving the fibers of a function

For `f : A → C`, the permutations `g` of `A` with `f (g x) = f x` for every `x`, those that map
each fiber of `f` to itself, form a subgroup of `Equiv.Perm A`.

Mathlib's `DomMulAct.mem_stabilizer_iff` describes the same permutations as the stabilizer of `f`
under the domain action, a subgroup of `(Equiv.Perm A)ᵈᵐᵃ` rather than of `Equiv.Perm A`.
-/

@[expose] public section

namespace Equiv.Perm

/-- The subgroup of permutations preserving each fiber of a function. -/
def fiberSubgroup {A C : Type*} (f : A → C) : Subgroup (Equiv.Perm A) where
  carrier := {g | ∀ x, f (g x) = f x}
  one_mem' := fun _ ↦ rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x ↦ by simpa using (hg (g⁻¹ x)).symm

/-- Membership in the fiber subgroup is pointwise preservation of the function. -/
@[simp] theorem mem_fiberSubgroup {A C : Type*} (f : A → C) (g : Equiv.Perm A) :
    g ∈ fiberSubgroup f ↔ ∀ x, f (g x) = f x := Iff.rfl

end Equiv.Perm
