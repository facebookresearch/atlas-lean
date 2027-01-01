/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Setoid.Basic
public import MathlibExt.GroupTheory.Perm.FiberSubgroup
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
# The partition lattice of a finite set in the subgroup lattice of its symmetric group

The permutations of `α` that map every class of an equivalence relation `r` to itself form the
subgroup `Equiv.Perm.fiberSubgroup (Quotient.mk r)`, the Young subgroup of `r`. For finite `α`
this gives an injective lattice homomorphism from `Setoid α` to `Subgroup (Equiv.Perm α)`.

## Main definition

* `Equiv.Perm.setoidLatticeHom`

## Main result

* `Equiv.Perm.setoidLatticeHom_injective`
-/

namespace Equiv.Perm

variable {α : Type*}

public theorem mem_fiberSubgroup_quotientMk {r : Setoid α} {g : Perm α} :
    g ∈ fiberSubgroup (Quotient.mk r) ↔ ∀ x, r (g x) x :=
  forall_congr' fun _ => Quotient.eq

theorem swap_mem_fiberSubgroup [DecidableEq α] {r : Setoid α} {x y : α} (h : r x y) :
    swap x y ∈ fiberSubgroup (Quotient.mk r) := by
  rw [mem_fiberSubgroup_quotientMk]
  intro z
  by_cases hx : z = x
  · rw [hx, swap_apply_left]
    exact r.symm' h
  by_cases hy : z = y
  · rwa [hy, swap_apply_right]
  · rw [swap_apply_of_ne_of_ne hx hy]

theorem fiberSubgroup_quotientMk_mono {r s : Setoid α} (h : r ≤ s) :
    fiberSubgroup (Quotient.mk r) ≤ fiberSubgroup (Quotient.mk s) := fun _ hg =>
  mem_fiberSubgroup_quotientMk.2 fun x => h (mem_fiberSubgroup_quotientMk.1 hg x)

theorem fiberSubgroup_quotientMk_sup [Finite α] (r s : Setoid α) :
    fiberSubgroup (Quotient.mk (r ⊔ s)) =
      fiberSubgroup (Quotient.mk r) ⊔ fiberSubgroup (Quotient.mk s) := by
  classical
  refine le_antisymm (fun g hg => ?_) (sup_le (fiberSubgroup_quotientMk_mono le_sup_left)
    (fiberSubgroup_quotientMk_mono le_sup_right))
  -- `g` is a product of swaps of points related by `r` or by `s`.
  let S : Set (Perm α) := {f | ∃ x y, x ≠ y ∧ (r x y ∨ s x y) ∧ swap x y = f}
  have hS : ∀ f ∈ S, f.IsSwap := fun _ ⟨x, y, hne, _, hf⟩ => ⟨x, y, hne, hf.symm⟩
  have hle : Subgroup.closure S ≤
      fiberSubgroup (Quotient.mk r) ⊔ fiberSubgroup (Quotient.mk s) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, y, -, h | h, rfl⟩
    · exact Subgroup.mem_sup_left (swap_mem_fiberSubgroup h)
    · exact Subgroup.mem_sup_right (swap_mem_fiberSubgroup h)
  have horb : r ⊔ s ≤ MulAction.orbitRel (Subgroup.closure S) α := by
    have key : ∀ x y, r x y ∨ s x y → MulAction.orbitRel (Subgroup.closure S) α x y := by
      intro x y h
      by_cases hne : x = y
      · exact hne ▸ Setoid.refl' _ _
      · exact MulAction.orbitRel_apply.2
          ⟨⟨swap x y, Subgroup.subset_closure ⟨x, y, hne, h, rfl⟩⟩, swap_apply_right x y⟩
    exact sup_le (fun x y h => key x y (Or.inl h)) (fun x y h => key x y (Or.inr h))
  exact hle ((mem_closure_isSwap hS).2 ⟨Set.toFinite _, fun x =>
    MulAction.orbitRel_apply.1 (horb (mem_fiberSubgroup_quotientMk.1 hg x))⟩)

/-- **Partitions and Young subgroups.** Let `α` be a finite type. Send each equivalence relation
`r` on `α` to its Young subgroup, the group of the permutations of `α` that map every class of `r`
to itself. This map from the equivalence relations on `α` to the subgroups of the symmetric group
of `α` preserves binary joins and meets.

Source: proved here. -/
@[expose] public def setoidLatticeHom (α : Type*) [Finite α] :
    LatticeHom (Setoid α) (Subgroup (Perm α)) where
  toFun r := fiberSubgroup (Quotient.mk r)
  map_sup' r s := by exact fiberSubgroup_quotientMk_sup r s
  map_inf' r s := by
    ext g
    simp only [Subgroup.mem_inf, mem_fiberSubgroup_quotientMk, ← forall_and]
    rfl

@[simp]
public theorem mem_setoidLatticeHom [Finite α] {r : Setoid α} {g : Perm α} :
    g ∈ setoidLatticeHom α r ↔ ∀ x, r (g x) x :=
  mem_fiberSubgroup_quotientMk

/-- **The partition lattice of a finite set embeds in the subgroup lattice of its symmetric
group.** On a finite type, distinct equivalence relations have distinct Young subgroups, so the
lattice homomorphism `Equiv.Perm.setoidLatticeHom` is injective.

Source: proved here. -/
public theorem setoidLatticeHom_injective (α : Type*) [Finite α] :
    Function.Injective (setoidLatticeHom α) := by
  classical
  have key : ∀ r s : Setoid α, setoidLatticeHom α r = setoidLatticeHom α s →
      ∀ x y, r x y → s x y := by
    intro r s h x y hxy
    have hswap : swap x y ∈ setoidLatticeHom α r := swap_mem_fiberSubgroup hxy
    rw [h, mem_setoidLatticeHom] at hswap
    simpa using hswap y
  exact fun r s h => Setoid.ext fun x y => ⟨key r s h x y, key s r h.symm x y⟩

end Equiv.Perm
