/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.ForbiddenSublattices

/-!
# Cancellation in distributive lattices

In a distributive lattice, the meet and join of an element with a fixed element determine it.
Conversely, this cancellation law rules out both the diamond and the pentagon as sublattices.
-/

public section

namespace MathlibExt.Order

open ForbiddenSublattices

/-- **Distributivity is equivalent to cancellation.** Let $L$ be a lattice. The identity
$a \wedge (x \vee y) = (a \wedge x) \vee (a \wedge y)$ holds for all $a,x,y \in L$ if and
only if, for all $a,x,y \in L$, the equalities $a \wedge x = a \wedge y$ and
$a \vee x = a \vee y$ together imply $x = y$.

Source: B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed.,
Cambridge University Press, 2002, Chapter 4. -/
theorem distributive_iff_cancellative (L : Type*) [Lattice L] :
    (∀ a x y : L, a ⊓ (x ⊔ y) = a ⊓ x ⊔ a ⊓ y) ↔
      ∀ a x y : L, a ⊓ x = a ⊓ y → a ⊔ x = a ⊔ y → x = y := by
  constructor
  · intro hd a x y hi hs
    let _ : DistribLattice L := DistribLattice.ofInfSupLe fun a x y => (hd a x y).le
    exact eq_of_inf_eq_sup_eq (a := a) (by rwa [inf_comm x, inf_comm y])
      (by rwa [sup_comm x, sup_comm y])
  · intro h
    have cancel {K : Type} [Lattice K] (f : LatticeHom K L) (hf : Function.Injective f)
        (a x y : K) (hi : a ⊓ x = a ⊓ y) (hs : a ⊔ x = a ⊔ y) : x = y :=
      hf (h (f a) (f x) (f y) (by rw [← map_inf, ← map_inf, hi])
        (by rw [← map_sup, ← map_sup, hs]))
    by_contra hnd
    -- In both forbidden lattices, `c` has the same meet and join with `a` as with `b`.
    rcases (not_distrib_not_modular_iff_embeds L).1.mp hnd with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact (by decide : M₃.a ≠ M₃.b) (cancel f hf M₃.c M₃.a M₃.b rfl rfl)
    · exact (by decide : N₅.a ≠ N₅.b) (cancel f hf N₅.c N₅.a N₅.b rfl rfl)

end MathlibExt.Order
