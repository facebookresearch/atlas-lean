/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.PrimitiveLift

/-!
# A block in degree five and a regular subset above the threshold
-/

open DistinguishingSet MulAction
open scoped Pointwise

example : ∃ B : Set (Fin 5), B.Subsingleton ∧
    IsPreprimitive (Equiv.Perm (Fin 5)) (orbit (Equiv.Perm (Fin 5)) B) := by
  let G := Equiv.Perm (Fin 5)
  have : IsPreprimitive G (Fin 5) := IsPreprimitive.of_prime_card (by simp; decide)
  obtain ⟨B, _, hp, hB, _, ht, _⟩ := primitive_blocks G (Fin 5)
  exact ⟨B, hB.subsingleton_or_eq_univ.resolve_right hp, ht⟩

example {C : (G : Type) → [Group G] → Prop} (h : PrimitiveBound) (hC : HasWitnesses C) :
    ∃ D : ℕ, ∀ (X : Type) [Finite X] (P : Subgroup (Equiv.Perm X)),
      C P → IsPreprimitive P X → D ≤ Nat.card X →
      ∃ B : Set X, ∀ g : P, g.val '' B = B → g = 1 := by
  obtain ⟨D, hd, hr⟩ := regular_patterns h hC
  refine ⟨D, ?_⟩
  intro X _ P hp ht hn
  obtain ⟨p, hsep⟩ := hr P X hp ht hn
  let i : Fin D := ⟨0, by omega⟩
  refine ⟨{x | p i x}, fun g hg => Subtype.ext (Equiv.ext (hsep i i g ?_).2)⟩
  intro x
  exact propext (mem_stabilizer_set.mp
    (show g ∈ stabilizer P {y | p i y} from hg) x).symm
