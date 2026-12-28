/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MapsOfPairs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-!
# Maps of pairs checks

1. The identity of a ring is a map of pairs from a pair to itself.
2. The quotient map $A \to A / I$ is a map of pairs from $(A, I)$ to $(A / I, 0)$.
3. Containment, not equality: the identity of $\mathbb{Z}$ is a map of pairs from
   $(\mathbb{Z}, 2\mathbb{Z})$ to $(\mathbb{Z}, \mathbb{Z})$, although $2\mathbb{Z}$ is not all of
   $\mathbb{Z}$.
4. There is no map of pairs from $(\mathbb{Z}, \mathbb{Z})$ to $(\mathbb{Z}, 2\mathbb{Z})$: a
   unital ring homomorphism sends $1$ to $1$, which is not in $2\mathbb{Z}$.
-/

open MathlibExt.RingTheory

namespace MathlibExtTest.RingTheory.MapsOfPairs

-- 1. The identity.
example (P : RingIdealPair) : RingIdealPair.Hom P P :=
  ⟨RingHom.id _, fun _ hx ↦ hx⟩

-- 2. The quotient map.
example (A : Type) [CommRing A] (I : Ideal A) : RingIdealPair.Hom ⟨A, I⟩ ⟨A ⧸ I, ⊥⟩ :=
  ⟨Ideal.Quotient.mk I, fun _ hx ↦ Ideal.mem_bot.2 (Ideal.Quotient.eq_zero_iff_mem.2 hx)⟩

-- 3. Containment, not equality.
example : RingIdealPair.Hom ⟨ℤ, Ideal.span {2}⟩ ⟨ℤ, ⊤⟩ :=
  ⟨RingHom.id ℤ, fun _ _ ↦ Submodule.mem_top⟩

example : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
  rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
  omega

-- 4. No map of pairs the other way.
example : IsEmpty (RingIdealPair.Hom ⟨ℤ, ⊤⟩ ⟨ℤ, Ideal.span {2}⟩) := by
  refine ⟨fun f ↦ ?_⟩
  have h : f.toRingHom 1 ∈ Ideal.span {(2 : ℤ)} := f.map_mem 1 Submodule.mem_top
  rw [map_one, Ideal.mem_span_singleton] at h
  have h' : (2 : ℤ) ∣ 1 := h
  omega

end MathlibExtTest.RingTheory.MapsOfPairs
