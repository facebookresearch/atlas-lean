/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39

open MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39Wanted
open MathlibExt.Algebra.VarietyIdentitiesShared

/-- For some ring `A`, every finite set of identities of `A` holds in a ring in which another
identity of `A` fails. -/
example : ∃ (A : Type) (_ : NonUnitalRing A), ∀ B : Finset RingWord,
    (∀ f ∈ B, IsRingIdentity A f) → ∃ (C : Type) (_ : NonUnitalRing C),
      (∀ f ∈ B, IsRingIdentity C f) ∧ ∃ f, IsRingIdentity A f ∧ ¬ IsRingIdentity C f := by
  obtain ⟨A, _, hA⟩ := nonFinitelyBasedRingVarietyExists_holds
  refine ⟨A, inferInstance, fun B hB => ?_⟩
  by_contra! h
  exact hA ⟨B, hB, fun C _ hC f hf => h C inferInstance hC f hf⟩

/-- The identities of a zero ring follow from the identity `x₀ = 0`, so the ring is not zero. -/
example : ∃ (A : Type) (_ : NonUnitalRing A), Nontrivial A ∧ ¬ RingIdentitiesFinitelyBased A := by
  obtain ⟨A, _, hA⟩ := nonFinitelyBasedRingVarietyExists_holds
  refine ⟨A, inferInstance, not_subsingleton_iff_nontrivial.1 fun _ => hA ?_, hA⟩
  refine ⟨{MonoidAlgebra.single (FreeSemigroup.of 0) 1}, fun _ _ _ => Subsingleton.elim _ _,
    fun C _ hC f _ a => ?_⟩
  have h (c : C) : c = 0 := by
    simpa [MonoidAlgebra.liftMagma_apply_apply] using
      hC _ (Finset.mem_singleton_self _) fun _ => c
  exact h _
