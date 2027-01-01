/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SharplyTwoTransitiveAbelianNormalKourovka11Problem52
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Tests for the sharply 2-transitive group without abelian normal subgroups

The refutation in existential form, small groups that act sharply 2-transitively or do not, and the
one-point set, which shows why the statement asks for at least two points.
-/

namespace MathlibExtTest.GroupTheory.SharplyTwoTransitiveAbelianNormalKourovka11Problem52

open MathlibExt.GroupTheory.SharplyTwoTransitiveAbelianNormalKourovka11Problem52Wanted

/-- The refutation supplies a sharply 2-transitive group whose commutative normal subgroups are
trivial. -/
example : ∃ (G Ω : Type) (_ : Group G) (_ : MulAction G Ω), Nontrivial Ω ∧
    IsSharplyTwoTransitive G Ω ∧
    ∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥ := by
  by_contra! h
  refine sharplyTwoTransitiveHasAbelianNormal_refuted fun G Ω _ _ hΩ hG ↦ ?_
  obtain ⟨N, hN, hab, hN1⟩ := h G Ω inferInstance inferInstance hΩ hG
  exact ⟨N, hN, hN1, hab⟩

/-- The symmetric group on three points acts sharply 2-transitively, and its alternating subgroup
is normal, commutative and not trivial. -/
example : IsSharplyTwoTransitive (Equiv.Perm (Fin 3)) (Fin 3) ∧
    ∃ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal ∧ N ≠ ⊥ ∧ ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
  refine ⟨?_, alternatingGroup (Fin 3), inferInstance, fun h ↦ ?_, ?_⟩
  · unfold IsSharplyTwoTransitive ExistsUnique
    decide
  · have h1 : finRotate 3 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
      rw [← h, Equiv.Perm.mem_alternatingGroup]
      decide
    exact absurd (Subgroup.mem_bot.mp h1) (by decide)
  · simp only [Equiv.Perm.mem_alternatingGroup]
    decide

/-- The symmetric group on four points does not act sharply 2-transitively: the identity and a
transposition agree on the other two points. -/
example : ¬ IsSharplyTwoTransitive (Equiv.Perm (Fin 4)) (Fin 4) := by
  intro h
  have h1 := (h 0 1 0 1 (by decide) (by decide)).unique (y₁ := 1) (y₂ := Equiv.swap 2 3)
    (by decide) (by decide)
  exact absurd h1 (by decide)

/-- The trivial group does not act sharply 2-transitively on two points. -/
example : ¬ IsSharplyTwoTransitive (⊥ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) := by
  intro h
  obtain ⟨⟨g, hg⟩, ⟨h1, -⟩, -⟩ := h 0 1 1 0 (by decide) (by decide)
  obtain rfl := Subgroup.mem_bot.mp hg
  exact absurd (show (0 : Fin 2) = 1 from h1) (by decide)

/-- The trivial group acts sharply 2-transitively on one point, where there are no pairs of distinct
points, although it has no nontrivial subgroup. -/
example : IsSharplyTwoTransitive (Equiv.Perm (Fin 1)) (Fin 1) ∧
    ∀ N : Subgroup (Equiv.Perm (Fin 1)), N = ⊥ :=
  ⟨fun α β _ _ h ↦ (h (Subsingleton.elim α β)).elim, fun _ ↦ Subsingleton.elim _ _⟩

end MathlibExtTest.GroupTheory.SharplyTwoTransitiveAbelianNormalKourovka11Problem52
