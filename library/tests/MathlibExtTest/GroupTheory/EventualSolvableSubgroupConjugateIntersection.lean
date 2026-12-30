/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.EventualSolvableSubgroupConjugateIntersection

/-!
# Trivial intersections with right conjugates
-/

open MathlibExt.GroupTheory.EventualSolvableSubgroupConjugateIntersectionWanted

example {G : Type} [Group G] (K : Subgroup G) (x g : G) :
    g ∈ conjugateSubgroup K x ↔ x * g * x⁻¹ ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hk
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

example : ∃ N : ℕ, ∀ n ≥ N, ∀ H K : Subgroup (alternatingGroup (Fin n)),
    Group.IsSolvable H → Group.IsSolvable K →
      ∃ x : alternatingGroup (Fin n), H ⊓ K.map (MulAut.conj x⁻¹) = ⊥ := by
  obtain ⟨N, h⟩ := conjecture_holds
  exact ⟨N, fun n hn ↦ (h n hn).2⟩
