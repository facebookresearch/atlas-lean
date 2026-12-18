/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.NConnectedPair

/-!
# Tests of connectivity of a pair
-/

open Set ContinuousMap Topology
open scoped unitInterval

namespace MathlibExtTest.NConnectedPair

-- A meets every path component of the line, but the inclusion identifies its two components.
-- Thus the degree-one condition cannot be replaced by degree-zero surjectivity.
example : IsNConnectedPair 0 ({0, 1} : Set ℝ) ∧ ¬ IsNConnectedPair 1 ({0, 1} : Set ℝ) := by
  let A : Set ℝ := {0, 1}
  let a : A := ⟨0, Or.inl rfl⟩
  let b : A := ⟨1, Or.inr rfl⟩
  refine ⟨⟨fun x ↦ ⟨a, PathConnectedSpace.joined _ x⟩, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩, ?_⟩
  intro h
  obtain ⟨p⟩ := h.joined_of_joined_val (a := a) (b := b) (PathConnectedSpace.joined _ _)
  have : IsDiscrete A := (Set.toFinite A).isDiscrete
  have he : p 0 = p 1 := (isPreconnected_range p.continuous).subsingleton
    (mem_range_self _) (mem_range_self _)
  have hab : a.val = b.val := congrArg Subtype.val (p.source.symm.trans (he.trans p.target))
  exact zero_ne_one hab

-- The proper pair (ℝ,{0}) is connected in every degree by a deformation fixing 0.
example (n : ℕ) : IsNConnectedPair n ({0} : Set ℝ) := by
  apply IsNConnectedPair.of_homotopicRel (.const ℝ 0) (fun _ ↦ rfl)
  exact ⟨{ toFun p := (1 - (p.1 : ℝ)) * p.2
           continuous_toFun := by fun_prop
           map_zero_left := by simp
           map_one_left := by simp
           prop' := by intro t x hx; obtain rfl := mem_singleton_iff.mp hx; simp }⟩

-- The degree-zero clause is not vacuous merely because there is no basepoint in A.
example {X : Type*} [TopologicalSpace X] [Nonempty X] (n : ℕ) :
    ¬ IsNConnectedPair n (∅ : Set X) := by
  intro h; obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨a, _⟩ := h.1 x; exact a.2

-- In contrast the pair of two empty spaces does satisfy every degree, without a basepoint.
example (n : ℕ) : IsNConnectedPair n (∅ : Set Empty) := by
  rw [Subsingleton.elim (∅ : Set Empty) univ]; exact IsNConnectedPair.univ _ _

end MathlibExtTest.NConnectedPair
